import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation

open scoped BigOperators

/-- The four families of lines have a single common real sum. -/
def KoshkinLeeAffinePanmagic.IsPanmagic (n : ℕ) [NeZero n]
    (M : Matrix (ZMod n) (ZMod n) ℝ) : Prop :=
  ∃ magicSum : ℝ,
    (∀ i : ZMod n, ∑ j : ZMod n, M i j = magicSum) ∧
    (∀ j : ZMod n, ∑ i : ZMod n, M i j = magicSum) ∧
    (∀ k : ZMod n, ∑ i : ZMod n, M i (i - k) = magicSum) ∧
    (∀ k : ZMod n, ∑ i : ZMod n, M i (k - i) = magicSum)

/-- The affine permutation sends `j` to `a * j + b`. -/
def KoshkinLeeAffinePanmagic.affinePermutation (n : ℕ)
    (a : (ZMod n)ˣ) (b : ZMod n) : Equiv.Perm (ZMod n) :=
  a.mulLeft.trans (Equiv.addRight b)

/-- Column `j` has its 1 in row `a * j + b`. -/
def KoshkinLeeAffinePanmagic.affineMatrix (n : ℕ)
    (a : (ZMod n)ˣ) (b : ZMod n) : Matrix (ZMod n) (ZMod n) ℝ :=
  ((KoshkinLeeAffinePanmagic.affinePermutation n a b).permMatrix ℝ).transpose

/-- The generating matrices are the affine permutation matrices that are panmagic. -/
def KoshkinLeeAffinePanmagic.affinePanmagicMatrices (n : ℕ) [NeZero n] :
    Set (Matrix (ZMod n) (ZMod n) ℝ) :=
  {M | ∃ (a : (ZMod n)ˣ) (b : ZMod n),
    M = KoshkinLeeAffinePanmagic.affineMatrix n a b ∧ KoshkinLeeAffinePanmagic.IsPanmagic n M}

/-- The affirmative affine alternative in Koshkin and Lee, §8. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, ∀ hn : 1 < n, ¬ 2 ∣ n → ¬ 3 ∣ n →
    letI : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
    ∀ M : Matrix (ZMod n) (ZMod n) ℝ,
      M ∈ Submodule.span ℝ (KoshkinLeeAffinePanmagic.affinePanmagicMatrices n) ↔
        KoshkinLeeAffinePanmagic.IsPanmagic n M
