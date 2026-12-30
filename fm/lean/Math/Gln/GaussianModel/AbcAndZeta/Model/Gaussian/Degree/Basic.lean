import Gln.ForMathlib.Convex.Bounded
import Gln.ForMathlib.LinearAlgebra.Denominator.FractionField
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.LogVolume
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Profile.Frame

open Matrix Finset ValuedModule Discrete
open scoped NNReal

noncomputable section

namespace Gaussian

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]
  (f : LabelledMatrixFun O (PartitionProfile × ℝ))

scoped instance Label.preorder : Preorder (PartitionProfile × ℝ) where
  le a a' := a.1 = a'.1 ∧ a.2 ≤ a'.2
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

open Label in
theorem Label.le_iff {a a' : PartitionProfile × ℝ} : a ≤ a' ↔ a.1 = a'.1 ∧ a.2 ≤ a'.2 := .rfl

abbrev _root_.Matrix.bordered [DecidableEq ρ] (v : Matrix ρ κ O) : Matrix ρ (κ ⊕ ρ) O :=
  v.fromCols 1

theorem _root_.Matrix.bordered_mulVec_surjective [DecidableEq ρ] (v : Matrix ρ κ O) :
    v.bordered.mulVec.Surjective :=
  fun y => ⟨Sum.elim 0 y, by simp⟩

def pairDegree (p q : PartitionProfile × ℝ) : ℝ :=
  f (1 : Matrix Unit Unit O).bordered (Sum.elim (fun _ => p) fun _ => q)

def borderedDegree [DecidableEq ρ] (v : Matrix ρ κ O) (q : ρ → PartitionProfile × ℝ) : ℝ :=
  f v.bordered (Sum.elim 0 q)

def HasOrderGE (a : O) (e : ℝ) : Prop := f (a • 1 : Matrix Unit Unit O).bordered
  (Sum.elim 0 fun _ => (0, -e)) = f (1 : Matrix Unit Unit O) fun _ => (0, -e)

variable (J : LabelledMatrixFun O (PartitionProfile × ℝ))

open Label in
structure IsConvexDegree : Prop extends IsLogVolume J where
  one : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → PartitionProfile × ℝ),
    J (1 : Matrix ι ι O) p = ∑ i, (p i).2
  invariant : ∀ (g : PartitionProfile.Symmetry) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O}, v.mulVec.Surjective → ∀ p, J v (Prod.map (g • ·) id ∘ p) = J v p
  convexOn : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
    ∀ g : κ → LocalPerm, ConvexOn ℝ .univ (J v <| frames g ·)

open Label in
variable {J} in
theorem IsConvexDegree.raise (hJ : IsConvexDegree J) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p c) : J v (Prod.map id (· + c) ∘ p) = J v p + Fintype.card ρ * c := by
  classical
  obtain ⟨g, a, rfl⟩ := exists_frames p
  let f (a) := J v (frames g a)
  let e : κ → (Site →₀ ℝ) × ℝ := fun _ => (0, c)
  have line (t : ℝ) := calc f (t • e)
    _ = J v fun _ => (0, t * c) := by simp [f, e, frames.eq_unfold]
    _ ≤ J (1 : Matrix ρ ρ O) fun _ => (0, t * c) :=
        hJ.vol_le_of_ker_mul_le_ker v .const (by simpa) hv (by simp) rfl
    _ = 0 + t * (Fintype.card ρ * c) := by simp [hJ.one, mul_left_comm]
  have parallel : f (a + e) = f a + Fintype.card ρ * c :=
    (hJ.convexOn hv g).apply_add_eq_of_le_on_line line a
  simpa [f, e, frames.eq_unfold, frame] using! parallel

structure IsGaussianDegree : Prop extends IsConvexDegree J where
  homogeneous : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
    ∀ c > (0 : ℝ≥0), ∀ p, J v (c • p) = c * J v p
  pairDegree_zero_le : ∀ g a, pairDegree J (frame g a) 0 ≤ laplace a
  le_pairDegree_sub : ∀ g ξ, siteVariance ξ = 4 →
    Real.exp (-7) ≤ pairDegree J (frame g (ξ, 1)) (0, 0) - pairDegree J (frame g (ξ, 1)) (0, -7)

end Gaussian
