import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.IndexPStep

namespace AbsoluteGrothendieck.WeightTowerSplitting.Sub
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem cupForm_open_subgroup_eq_unit_mul_relIndex_mul (hP : ProP p F) {U M : Subgroup F} (hU : IsOpen (U : Set F)) (hM : IsOpen (M : Set F))
    (hMU : M ≤ U) {g g' : ℕ} {a b : Fin g → U} {a' b' : Fin g' → M} (hS : SurfSys p U g a b)
    (hS' : SurfSys p M g' a' b') :
    ∃ ε : ℤ_[p]ˣ, ∀ l l' : F → ℤ_[p], IsHom p U l → IsHom p U l' →
      om p a' b' l l' = ((ε : ℤ_[p]) * (M.relIndex U : ℤ_[p])) * om p a b l l' := by
  classical
  obtain ⟨ε, hε⟩ := intersectionProjectionFormula_holds p F hP U M hU hM hMU g g' a b a' b' hS hS'
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := U) hM
  refine ⟨ε, fun l l' hl hl' => ?_⟩
  have hl'M : IsHom p M l' := ⟨hl'.1.mono hMU, fun x hx y hy => hl'.2 x (hMU hx) y (hMU hy)⟩
  rw [hε l l' hl hl'M]
  have hidx : (M.relIndex U : ℤ_[p]) = (Fintype.card (U ⧸ M.subgroupOf U) : ℤ_[p]) := by
    rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  rw [hidx, mul_assoc]
  congr 1
  unfold om
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [homCorestriction_res p hMU hl' (b i), homCorestriction_res p hMU hl' (a i)]
  ring

theorem exists_ne_zero_cupForm_multiplier (hP : ProP p F) {U M : Subgroup F} (hU : IsOpen (U : Set F)) (hM : IsOpen (M : Set F))
    (hMU : M ≤ U) {g g' : ℕ} {a b : Fin g → U} {a' b' : Fin g' → M} (hS : SurfSys p U g a b)
    (hS' : SurfSys p M g' a' b') :
    ∃ d : ℤ_[p], d ≠ 0 ∧ (M = U → IsUnit d) ∧ ∀ l l' : F → ℤ_[p], IsHom p U l → IsHom p U l' →
      om p a' b' l l' = d * om p a b l l' := by
  obtain ⟨ε, hε⟩ := cupForm_open_subgroup_eq_unit_mul_relIndex_mul p hP hU hM hMU hS hS'
  have : Finite (F ⧸ M) := M.quotient_finite_of_isOpen hM
  have : M.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hne : M.relIndex U ≠ 0 := by
    intro h0
    have h1 := Subgroup.relIndex_mul_index hMU
    rw [h0, zero_mul] at h1
    exact Subgroup.FiniteIndex.index_ne_zero (H := M) h1.symm
  refine ⟨(ε : ℤ_[p]) * (M.relIndex U : ℤ_[p]), mul_ne_zero ε.ne_zero (Nat.cast_ne_zero.2 hne), ?_, hε⟩
  rintro rfl
  rw [Subgroup.relIndex_self, Nat.cast_one, mul_one]
  exact ε.isUnit
end
end AbsoluteGrothendieck.WeightTowerSplitting.Sub
