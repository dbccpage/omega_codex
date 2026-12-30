import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.TransferStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem surfaceForm_swap {F : Type} [Group F] {V : Subgroup F} {g : ℕ} (a b : Fin g → V)
    (l l' : F → ℤ_[p]) : om p a b l l' = -om p a b l' l := by
  unfold om
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem surfaceForm_mul_sub_right {F : Type} [Group F] {V : Subgroup F} {g : ℕ} (a b : Fin g → V)
    (l f f' : F → ℤ_[p]) (s : ℤ_[p]) :
    om p a b l (fun x => s * f x - f' x) = s * om p a b l f - om p a b l f' := by
  unfold om
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem transferDualClassUnitMul_holds : transferDualClassUnitMul p := by
  intro F _ _ _ _ _ _ hP U U' hle hU' g g' a b a' b' hS hS' z hz ℓ ℓ' hℓ hℓ' hd hd'
  classical
  have hU : IsOpen (U : Set F) := Subgroup.isOpen_mono hle hU'
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := U) hU'
  obtain ⟨ε, hε⟩ := intersectionProjectionFormula_holds p F hP U U' hU hU' hle g g' a b a' b' hS hS'
  have hC : IsHom p U (homCorestriction p U U' ℓ') := homCorestriction_isHom p hU' hℓ'
  have hres : ∀ l, IsHom p U l → IsHom p U' l := fun l hl =>
    ⟨hl.1.mono (fun x hx => hle hx), fun x hx y hy => hl.2 x (hle hx) y (hle hy)⟩
  have hN : IsHom p U (fun x => (ε : ℤ_[p]) * homCorestriction p U U' ℓ' x - ℓ x) :=
    ⟨(continuousOn_const.mul hC.1).sub hℓ.1, fun x hx y hy => by
      simp only
      rw [hC.2 x hx y hy, hℓ.2 x hx y hy]
      ring⟩
  have hzero : ∀ x ∈ U, (ε : ℤ_[p]) * homCorestriction p U U' ℓ' x - ℓ x = 0 := by
    refine surfaceFormNondegenerate_holds p F U g a b hS _ hN fun l hl => ?_
    rw [surfaceForm_swap p a b _ l, surfaceForm_mul_sub_right p a b l (homCorestriction p U U' ℓ') ℓ ε]
    have e1 := hε l ℓ' hl hℓ'
    rw [surfaceForm_swap p a' b' l ℓ', hd' l (hres l hl)] at e1
    have e2 := hd l hl
    rw [surfaceForm_swap p a b ℓ l] at e2
    linear_combination e1 - e2
  refine ⟨PadicInt.toZMod ((ε⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), ?_, fun ϕ hϕ h => ?_⟩
  · intro h0
    have h1 := congrArg PadicInt.toZMod (Units.inv_mul ε)
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  · rw [transfer_eq_toZMod_homCorestriction p ϕ hϕ h]
    have hx := hzero h h.2
    have e : homCorestriction p U U' ℓ' h = ((ε⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ℓ h := by
      have e0 : ℓ h = ε * homCorestriction p U U' ℓ' h := (sub_eq_zero.1 hx).symm
      rw [e0, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e, map_mul]
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
