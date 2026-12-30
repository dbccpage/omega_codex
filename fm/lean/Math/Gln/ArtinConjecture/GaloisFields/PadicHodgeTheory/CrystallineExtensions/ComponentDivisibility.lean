import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.DeRhamComponents
import Mathlib.RingTheory.Localization.BaseChange

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped TensorProduct
open PadicHodge PadicHodge.G PadicHodge.W ArtinSoluble.P Filter Topology

namespace ArtinGaloisProofs.CrystallineDeRhamInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_tensor_padicInt_addEquiv_tensor_padic {B : Type} [CommRing B] [Algebra ℤ_[p] B] [Algebra ℚ_[p] B] [IsScalarTower ℤ_[p] ℚ_[p] B] :
    ∃ e : Qp p ⊗[ℤ_[p]] B ≃+ Qp p ⊗[ℚ_[p]] B, ∀ a b, e (a ⊗ₜ b) = a ⊗ₜ b := by
  have : TensorProduct.CompatibleSMul ℤ_[p] ℚ_[p] (Qp p) B :=
    IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors ℤ_[p]) ℚ_[p] (Qp p) B
  exact ⟨(TensorProduct.equivOfCompatibleSMul ℤ_[p] ℚ_[p] ℤ_[p] (Qp p) B).symm.toAddEquiv,
    fun a b => by simp [LinearEquiv.symm_apply_eq]; rfl⟩

def cv : Qp p ⊗[ℤ_[p]] BdRPlus p ≃+ Qp p ⊗[ℚ_[p]] BdRPlus p := exists_tensor_padicInt_addEquiv_tensor_padic.choose
theorem cv_tmul_eq_tmul (a : Qp p) (b : BdRPlus p) : cv (a ⊗ₜ[ℤ_[p]] b) = a ⊗ₜ b := exists_tensor_padicInt_addEquiv_tensor_padic.choose_spec a b

theorem evP_eq_ev (δ : Γ p) (x : Qp p ⊗[ℤ_[p]] BdRPlus p) : evP δ x = ev (B := BdRPlus p) algClosureToBdRPlusAlgHom δ (cv x) := by
  induction x with
  | zero => simp
  | tmul a b => rw [cv_tmul_eq_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem eq_zero_of_forall_evP_eq_zero {x : Qp p ⊗[ℤ_[p]] BdRPlus p} (h : ∀ δ, evP δ x = 0) : x = 0 :=
  (cv (p := p)).injective ((ev_inj (B := BdRPlus p) algClosureToBdRPlusAlgHom (x := cv x) (y := 0) fun δ => by
    rw [← evP_eq_ev, h δ, map_zero]).trans (cv (p := p)).map_zero.symm)

theorem exists_eq_xB_mul_of_thD_evP_eq_zero {x : Qp p ⊗[ℤ_[p]] BdRPlus p} (h : ∀ δ, thD p (evP δ x) = 0) :
    ∃ y, x = (1 : Qp p) ⊗ₜ xiBdRPlus p * y := by
  let m : BdRPlus p →ₗ[ℚ_[p]] BdRPlus p := LinearMap.mulLeft ℚ_[p] (xiBdRPlus p)
  have hm : Function.Exact m (thA (p := p)).toLinearMap := fun z => by
    change thD p z = 0 ↔ z ∈ Set.range fun c => xiBdRPlus p * c
    rw [thetaBdR_eq_zero_iff_xi_dvd]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have hx : (thA (p := p)).toLinearMap.lTensor (Qp p) (cv x) = 0 := by
    refine ev_inj (B := ℂ_[p]) cA fun δ => ?_
    have e : ∀ w, ev (B := ℂ_[p]) cA δ ((thA (p := p)).toLinearMap.lTensor (Qp p) w) =
        thD p (ev (B := BdRPlus p) algClosureToBdRPlusAlgHom δ w) := fun w => by
      induction w with
      | zero => simp
      | tmul a b =>
        rw [LinearMap.lTensor_tmul, ev_tmul, ev_tmul, map_mul]
        exact congrArg (fun z => z * thD p b) (thetaBdR_algClosureToBdRPlus (δ a)).symm
      | add w z hw hz => simp only [map_add, hw, hz]
    rw [e, ← evP_eq_ev, h δ, map_zero]
  obtain ⟨y, hy⟩ := (lTensor_exact (Qp p) hm (fun c => thetaBdR_surjective c) _).1 hx
  refine ⟨cv.symm y, cv.injective ?_⟩
  rw [← hy]
  clear hy
  obtain ⟨z, rfl⟩ := cv.surjective y
  rw [AddEquiv.symm_apply_apply]
  induction z with
  | zero => simp
  | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, cv_tmul_eq_tmul, cv_tmul_eq_tmul]; rfl
  | add u v hu hv => rw [mul_add, map_add, map_add, map_add, hu, hv]

end
end ArtinGaloisProofs.CrystallineDeRhamInclusion
