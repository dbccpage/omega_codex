import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction

noncomputable section

open Classical

namespace PadicSections.G.GaloisLiftDivisorAction

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem lift_mul (hC : C.IsCurveModel) (σ τ : Ω ≃ₐ[K] Ω) (x : C.F) :
    (C.lift (σ * τ)).σ x = (C.lift σ).σ ((C.lift τ).σ x) := by
  have hx : x ∈ RingHom.eqLocusField (C.lift (σ * τ)).σ.toRingHom
      ((C.lift τ).σ.trans (C.lift σ).σ).toRingHom := by
    have hle : C.FunctionSubfieldOver ⊤ ≤ RingHom.eqLocusField (C.lift (σ * τ)).σ.toRingHom
        ((C.lift τ).σ.trans (C.lift σ).σ).toRingHom := by
      apply Subfield.closure_le.2
      rintro y (hy | ⟨a, -, rfl⟩)
      · show (C.lift (σ * τ)).σ y = (C.lift σ).σ ((C.lift τ).σ y)
        rw [(hC.2.2.2.2.2.2.1 (σ * τ)).2 y hy, (hC.2.2.2.2.2.2.1 τ).2 y hy, (hC.2.2.2.2.2.2.1 σ).2 y hy]
      · show (C.lift (σ * τ)).σ (algebraMap Ω C.F a) = (C.lift σ).σ ((C.lift τ).σ (algebraMap Ω C.F a))
        rw [(hC.2.2.2.2.2.2.1 (σ * τ)).1 a, (hC.2.2.2.2.2.2.1 τ).1 a, (hC.2.2.2.2.2.2.1 σ).1 (τ a)]
        rfl
    apply hle
    rw [hC.2.2.2.2.1]
    trivial
  exact hx

theorem lift_one (hC : C.IsCurveModel) (x : C.F) : (C.lift 1).σ x = x := by
  have hx : x ∈ RingHom.eqLocusField (C.lift 1).σ.toRingHom (RingHom.id C.F) := by
    have hle : C.FunctionSubfieldOver ⊤ ≤ RingHom.eqLocusField (C.lift 1).σ.toRingHom (RingHom.id C.F) := by
      apply Subfield.closure_le.2
      rintro y (hy | ⟨a, -, rfl⟩)
      · show (C.lift 1).σ y = y
        exact (hC.2.2.2.2.2.2.1 1).2 y hy
      · show (C.lift 1).σ (algebraMap Ω C.F a) = algebraMap Ω C.F a
        rw [(hC.2.2.2.2.2.2.1 1).1 a]
        rfl
    apply hle
    rw [hC.2.2.2.2.1]
    trivial
  exact hx

theorem galoisPlaceAction_mul (hC : C.IsCurveModel) (σ τ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) :
    C.gp (σ * τ) V = C.gp σ (C.gp τ V) := by
  apply Subtype.ext
  ext x
  simp only [Cv.gp, HPlace.push, ValuationSubring.mem_comap]
  have e : (C.lift (σ * τ)).σ.symm x = (C.lift τ).σ.symm ((C.lift σ).σ.symm x) := by
    rw [RingEquiv.symm_apply_eq, lift_mul hC]
    simp
  change (C.lift (σ * τ)).σ.symm x ∈ V.1 ↔ (C.lift τ).σ.symm ((C.lift σ).σ.symm x) ∈ V.1
  rw [e]

theorem galoisPlaceAction_one (hC : C.IsCurveModel) (V : C.CurvePlace₂) : C.gp 1 V = V := by
  apply Subtype.ext
  ext x
  simp only [Cv.gp, HPlace.push, ValuationSubring.mem_comap]
  have e : (C.lift 1).σ.symm x = x := by
    rw [RingEquiv.symm_apply_eq, lift_one hC]
  change (C.lift 1).σ.symm x ∈ V.1 ↔ x ∈ V.1
  rw [e]

theorem galoisPlaceAction_inv_apply (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) : C.gp σ⁻¹ (C.gp σ V) = V := by
  rw [← galoisPlaceAction_mul hC, inv_mul_cancel, galoisPlaceAction_one hC]

theorem gp_gp_inv (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) : C.gp σ (C.gp σ⁻¹ V) = V := by
  rw [← galoisPlaceAction_mul hC, mul_inv_cancel, galoisPlaceAction_one hC]

theorem galoisDivisorAction_apply (σ : Ω ≃ₐ[K] Ω) (X : C.Dv) (V : C.CurvePlace₂) : C.gs σ X (C.gp σ V) = X V :=
  HDiv.push_apply _ X V

theorem galoisDivisorAction_single (σ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) (n : ℤ) :
    C.gs σ (Finsupp.single V n) = Finsupp.single (C.gp σ V) n := by
  simp only [Cv.gs, HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  rfl

theorem galoisDivisorAction_nonneg (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) {X : C.Dv} (hX : 0 ≤ X) : 0 ≤ C.gs σ X := by
  intro W
  rw [← gp_gp_inv hC σ W, galoisDivisorAction_apply]
  exact hX _

end PadicSections.G.GaloisLiftDivisorAction
