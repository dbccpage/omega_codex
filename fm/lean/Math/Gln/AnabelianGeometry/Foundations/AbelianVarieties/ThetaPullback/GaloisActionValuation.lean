import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.LeadingCoefficientNonzero
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Lifts
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.PushforwardDimension
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Values
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace GaloisActionOnPlaces₃

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem gp_gp_eq_gp_mul (hC : C.IsCurveModel) (σ τ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) : C.gp σ (C.gp τ V) = C.gp (σ * τ) V :=
  (GaloisActionLift.push_comp _ _ _ (GaloisActionLift.lift_mul C hC σ τ) V).symm

theorem galoisPlace_apply_inv (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (W : C.CurvePlace₂) : C.gp σ (C.gp σ⁻¹ W) = W := by
  rw [gp_gp_eq_gp_mul C hC, mul_inv_cancel, GaloisActionLift.galois_one_smul_place C hC]

theorem galoisPlace_injective₂ (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) : Function.Injective (C.gp σ) := by
  intro V V' h
  have := congrArg (C.gp σ⁻¹) h
  rwa [gp_gp_eq_gp_mul C hC, gp_gp_eq_gp_mul C hC, inv_mul_cancel, GaloisActionLift.galois_one_smul_place C hC, GaloisActionLift.galois_one_smul_place C hC] at this

theorem galoisDivisor_apply (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (D : C.Dv) (V : C.CurvePlace₂) : C.gs σ D (C.gp σ V) = D V := by
  unfold Cv.gs B.HDiv.push
  rw [Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_apply_of_injective (galoisPlace_injective₂ C hC σ) D V

theorem cf_gp_lift (hC : C.IsCurveModel) (hCf : CurveWithFormSecondClause) (p : ℕ) (k : Type) [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (σ : Ω ≃ₐ[K] Ω) {V : C.CurvePlace₂} {t : C.F}
    (ht : B.IsUnif V t) (j : ℤ) (f : C.F) :
    C.cf (C.gp σ V) ((C.lift σ).σ t) j ((C.lift σ).σ f) = σ (C.cf V t j f) := by
  have ht' : B.IsUnif (C.gp σ V) ((C.lift σ).σ t) := DivisorPushAutomorphism.unif_push (C.lift σ) ht
  obtain ⟨a, ha, -⟩ := (hCf p K k Ω hp hU C hC V t ht).1 f
  rw [ExpansionUnderAutomorphism.laurentCoeff_eq_of_isExp₂ C ((hCf p K k Ω hp hU C hC _ _ ht').1 _) (ExpansionUnderAutomorphism.isExp_push C hC σ ha) j,
    ExpansionUnderAutomorphism.laurentCoeff_eq_of_isExp₂ C ((hCf p K k Ω hp hU C hC V t ht).1 f) ha j]

theorem valuation_galoisPlace_le_iff (σ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) (f g : C.F) (hg : g ≠ 0) :
    (C.gp σ V).1.valuation ((C.lift σ).σ f) ≤ (C.gp σ V).1.valuation ((C.lift σ).σ g) ↔
      V.1.valuation f ≤ V.1.valuation g := by
  have h := ValuationComparison₂.le_iff (C.lift σ).σ.symm.toRingHom (C.gp σ V).1 V.1 rfl ((C.lift σ).σ f)
    ((C.lift σ).σ g) ((map_ne_zero _).2 hg)
  simpa using h

end GaloisActionOnPlaces₃

end PadicSections.G.Mv
