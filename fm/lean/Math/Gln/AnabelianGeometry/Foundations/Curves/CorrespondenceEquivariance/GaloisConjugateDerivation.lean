import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.Part09
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem support_push_semilinearAut {C : Cv K Ω} (s : B.ConstantPreservingAut₃ Ω C.F) (X : C.Dv) :
    (B.HDiv.push s X).support = X.support.image (B.HPlace.push s) := by
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_support_of_injective (B.HPlace.push_injective _) X

theorem isDivOf_push_semilinearAut {C : Cv K Ω} (s : B.ConstantPreservingAut₃ Ω C.F) {f : C.F} {D : C.Dv}
    (hD : B.IsDivOf Ω C.F f D) : B.IsDivOf Ω C.F (s.σ f) (B.HDiv.push s D) := by
  intro W t ht
  obtain ⟨V0, rfl⟩ : ∃ V0, B.HPlace.push s V0 = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V0 _ (B.IsUnif.of_push s V0 ht)

noncomputable def ConjugateDerivation {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (σ : Ω ≃ₐ[K] Ω) :
    Derivation Ω C.F C.F where
  toFun f := (C.lift σ).σ.symm (Δ.dr ((C.lift σ).σ f))
  map_add' x y := by simp
  map_smul' c x := by
    show (C.lift σ).σ.symm (Δ.dr ((C.lift σ).σ (c • x))) = c • (C.lift σ).σ.symm (Δ.dr ((C.lift σ).σ x))
    have e : (C.lift σ).σ (c • x) = (σ c) • (C.lift σ).σ x := by
      rw [Algebra.smul_def, map_mul, GaloisActionLift.lift_alg C hC, ← Algebra.smul_def]
    rw [e, Derivation.map_smul, Algebra.smul_def, map_mul, GaloisActionLift.lift_symm_alg C hC, AlgEquiv.symm_apply_apply,
      ← Algebra.smul_def]
  map_one_eq_zero' := by simp
  leibniz' a b := by
    show (C.lift σ).σ.symm (Δ.dr ((C.lift σ).σ (a * b))) =
      a • (C.lift σ).σ.symm (Δ.dr ((C.lift σ).σ b)) + b • (C.lift σ).σ.symm (Δ.dr ((C.lift σ).σ a))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, smul_eq_mul, smul_eq_mul]

theorem derivation_lift_comm₂ (hDe2 : DerivationStatementTwo) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (σ : Ω ≃ₐ[K] Ω) (f : C.F) :
    Δ.dr ((C.lift σ).σ f) = (C.lift σ).σ (Δ.dr f) := by
  have h := derivation_eq_mul_dr hDe2 p k hp hU C hC Δ (ConjugateDerivation hC Δ σ) f
  have e1 : ConjugateDerivation hC Δ σ Δ.t₀ = 1 := by
    show (C.lift σ).σ.symm (Δ.dr ((C.lift σ).σ Δ.t₀)) = 1
    rw [GaloisActionLift.lift_F0 C hC σ Δ.h₀, Δ.h₁, map_one]
  rw [e1, one_mul] at h
  have h2 := congrArg (C.lift σ).σ h
  simp only [ConjugateDerivation, Derivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk,
    RingEquiv.apply_symm_apply] at h2
  exact h2

end PadicSections.G.Mv
