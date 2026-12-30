import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.SemilinearPureTensors
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.Part01

noncomputable section

open Classical

namespace PadicSections.G.GaloisActionBiforms

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem cartier_lift_comm₂ (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (σ : Ω ≃ₐ[K] Ω) (h : C.F) :
    Δ.CartierOperator p ((C.lift σ).σ h) = (C.lift σ).σ (Δ.CartierOperator p h) := by
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hca := (hCa0 p K k Ω hp hU C hC Δ).1
  have hit : ∀ n (f : C.F), (⇑Δ.dr)^[n] ((C.lift σ).σ f) = (C.lift σ).σ ((⇑Δ.dr)^[n] f) := by
    intro n
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        derivation_lift_comm hDe2 hp hU C hC Δ σ]
  apply frobenius_inj C.F p
  simp only [frobenius_def]
  rw [hca, ← map_pow, hca, map_neg, hit]

theorem sg2_tmul (hTn2 : TensorDifferentialAuxiliaryA) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω} (h1 : C₁.IsCurveModel)
    (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (σ : Ω ≃ₐ[K] Ω) (x : C₁.F) (x' : C₂.F) :
    TensorGaloisAction C₁ C₂ σ (x ⊗ₜ[Ω] x') = (C₁.lift σ).σ x ⊗ₜ[Ω] (C₂.lift σ).σ x' := by
  have hh := ((hTn2 p K k Ω hp hU C₁ C₂ h1 h2 Δ₁ Δ₂).2 σ).exists
  unfold TensorGaloisAction
  rw [dif_pos hh]
  exact Classical.choose_spec hh x x'

theorem lift_semi {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (ω : Ω) (x : C.F) :
    (C.lift σ).σ (ω • x) = σ ω • (C.lift σ).σ x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, (hC.2.2.2.2.2.2.1 σ).1]

theorem sg2_semi (hTn2 : TensorDifferentialAuxiliaryA) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω} (h1 : C₁.IsCurveModel)
    (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (σ : Ω ≃ₐ[K] Ω) (ω : Ω) (t : TensorFunctionField C₁ C₂) :
    TensorGaloisAction C₁ C₂ σ (ω • t) = σ ω • TensorGaloisAction C₁ C₂ σ t :=
  PadicSections.G.DoubleCartierSemilinear.semi_all _ _ _ σ (lift_semi h1 σ) (sg2_tmul hTn2 hp hU h1 h2 Δ₁ Δ₂ σ) ω t

theorem sg2_c2 (hTn2 : TensorDifferentialAuxiliaryA) (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C₁ C₂ : Cv K Ω} (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (σ : Ω ≃ₐ[K] Ω)
    (t : TensorFunctionField C₁ C₂) : TensorGaloisAction C₁ C₂ σ (C2 p Δ₁ Δ₂ t) = C2 p Δ₁ Δ₂ (TensorGaloisAction C₁ C₂ σ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x x' =>
    rw [cartierTensor_tmul hTn2 hp hU C₁ C₂ h1 h2, sg2_tmul hTn2 hp hU h1 h2 Δ₁ Δ₂,
      sg2_tmul hTn2 hp hU h1 h2 Δ₁ Δ₂, cartierTensor_tmul hTn2 hp hU C₁ C₂ h1 h2,
      cartier_lift_comm₂ hDe2 hCa0 hp hU h1, cartier_lift_comm₂ hDe2 hCa0 hp hU h2]
  | add t t' h h' => rw [map_add, map_add, h, h', map_add, map_add]

theorem lift_mem_forms_galois (hDe2 : DerivationStatementTwo) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (σ : Ω ≃ₐ[K] Ω) (D : C.Dv) (x : C.F) (hx : x ∈ Δ.FormsWithBoundedPoles D) :
    (C.lift σ).σ x ∈ Δ.FormsWithBoundedPoles (C.gs σ D) := by
  have hx' := (DivisorPushAutomorphism.mem_riemannRochSpace_iff_mem_push (C.lift σ) _ x).1 hx
  show (C.lift σ).σ x ∈ B.LSp (Δ.K₀ + B.HDiv.push (C.lift σ) D)
  rw [map_add, push_canonicalDivisor hDe2 hp hU C hC Δ σ] at hx'
  exact hx'

theorem tensorGalois_mem_biforms (hTn2 : TensorDifferentialAuxiliaryA) (hDe2 : DerivationStatementTwo) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω}
    (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (σ : Ω ≃ₐ[K] Ω) (D : C₁.Dv × C₂.Dv) :
    ∀ t ∈ TensorDifferentials Δ₁ Δ₂ D, TensorGaloisAction C₁ C₂ σ t ∈ TensorDifferentials Δ₁ Δ₂ (C₁.gs σ D.1, C₂.gs σ D.2) :=
  PadicSections.G.DoubleCartierSemilinear.map_mem_span_tmul_of_semilinear _ _ _ σ (lift_semi h1 σ) (sg2_tmul hTn2 hp hU h1 h2 Δ₁ Δ₂ σ) _ _ _ _
    (fun x hx => lift_mem_forms_galois hDe2 hp hU h1 Δ₁ σ D.1 x hx) (fun x hx => lift_mem_forms_galois hDe2 hp hU h2 Δ₂ σ D.2 x hx)

end PadicSections.G.GaloisActionBiforms
