import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.MultipliedFamily
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.Nonvanishing

noncomputable section

open Classical

namespace PadicSections.G.DoubleCartierSemilinear

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem cartier_pow_smul (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (r : Ω) (x : C.F) : Δ.CartierOperator p (r ^ p • x) = r • Δ.CartierOperator p x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_pow]
  exact (hCa0 p K k Ω hp hU C hC Δ).2.1.2.1 _ _

theorem c2_semi (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω}
    (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (r : Ω) (t : TensorFunctionField C₁ C₂) :
    C2 p Δ₁ Δ₂ (r ^ p • t) = r • C2 p Δ₁ Δ₂ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x x' =>
    rw [TensorProduct.smul_tmul', cartierTensor_tmul hTn2 hp hU C₁ C₂ h1 h2,
      cartierTensor_tmul hTn2 hp hU C₁ C₂ h1 h2, cartier_pow_smul hCa0 hp hU h1, TensorProduct.smul_tmul']
  | add t t' h h' => rw [smul_add, map_add, map_add, h, h', smul_add]

theorem c2_mul (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω}
    (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (g : C₁.F) (g' : C₂.F) (t : TensorFunctionField C₁ C₂) :
    C2 p Δ₁ Δ₂ (((g ^ p) ⊗ₜ[Ω] (g' ^ p)) * t) = (g ⊗ₜ[Ω] g') * C2 p Δ₁ Δ₂ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x x' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, cartierTensor_tmul hTn2 hp hU C₁ C₂ h1 h2,
      cartierTensor_tmul hTn2 hp hU C₁ C₂ h1 h2, Algebra.TensorProduct.tmul_mul_tmul,
      (hCa0 p K k Ω hp hU C₁ h1 Δ₁).2.1.2.1, (hCa0 p K k Ω hp hU C₂ h2 Δ₂).2.1.2.1]
  | add t t' h h' => rw [mul_add, map_add, map_add, h, h', mul_add]

theorem semi_all {C₁ C₂ : Cv K Ω} (c : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂) (g : C₁.F → C₁.F) (g' : C₂.F → C₂.F)
    (τ : Ω → Ω) (hg : ∀ (ω : Ω) (x : C₁.F), g (ω • x) = τ ω • g x)
    (hc : ∀ x x', c (x ⊗ₜ[Ω] x') = g x ⊗ₜ[Ω] g' x') (ω : Ω) (t : TensorFunctionField C₁ C₂) :
    c (ω • t) = τ ω • c t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x x' => rw [TensorProduct.smul_tmul', hc, hc, hg, TensorProduct.smul_tmul']
  | add t t' h h' => rw [smul_add, map_add, map_add, h, h', smul_add]

theorem map_mem_span_tmul_of_semilinear {C₁ C₂ : Cv K Ω} (c : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂) (g : C₁.F → C₁.F) (g' : C₂.F → C₂.F)
    (τ : Ω → Ω) (hg : ∀ (ω : Ω) (x : C₁.F), g (ω • x) = τ ω • g x)
    (hc : ∀ x x', c (x ⊗ₜ[Ω] x') = g x ⊗ₜ[Ω] g' x')
    (A B : Submodule Ω C₁.F) (A' B' : Submodule Ω C₂.F) (hA : ∀ x ∈ A, g x ∈ B)
    (hA' : ∀ x ∈ A', g' x ∈ B') :
    ∀ t ∈ Submodule.span Ω {t | ∃ x ∈ A, ∃ x' ∈ A', t = x ⊗ₜ[Ω] x'},
      c t ∈ Submodule.span Ω {t | ∃ x ∈ B, ∃ x' ∈ B', t = x ⊗ₜ[Ω] x'} := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, x', hx', rfl⟩ := ht
    rw [hc]
    exact Submodule.subset_span ⟨_, hA x hx, _, hA' x' hx', rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add t t' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul ω t _ h =>
    rw [semi_all c g g' τ hg hc]
    exact Submodule.smul_mem _ _ h

theorem tensorCartier_mem_biforms (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω}
    (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (D : C₁.Dv × C₂.Dv) :
    ∀ t ∈ TensorDifferentials Δ₁ Δ₂ (p • D), C2 p Δ₁ Δ₂ t ∈ TensorDifferentials Δ₁ Δ₂ D := by
  have : IsAlgClosed Ω := hU.2.2.1
  choose rt hrt using fun ω : Ω => IsAlgClosed.exists_pow_nat_eq ω hp.pos
  have hg : ∀ (ω : Ω) (x : C₁.F), Δ₁.CartierOperator p (ω • x) = rt ω • Δ₁.CartierOperator p x := by
    intro ω x; conv_lhs => rw [← hrt ω]
    exact cartier_pow_smul hCa0 hp hU h1 Δ₁ _ x
  exact map_mem_span_tmul_of_semilinear _ _ _ rt hg (cartierTensor_tmul hTn2 hp hU C₁ C₂ h1 h2 Δ₁ Δ₂) _ _ _ _
    (fun x hx => (hCa0 p K k Ω hp hU C₁ h1 Δ₁).2.2.2.2.1 D.1 x hx)
    (fun x hx => (hCa0 p K k Ω hp hU C₂ h2 Δ₂).2.2.2.2.1 D.2 x hx)

theorem tensorCartier_iterate_mem_biforms (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω}
    (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (D : C₁.Dv × C₂.Dv) :
    ∀ (e : ℕ), ∀ t ∈ TensorDifferentials Δ₁ Δ₂ (p ^ e • D), (C2 p Δ₁ Δ₂)^[e] t ∈ TensorDifferentials Δ₁ Δ₂ D := by
  intro e
  induction e with
  | zero => intro t ht; simpa using ht
  | succ e ih =>
    intro t ht
    rw [Function.iterate_succ_apply]
    refine ih _ (tensorCartier_mem_biforms hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ _ t ?_)
    rwa [pow_succ, mul_comm, mul_smul] at ht

end PadicSections.G.DoubleCartierSemilinear
