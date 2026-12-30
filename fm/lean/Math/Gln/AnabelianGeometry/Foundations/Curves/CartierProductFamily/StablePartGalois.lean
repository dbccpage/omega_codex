import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.StablePart
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.GaloisTransport

noncomputable section

open Classical

namespace PadicSections.G.StablePartMultiplication

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DoubleCartierSemilinear PadicSections.G.GaloisActionBiforms PadicSections.G.CartierIterateStablePart

theorem isDiv_pow {K F : Type} [Field K] [Field F] [Algebra K F] (f : F) (E : B.HDiv K F)
    (hf : B.IsDivOf K F f E) (n : ℕ) : B.IsDivOf K F (f ^ n) (n • E) := by
  intro V t ht
  rw [map_pow, hf V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem tmul_mul_mem_biforms {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C₁ C₂ : Cv K Ω}
    (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (D E : C₁.Dv × C₂.Dv) (f : C₁.F) (f' : C₂.F)
    (hE₁ : B.IsDivOf Ω C₁.F f E.1) (hE₂ : B.IsDivOf Ω C₂.F f' E.2) :
    ∀ t ∈ TensorDifferentials Δ₁ Δ₂ D, (f ⊗ₜ[Ω] f') * t ∈ TensorDifferentials Δ₁ Δ₂ (D - E) := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, x', hx', rfl⟩ := ht
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine Submodule.subset_span ⟨f * x, ?_, f' * x', ?_, rfl⟩
    · have := mul_mem_LSp_sub f _ _ hE₁ x hx
      show f * x ∈ B.LSp (Δ₁.K₀ + (D - E).1)
      rwa [Prod.fst_sub, ← add_sub_assoc]
    · have := mul_mem_LSp_sub f' _ _ hE₂ x' hx'
      show f' * x' ∈ B.LSp (Δ₂.K₀ + (D - E).2)
      rwa [Prod.snd_sub, ← add_sub_assoc]
  | zero => rw [mul_zero]; exact zero_mem _
  | add t t' _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul ω t _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem tmul_mul_mem_stablePart (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω}
    (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (D E : C₁.Dv × C₂.Dv) (f : C₁.F)
    (f' : C₂.F) (hE₁ : B.IsDivOf Ω C₁.F f E.1) (hE₂ : B.IsDivOf Ω C₂.F f' E.2) {t : TensorFunctionField C₁ C₂}
    (ht : t ∈ StableTensorDifferentials p Δ₁ Δ₂ D) : (f ⊗ₜ[Ω] f') * t ∈ StableTensorDifferentials p Δ₁ Δ₂ (D - E) := by
  intro e
  obtain ⟨s, hs, rfl⟩ := ht e
  refine ⟨((f ^ (p ^ e)) ⊗ₜ[Ω] (f' ^ (p ^ e))) * s, ?_, tensorCartier_iterate_pow_tmul_mul hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ e f f' s⟩
  have := tmul_mul_mem_biforms Δ₁ Δ₂ (p ^ e • D) (p ^ e • E) _ _ (isDiv_pow f E.1 hE₁ (p ^ e))
    (isDiv_pow f' E.2 hE₂ (p ^ e)) s hs
  rwa [← smul_sub] at this

theorem tensorGalois_mem_stablePart (hTn2 : TensorDifferentialAuxiliaryA) (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C₁ C₂ : Cv K Ω} (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (σ : Ω ≃ₐ[K] Ω)
    (D : C₁.Dv × C₂.Dv) {t : TensorFunctionField C₁ C₂} (ht : t ∈ StableTensorDifferentials p Δ₁ Δ₂ D) :
    TensorGaloisAction C₁ C₂ σ t ∈ StableTensorDifferentials p Δ₁ Δ₂ (C₁.gs σ D.1, C₂.gs σ D.2) := by
  intro e
  obtain ⟨s, hs, rfl⟩ := ht e
  refine ⟨TensorGaloisAction C₁ C₂ σ s, ?_, ?_⟩
  · have := tensorGalois_mem_biforms hTn2 hDe2 hp hU h1 h2 Δ₁ Δ₂ σ _ s hs
    have e1 : C₁.gs σ (p ^ e • D).1 = p ^ e • C₁.gs σ D.1 := by
      show B.HDiv.push (C₁.lift σ) (p ^ e • D.1) = _
      rw [map_nsmul]; rfl
    have e2 : C₂.gs σ (p ^ e • D).2 = p ^ e • C₂.gs σ D.2 := by
      show B.HDiv.push (C₂.lift σ) (p ^ e • D.2) = _
      rw [map_nsmul]; rfl
    rw [e1, e2] at this
    exact this
  · clear hs ht
    induction e generalizing s with
    | zero => rfl
    | succ e ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← sg2_c2 hTn2 hDe2 hCa0 hp hU h1 h2,
        ih]

end PadicSections.G.StablePartMultiplication
