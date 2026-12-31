import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section S

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem iterate_derivation_lift_comm (hDe2 : DerivationStatementTwo) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (σ : Ω ≃ₐ[K] Ω) (n : ℕ) (f : C.F) :
    (⇑Δ.dr)^[n] ((C.lift σ).σ f) = (C.lift σ).σ ((⇑Δ.dr)^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivation_lift_comm hDe2 hp hU C hC Δ σ, ih]

theorem cartier_lift_comm (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (σ : Ω ≃ₐ[K] Ω) (x : C.F) :
    Δ.CartierOperator p ((C.lift σ).σ x) = (C.lift σ).σ (Δ.CartierOperator p x) := by
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar C.F p := ExpChar.prime hp
  have hca := hCa0 p K k Ω hp hU C hC Δ
  apply frobenius_inj C.F p
  simp only [frobenius_def]
  rw [hca.1, ← map_pow, hca.1, iterate_derivation_lift_comm hDe2 hp hU C hC Δ σ, map_neg]

theorem iterate_cartier_lift_comm (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (σ : Ω ≃ₐ[K] Ω) (n : ℕ) (x : C.F) :
    (Δ.CartierOperator p)^[n] ((C.lift σ).σ x) = (C.lift σ).σ ((Δ.CartierOperator p)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, cartier_lift_comm hDe2 hCa0 hp hU C hC Δ σ, ih]

theorem lift_mem_cartierStable (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModelWithThetaCharacteristic) (Δ : CoordinateDerivation₂ C) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) (D : C.Dv) (x : C.F)
    (hx : x ∈ StableCartierImage p Δ D) : (C.lift σ).σ x ∈ StableCartierImage p Δ (C.gs σ D) := by
  intro e
  obtain ⟨x', hx', he⟩ := hx e
  refine ⟨(C.lift σ).σ x', ?_, ?_⟩
  · have := galoisMovesForms_of_derivation hDe2 p K k Ω hp hU C hC Δ σ hσ _ x' hx'
    have e1 : C.gs σ (p ^ e • D) = p ^ e • C.gs σ D := map_nsmul _ _ _
    rwa [e1] at this
  · rw [iterate_cartier_lift_comm hDe2 hCa0 hp hU C hC.1 Δ σ, he]

end S

theorem isDivOf_pow_nsmul {K F : Type} [Field K] [Field F] [Algebra K F] (f : F) (E : B.HDiv K F)
    (hf : B.IsDivOf K F f E) (n : ℕ) : B.IsDivOf K F (f ^ n) (n • E) := by
  intro V t ht
  rw [map_pow, hf V t ht, Finsupp.smul_apply, ← zpow_natCast, ← zpow_mul]
  congr 1
  rw [nsmul_eq_mul]
  ring

theorem cartier_iterate_pow_mul {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (f : C.F) : ∀ (e : ℕ) (y : C.F),
    (Δ.CartierOperator p)^[e] (f ^ (p ^ e) * y) = f * (Δ.CartierOperator p)^[e] y := by
  have hca := hCa0 p K k Ω hp hU C hC Δ
  intro e
  induction e with
  | zero => intro y; simp
  | succ e ih =>
    intro y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ, pow_mul, hca.2.1.2.1, ih]

theorem mul_mem_cartierStable_sub {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (f : C.F) (E D : C.Dv) (hf : B.IsDivOf Ω C.F f E) (x : C.F)
    (hx : x ∈ StableCartierImage p Δ D) : f * x ∈ StableCartierImage p Δ (D - E) := by
  intro e
  obtain ⟨x', hx', he⟩ := hx e
  refine ⟨f ^ (p ^ e) * x', ?_, ?_⟩
  · have := mul_mem_LSp_sub (f ^ (p ^ e)) _ _ (isDivOf_pow_nsmul f E hf (p ^ e)) x' hx'
    show f ^ (p ^ e) * x' ∈ B.LSp (Δ.K₀ + p ^ e • (D - E))
    rwa [smul_sub, ← add_sub_assoc]
  · rw [cartier_iterate_pow_mul hCa0 hp hU C hC Δ f e x', he]

end PadicSections.G.Mv
