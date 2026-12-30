import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.CharacterRelation

namespace PadicSections.G.ThetaRatioMembership

open PadicSections.G.ThetaVarieties PadicSections.G.SecondDifference PadicSections.G.QuadraticScaling PadicSections.G.GaloisMultiplierEven

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem hD' {M : Type} [AddCommGroup M] {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (x a b : M) :
    (bt Q a b : Ω) * Q (x + a) * Q (x + b) = (Q (x + a + b) : Ω) * Q x := by
  have h := hD hQ x a b
  have v := secondDifference_mul_eq Q a b
  apply mul_right_cancel₀ (mul_ne_zero (Q a).ne_zero (Q b).ne_zero)
  linear_combination ((Q (x + a) : Ω) * Q (x + b)) * v - h

theorem q_mem (hC0 : C0) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (σ : Ω ≃ₐ[K] Ω) {Q : T.M → Ωˣ} (hϑ : ∀ X, T.ϑ (σ • X) = Q X * σ (T.ϑ X)) {Z : T.M}
    (hZ : T.IsFixedOverSubfield (k0 K k Ω) Z) (h0 : T.ϑ Z ≠ 0) : (Q Z : Ω) ∈ k0 K k Ω := by
  have hcl := (hC0 p K k Ω hp hU).1
  have m1 := (hT.o6a _ hcl _ (galoisFixed_smul_algEquiv hU.2.1 T σ hZ)).1
  have m2 := PadicSections.G.ConstantFieldNormal.k0_map hU.2.1 σ (hT.o6a _ hcl _ hZ).1
  have hs : σ (T.ϑ Z) ≠ 0 := by simpa using h0
  have e : (Q Z : Ω) = T.ϑ (σ • Z) / σ (T.ϑ Z) := by rw [hϑ, mul_div_cancel_right₀ _ hs]
  rw [e]; exact div_mem m1 m2

theorem q_ratio (hC0 : C0) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (σ : Ω ≃ₐ[K] Ω) {Q : T.M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (hϑ : ∀ X, T.ϑ (σ • X) = Q X * σ (T.ϑ X)) {Y Y' : T.M}
    (hY : T.IsFixedOverSubfield (k0 K k Ω) Y) (hY' : T.IsFixedOverSubfield (k0 K k Ω) Y') :
    ∃ r ∈ k0 K k Ω, (Q Y : Ω) = r * Q Y' := by
  classical
  obtain ⟨A1, hA1, h1⟩ := exists_galoisFixed_theta_add_ne_zero hp hT {Y, Y'}
  obtain ⟨A2, hA2, h2⟩ := exists_galoisFixed_theta_add_ne_zero hp hT {Y - Y' + A1, Y - Y', A1, 0}
  have e1 := hD' hQ Y' (Y - Y') A1
  have e2 := hD' hQ A2 (Y - Y') A1
  have r1 : Y' + (Y - Y') = Y := by abel
  have r2 : Y' + (Y - Y') + A1 = Y + A1 := by abel
  rw [r1] at e1
  have z1 : T.ϑ (Y + A1) ≠ 0 := h1 Y (by simp)
  have z2 : T.ϑ (Y' + A1) ≠ 0 := h1 Y' (by simp)
  have z3 : T.ϑ (A2 + (Y - Y')) ≠ 0 := by
    have := h2 (Y - Y') (by simp); rwa [add_comm] at this
  have z4 : T.ϑ (A2 + A1) ≠ 0 := by
    have := h2 A1 (by simp); rwa [add_comm] at this
  have z5 : T.ϑ (A2 + (Y - Y') + A1) ≠ 0 := by
    have := h2 (Y - Y' + A1) (by simp)
    rwa [show Y - Y' + A1 + A2 = A2 + (Y - Y') + A1 by abel] at this
  have z6 : T.ϑ A2 ≠ 0 := by simpa using h2 0 (by simp)
  have F0 := galoisFixed_sub₂ T hY hY'
  have m1 := q_mem hC0 hp hU hT σ hϑ (galoisFixed_add₅ T hY hA1) z1
  have m2 := q_mem hC0 hp hU hT σ hϑ (galoisFixed_add₅ T hY' hA1) z2
  have m3 := q_mem hC0 hp hU hT σ hϑ (galoisFixed_add₅ T hA2 F0) z3
  have m4 := q_mem hC0 hp hU hT σ hϑ (galoisFixed_add₅ T hA2 hA1) z4
  have m5 := q_mem hC0 hp hU hT σ hϑ (galoisFixed_add₅ T (galoisFixed_add₅ T hA2 F0) hA1) z5
  have m6 := q_mem hC0 hp hU hT σ hϑ hA2 z6
  have nz : ((Q (Y' + A1) : Ω) * Q (A2 + (Y - Y') + A1) * Q A2) ≠ 0 := by simp
  refine ⟨(Q (Y + A1) : Ω) * Q (A2 + (Y - Y')) * Q (A2 + A1) /
    ((Q (Y' + A1) : Ω) * Q (A2 + (Y - Y') + A1) * Q A2),
    div_mem (mul_mem (mul_mem m1 m3) m4) (mul_mem (mul_mem m2 m5) m6), ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff nz]
  apply mul_right_cancel₀ (bt Q (Y - Y') A1).ne_zero
  linear_combination (-((Q (Y + A1) : Ω) * Q Y')) * e2 + ((Q (A2 + (Y - Y') + A1) : Ω) * Q A2) * e1

end PadicSections.G.ThetaRatioMembership
