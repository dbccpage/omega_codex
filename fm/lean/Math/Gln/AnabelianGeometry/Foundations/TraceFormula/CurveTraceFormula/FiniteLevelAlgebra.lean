import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteLevelAlgebraStatement
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EquivariantHomTrace.Main

noncomputable section

namespace PadicSections
namespace G
namespace FiniteLevelTraceAlgebraProof

open PadicSections.G.ConjugationTraceFormula

theorem natCast_card_cent_ne_zero {G : Type} [Group G] {A : Type} [CommRing A] [CharZero A]
    (Γ : Subgroup G) [Fintype Γ] (ψ : G) : (Nat.card (centralizerIn₂ Γ ψ) : A) ≠ 0 := by
  have : Finite (centralizerIn₂ Γ ψ) :=
    Finite.of_injective (Subgroup.inclusion (inf_le_left : centralizerIn₂ Γ ψ ≤ Γ))
      (Subgroup.inclusion_injective _)
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

open PadicSections.G.ConjugationTraceFormula in
theorem of_T3 : PadicSections.G.ConjugationTraceFormula.Stmt → PadicSections.G.FiniteLevelTraceAlgebra.Stmt := by
  intro hT3 A k _ _ _ _ _ G _ P N M _ _ _ _ _ _ _ _ _ _ _ _ Γ _ hΓ ρP ρN ρM σ Q n hfree hT2 hT4 S hS
  classical
  obtain ⟨⟨q, hq⟩, h2⟩ := hT3 A k G P M Γ hΓ ρP ρM hfree σ
  rw [h2 q hq S hS]
  have key : ∀ γ : Γ, (Q : A) * q γ =
      (if ∃ δ : Γ, (δ : G) * (σ * γ) * (δ : G)⁻¹ = σ then (Q : A) else 0) - (n γ : A) := by
    intro γ
    apply mul_left_cancel₀ (FiniteLevelTraceAlgebraProof.natCast_card_cent_ne_zero (A := A) Γ (σ * γ))
    have e1 := hq γ
    have e2 := hT2 γ
    have e3 := hT4 γ
    split_ifs at e2 ⊢ <;> linear_combination (Q : A) * e1 + (Q : A) * e2 - e3
  have hsum : ∀ s ∈ S, (Q : k) * (algebraMap A k (q s) * LinearMap.trace k M (ρM (σ * s))) =
      (if ∃ δ : Γ, (δ : G) * (σ * s) * (δ : G)⁻¹ = σ then (Q : k) else 0) *
        LinearMap.trace k M (ρM (σ * s)) - (n s : k) * LinearMap.trace k M (ρM (σ * s)) := by
    intro s _
    have h := congrArg (algebraMap A k) (key s)
    rw [← mul_assoc]
    split_ifs at h ⊢ <;> simp only [map_mul, map_natCast, map_sub, map_zero] at h <;>
      rw [h] <;> ring
  obtain ⟨s0, ⟨hs0, δ0, hδ0⟩, huniq⟩ := hS 1
  simp only [OneMemClass.coe_one, mul_one] at hδ0
  have hone : ∑ s ∈ S, (if ∃ δ : Γ, (δ : G) * (σ * s) * (δ : G)⁻¹ = σ then (Q : k) else 0) *
      LinearMap.trace k M (ρM (σ * s)) = (Q : k) * LinearMap.trace k M (ρM σ) := by
    rw [Finset.sum_eq_single s0]
    · have hc : ∃ δ : Γ, (δ : G) * (σ * s0) * (δ : G)⁻¹ = σ :=
        ⟨δ0⁻¹, by rw [← hδ0]; simp [mul_assoc]⟩
      have ht : LinearMap.trace k M (ρM (δ0 : G) * ρM σ * ρM (δ0 : G)⁻¹) =
          LinearMap.trace k M (ρM σ) := by
        rw [LinearMap.trace_mul_comm, ← map_mul, ← map_mul]
        simp
      rw [if_pos hc, ← hδ0, map_mul ρM, map_mul ρM, ht]
    · intro s hs hne
      rw [if_neg, zero_mul]
      rintro ⟨δ, hδ⟩
      apply hne
      apply huniq s
      refine ⟨hs, δ⁻¹, ?_⟩
      simp only [OneMemClass.coe_one, mul_one, InvMemClass.coe_inv, inv_inv]
      calc (δ : G)⁻¹ * σ * δ = (δ : G)⁻¹ * ((δ : G) * (σ * s) * (δ : G)⁻¹) * δ := by rw [hδ]
        _ = σ * s := by group
    · intro h; exact absurd hs0 h
  rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl hsum, Finset.sum_sub_distrib, hone]
  ring

theorem finiteLevelTraceAlgebra_holds : PadicSections.G.FiniteLevelTraceAlgebra.Stmt :=
  of_T3 PadicSections.G.ConjugationTraceFormulaProof.conjugationTraceFormula_holds

end FiniteLevelTraceAlgebraProof

end G
end PadicSections
