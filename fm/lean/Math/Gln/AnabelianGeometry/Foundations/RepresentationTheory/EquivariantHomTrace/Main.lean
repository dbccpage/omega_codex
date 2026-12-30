import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EquivariantHomTrace.ValuesOnGenerators
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EquivariantHomTrace.CentralizerCount

namespace PadicSections
namespace G
namespace ConjugationTraceFormulaProof
open PadicSections.G.ConjugationTraceFormula

theorem trace_rep_conj₃ {k M G : Type} [CommRing k] [AddCommGroup M] [Module k M] [Group G]
    (ρM : Representation k G M) (d x : G) :
    LinearMap.trace k M (ρM (d * x * d⁻¹)) = LinearMap.trace k M (ρM x) := by
  rw [map_mul ρM, map_mul ρM, LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul ρM,
    inv_mul_cancel, map_one, one_mul]

theorem conjugationTraceFormula_holds : PadicSections.G.ConjugationTraceFormula.Stmt := by
  intro A k _ _ _ _ _ G _ P M _ _ _ _ _ _ _ _ Γ _ hΓ ρP ρM hfree σ
  obtain ⟨ι, hι, b, hb⟩ := hfree
  classical
  let c : Γ → A := fun ε => ∑ i, b.repr (ρP σ⁻¹ (b (1, i))) (ε, i)
  let Q : Γ → A := fun γ => ∑ ε : Γ,
    if (∃ δ : Γ, (δ : G) * (σ * ε) * (δ : G)⁻¹ = σ * γ) then c ε else 0
  have htr : ∀ γ : Γ, LinearMap.trace A P (ρP (σ * γ)⁻¹) =
      (Nat.card (centralizerIn₂ Γ (σ * γ)) : A) * Q γ := by
    intro γ
    rw [ConjugationTraceFormulaProof.trace_formula hΓ ρP b hb σ γ]
    exact ConjugationFibreCount.sum_conj_count hΓ σ c γ
  refine ⟨⟨Q, fun γ => (htr γ).symm⟩, ?_⟩
  intro q hq S hS
  have hqQ : ∀ γ, q γ = Q γ := by
    intro γ
    have : Finite (centralizerIn₂ Γ (σ * γ)) := Finite.of_injective
      (Subgroup.inclusion (inf_le_left : centralizerIn₂ Γ (σ * γ) ≤ Γ)) (Subgroup.inclusion_injective _)
    have hne : (Nat.card (centralizerIn₂ Γ (σ * γ)) : A) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    exact mul_left_cancel₀ hne ((hq γ).trans (htr γ))
  rw [ConjugationHomTrace.trace_conjHom hΓ ρP ρM b hb σ]
  simp only [hqQ]
  have hL : ∑ δ : Γ, ∑ i : ι, algebraMap A k (b.repr (ρP σ⁻¹ (b (1, i))) (δ, i)) *
      LinearMap.trace k M (ρM (σ * δ)) =
      ∑ ε : Γ, algebraMap A k (c ε) * LinearMap.trace k M (ρM (σ * ε)) := by
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    simp only [c, map_sum, Finset.sum_mul]
  rw [hL]
  symm
  calc ∑ s ∈ S, algebraMap A k (Q s) * LinearMap.trace k M (ρM (σ * s))
      = ∑ s ∈ S, ∑ ε : Γ, if (∃ δ : Γ, (δ : G) * (σ * ε) * (δ : G)⁻¹ = σ * s) then
          algebraMap A k (c ε) * LinearMap.trace k M (ρM (σ * s)) else 0 := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        simp only [Q, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun ε _ => ?_)
        split_ifs <;> simp
    _ = ∑ ε : Γ, ∑ s ∈ S, if (∃ δ : Γ, (δ : G) * (σ * ε) * (δ : G)⁻¹ = σ * s) then
          algebraMap A k (c ε) * LinearMap.trace k M (ρM (σ * s)) else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun ε _ => ?_)
        obtain ⟨s0, ⟨hs0, δ0, h0⟩, huniq⟩ := hS ε
        rw [Finset.sum_eq_single_of_mem s0 hs0
          (fun s hs hne => if_neg (fun hR => hne (huniq s ⟨hs, hR⟩)))]
        rw [if_pos ⟨δ0, h0⟩, ← h0, trace_rep_conj₃]

end ConjugationTraceFormulaProof
end G
end PadicSections
