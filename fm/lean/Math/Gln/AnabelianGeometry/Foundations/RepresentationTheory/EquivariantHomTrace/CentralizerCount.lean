import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EquivariantHomTrace.FreeModuleTrace

namespace PadicSections
namespace G
namespace ConjugationFibreCount
open PadicSections.G.ConjugationTraceFormula PadicSections.G.ConjugationTraceFormulaProof

theorem grp_iff {G : Type} [Group G] (ψ x d d1 : G) (hx : x = d1⁻¹ * ψ * d1) :
    d⁻¹ * ψ * d = x ↔ d * d1⁻¹ * ψ = ψ * (d * d1⁻¹) := by
  subst hx
  constructor
  · intro h
    calc d * d1⁻¹ * ψ = d * (d1⁻¹ * ψ * d1) * d1⁻¹ := by group
      _ = d * (d⁻¹ * ψ * d) * d1⁻¹ := by rw [h]
      _ = ψ * (d * d1⁻¹) := by group
  · intro h
    calc d⁻¹ * ψ * d = d⁻¹ * (ψ * (d * d1⁻¹)) * d1 := by group
      _ = d⁻¹ * ((d * d1⁻¹) * ψ) * d1 := by rw [h]
      _ = d1⁻¹ * ψ * d1 := by group

variable {G : Type} [Group G]

theorem hf {Γ : Subgroup G} (hΓ : Γ.Normal) (σ : G) (γ δ ε : Γ) :
    conjInvElement hΓ σ δ * γ * δ = ε ↔ (δ : G)⁻¹ * (σ * γ) * δ = σ * ε := by
  rw [← Subtype.coe_inj]
  simp only [conjInvElement, Subgroup.coe_mul]
  constructor
  · intro h; rw [← h]; group
  · intro h
    calc σ⁻¹ * (δ : G)⁻¹ * σ * γ * δ = σ⁻¹ * ((δ : G)⁻¹ * (σ * γ) * δ) := by group
      _ = ε := by rw [h]; group

def commutingEquivCentralizer (Γ : Subgroup G) (ψ : G) :
    {z : Γ // (z : G) * ψ = ψ * z} ≃ centralizerIn₂ Γ ψ where
  toFun z := ⟨z.1.1, Subgroup.mem_inf.2 ⟨z.1.2, Subgroup.mem_centralizer_singleton_iff.2 z.2⟩⟩
  invFun x := ⟨⟨x.1, (Subgroup.mem_inf.1 x.2).1⟩,
    Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 x.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
theorem fib_card {Γ : Subgroup G} [Fintype Γ] (hΓ : Γ.Normal) (σ : G) (γ ε : Γ)
 :
    (Finset.univ.filter (fun δ : Γ => conjInvElement hΓ σ δ * γ * δ = ε)).card =
      if (∃ δ : Γ, (δ : G) * (σ * ε) * (δ : G)⁻¹ = σ * γ) then Nat.card (centralizerIn₂ Γ (σ * γ)) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨δ1, h1⟩ := h
    have hx : σ * (ε : G) = (δ1 : G)⁻¹ * (σ * γ) * δ1 := by rw [← h1]; group
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Equiv.subtypeEquiv (Equiv.mulRight δ1⁻¹) (fun δ => ?_)).trans
      (commutingEquivCentralizer Γ (σ * γ)))
    rw [hf hΓ σ γ δ ε, grp_iff _ _ _ _ hx]
    simp only [Equiv.coe_mulRight, Subgroup.coe_mul, Subgroup.coe_inv]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro δ _ hδ
    rw [hf hΓ σ γ δ ε] at hδ
    exact h ⟨δ, by rw [← hδ]; group⟩

open Classical in
theorem sum_conj_count {Γ : Subgroup G} [Fintype Γ] (hΓ : Γ.Normal) (σ : G) {A : Type}
    [CommRing A] (c : Γ → A) (γ : Γ) :
    ∑ δ : Γ, c (conjInvElement hΓ σ δ * γ * δ) = (Nat.card (centralizerIn₂ Γ (σ * γ)) : A) *
      ∑ ε : Γ, if (∃ δ : Γ, (δ : G) * (σ * ε) * (δ : G)⁻¹ = σ * γ) then c ε else 0 := by
  classical
  calc ∑ δ : Γ, c (conjInvElement hΓ σ δ * γ * δ)
      = ∑ δ : Γ, ∑ ε : Γ, if conjInvElement hΓ σ δ * γ * δ = ε then c ε else 0 := by
        refine Finset.sum_congr rfl (fun δ _ => ?_)
        rw [Finset.sum_ite_eq]; simp
    _ = ∑ ε : Γ, ∑ δ : Γ, if conjInvElement hΓ σ δ * γ * δ = ε then c ε else 0 := Finset.sum_comm
    _ = ∑ ε : Γ, ((Finset.univ.filter (fun δ : Γ => conjInvElement hΓ σ δ * γ * δ = ε)).card : A) * c ε := by
        refine Finset.sum_congr rfl (fun ε _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ε _ => ?_)
        rw [fib_card hΓ σ γ ε]
        split_ifs <;> simp

end ConjugationFibreCount
end G
end PadicSections
