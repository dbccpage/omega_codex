import Mathlib

namespace PadicSections
namespace G

theorem ncard_fixed_roots_eq_card_fixedBy {G A : Type} [Group G] (act : G → A → A)
    (hone : ∀ y, act 1 y = y) (hmul : ∀ a b y, act (a * b) y = act a (act b y))
    (β : A) (C : Subgroup G) (hC : ∀ σ, act σ β = β ↔ σ ∈ C) (Rt : Set A)
    (hRt : ∀ α, α ∈ Rt ↔ ∃ σ, act σ β = α) (M : Subgroup G) [M.Normal] (H : Subgroup (G ⧸ M))
    (hCH : ∀ σ, σ ∈ C ↔ (σ : G ⧸ M) ∈ H) (x : G) :
    {α | α ∈ Rt ∧ act x α = α}.ncard =
      Nat.card (MulAction.fixedBy ((G ⧸ M) ⧸ H) (x : G ⧸ M)) := by
  classical
  have hrel : ∀ σ τ : G, act σ β = act τ β ↔ σ⁻¹ * τ ∈ C := by
    intro σ τ
    rw [← hC, hmul]
    constructor
    · intro h; rw [← h, ← hmul, inv_mul_cancel, hone]
    · intro h
      have := congrArg (act σ) h
      rwa [← hmul, mul_inv_cancel, hone, eq_comm] at this
  have hcos : ∀ σ τ : G, (QuotientGroup.mk (σ : G ⧸ M) : (G ⧸ M) ⧸ H) = QuotientGroup.mk (τ : G ⧸ M)
      ↔ σ⁻¹ * τ ∈ C := by
    intro σ τ
    rw [QuotientGroup.eq, hCH]
    simp
  have hfix : ∀ σ : G, (x : G ⧸ M) • (QuotientGroup.mk (σ : G ⧸ M) : (G ⧸ M) ⧸ H) =
      QuotientGroup.mk ((x * σ : G) : G ⧸ M) := by
    intro σ
    rw [MulAction.Quotient.smul_mk]
    rfl
  rw [Nat.card_coe_set_eq]
  choose sg hsg using fun α : {α | α ∈ Rt ∧ act x α = α} => (hRt α.1).1 α.2.1
  refine Set.ncard_congr (fun α hα => (QuotientGroup.mk ((sg ⟨α, hα⟩ : G) : G ⧸ M) : (G ⧸ M) ⧸ H))
    ?_ ?_ ?_
  · intro α hα
    rw [MulAction.mem_fixedBy, hfix, hcos, ← hrel, hmul, hsg]
    exact hα.2
  · intro α α' hα hα' h
    rw [hcos, ← hrel, hsg, hsg] at h
    exact h
  · intro q hq
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MulAction.mem_fixedBy, hfix, hcos, ← hrel, hmul] at hq
    refine ⟨act σ β, ⟨(hRt _).2 ⟨σ, rfl⟩, hq⟩, ?_⟩
    rw [hcos, ← hrel, hsg]

end G
end PadicSections
