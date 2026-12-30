import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.TopCycleBoundary
noncomputable section
open Filter Topology
namespace ArtinAllFields.Ch.PD
variable {Γ V M : Type} [Group Γ] [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {X : Set V} [MulAction Γ X] {D n : ℕ} {B : Set X}

theorem IsProper.exists_net (h : IsProper Γ X) (cp : IsCompact B) : ∃ (P H : List X → List X →₀ ℤ) (B' : Set X), IsOp Γ P ∧ Eqv Γ H ∧ IsCompact B' ∧
    (∀ s, bd (H s) = dl s - P s - cob H s) ∧ (∀ s r, H s r ≠ 0 → r.length = s.length + 1) ∧
    (∀ r, ∀ p ∈ B, p ∈ hull r → CochainSupportedOn B' (P · r) ∧ CochainSupportedOn B' (H · r)) ∧ {r | (∃ p ∈ B, p ∈ hull r) ∧ ∃ s, P s r ≠ 0}.Finite := by
  have := h.isOpen.locallyCompactSpace
  obtain ⟨δ, pos, c⟩ := cp.exists_isCompact_cthickening
  obtain ⟨P, H, N⟩ := Top.exists_isNet h cp pos c
  exact ⟨P, H, _, N.isOp, N.eqv, c, N.bd, N.len, fun r p a b => ⟨fun s k => (N.on a b s k).imp fun q m => ⟨Metric.closedBall_subset_cthickening a δ m.1, m.2⟩,
    fun s k => (N.onH r p a b s k).imp fun q m => ⟨Metric.closedBall_subset_cthickening a δ m.1, m.2⟩⟩, N.fin⟩

theorem IsProper.exists_cycle (h : IsProper Γ X) (o : Orient X D) (inv : o.Inv Γ) (cp : IsCompact B) :
    ∃ z : List X → ℤ, IsCh (1 : Representation ℤ Γ ℤ) (D + 1) z ∧ Off B (bdry z) ∧ ∀ p ∈ B, pair (o.θ p) z = 1 := Top.cycle h o inv cp

theorem IsProper.bounds (h : IsProper Γ X) (o : Orient X D) (cp : IsCompact B) {ρ : Representation ℤ Γ M} {x : List X → M} (ch : IsCh ρ n x) (lt : D < n)
    (cl : Off B (bdry x)) (deg : ∀ p ∈ B, pair (o.θ p) x = 0) : ∃ y, IsCh ρ (n + 1) y ∧ Off B (x - bdry y) := Top.bounds h o cp ch lt cl deg

end ArtinAllFields.Ch.PD
