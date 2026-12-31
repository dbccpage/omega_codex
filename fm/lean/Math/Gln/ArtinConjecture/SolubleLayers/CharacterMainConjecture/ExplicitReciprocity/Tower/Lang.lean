import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.LangRing
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed pow_tendsto exists_lim_pow shift_mono q_ne)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

theorem exists_twist (U : Unif p K) {b b' : K} (h0 : b ≠ 0) (h1 : ‖b‖ < 1) (h : ‖b'‖ = ‖b‖) :
    ∃ c : Emb p K → ℂ_[p], (∀ τ, c τ ∈ CompletedUnramifiedField p K ∧ c τ ≠ 0) ∧ ∀ {κ : Type} [Fintype κ] (G : Cover p K κ) (d : Emb p K → ℂ_[p]),
      (HasCurve G fun τ y => d τ * lam U b τ y) ↔ HasCurve G fun τ y => d τ * c τ * lam U b' τ y := by
  obtain ⟨C, hC, hC', C0, e⟩ := Lang.exists_unit U (u := b / b') (by simp [h, h0])
  refine ⟨fun τ => C (τ, 0), fun τ => ⟨hC.mem U _, C0 _⟩, fun G d => ⟨hC.hasCurve h0 h1 e, fun k => ?_⟩⟩
  simpa [C0] using hC'.hasCurve (b' := b) (by rwa [← norm_pos_iff, h, norm_pos_iff]) (h.trans_lt h1)
    (fun τ i => by rw [Pi.inv_apply, e, mul_inv, ← inv_zpow, ← map_inv₀, inv_div]; rfl) k
end ArtinSoluble.C.Rec.Tower₄
