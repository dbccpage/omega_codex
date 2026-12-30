import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SatakeParabolic.OrbitCounting

open scoped Classical

namespace GeneralLinearForms.GodementJacquet.SatakeParabolic
open GeneralLinearForms.Proofs₂.HeckeDoubleCosetCommutation

variable {G M1 M2 : Type} [Group G] [Group M1] [Group M2] {K N : Subgroup G} {K1 : Subgroup M1} {K2 : Subgroup M2} {bl : M1 → M2 → G}

theorem pure_main (P : Par K N K1 K2 bl) {t : G} (hf : (O K t).Finite) {Q : Type} (ps : Finset Q) (s1 : Q → M1) (s2 : Q → M2)
    (O1 : Q → Finset (M1 ⧸ K1)) (O2 : Q → Finset (M2 ⧸ K2)) (h1 : ∀ p ∈ ps, ∀ α, α ∈ O1 p ↔ α ∈ O K1 (s1 p))
    (h2 : ∀ p ∈ ps, ∀ β, β ∈ O2 p ↔ β ∈ O K2 (s2 p))
    (hdisj : ∀ p ∈ ps, ∀ p' ∈ ps, ∀ α β, α ∈ O1 p → α ∈ O1 p' → β ∈ O2 p → β ∈ O2 p' → p = p')
    (hcov : ∀ h ∈ O K t, ∃ p ∈ ps, ∃ α ∈ O1 p, ∃ β ∈ O2 p, Rel K N K1 K2 bl h α β)
    (c : Q → ℕ) (hc : ∀ p ∈ ps, ∃ α ∈ O1 p, ∃ β ∈ O2 p, (hf.toFinset.filter fun h => Rel K N K1 K2 bl h α β).card = c p)
    (θ : G → ℂ) (hN : ∀ n ∈ N, ∀ g, θ (n * g) = θ g) (hK : ∀ g, ∀ κ ∈ K, θ (g * κ) = θ g) :
    ∑ᶠ h ∈ O K t, θ h.out = ∑ p ∈ ps, (c p : ℂ) * ∑ α ∈ O1 p, ∑ β ∈ O2 p, θ (bl α.out β.out) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  have key : ∀ h ∈ hf.toFinset, θ h.out =
      ∑ p ∈ ps, ∑ α ∈ O1 p, ∑ β ∈ O2 p, if Rel K N K1 K2 bl h α β then θ (bl α.out β.out) else 0 := by
    intro h hh
    obtain ⟨p₀, hp₀, α₀, hα₀, β₀, hβ₀, hR⟩ := hcov h (hf.mem_toFinset.1 hh)
    have e3 : (∑ β ∈ O2 p₀, if Rel K N K1 K2 bl h α₀ β then θ (bl α₀.out β.out) else 0) = θ (bl α₀.out β₀.out) := by
      rw [Finset.sum_eq_single_of_mem β₀ hβ₀ (fun β _ hne => if_neg fun hr => hne (rel_uniq P hr hR).2), if_pos hR]
    have e2 : (∑ α ∈ O1 p₀, ∑ β ∈ O2 p₀, if Rel K N K1 K2 bl h α β then θ (bl α.out β.out) else 0) = θ (bl α₀.out β₀.out) := by
      rw [Finset.sum_eq_single_of_mem α₀ hα₀ (fun α _ hne => Finset.sum_eq_zero fun β _ =>
        if_neg fun hr => hne (rel_uniq P hr hR).1), e3]
    rw [Finset.sum_eq_single_of_mem p₀ hp₀ (fun p hp hne => Finset.sum_eq_zero fun α hα => Finset.sum_eq_zero fun β hβ =>
      if_neg fun hr => hne (by
        obtain ⟨rfl, rfl⟩ := rel_uniq P hr hR
        exact hdisj p hp p₀ hp₀ _ _ hα hα₀ hβ hβ₀)), e2, rel_val P hN hK hR]
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨α₀, hα₀, β₀, hβ₀, hcard⟩ := hc p hp
  obtain ⟨k1, hk1, rfl⟩ := orb_tr ((h1 p hp α₀).1 hα₀) ((h1 p hp α).1 hα)
  obtain ⟨k2, hk2, rfl⟩ := orb_tr ((h2 p hp β₀).1 hβ₀) ((h2 p hp β).1 hβ)
  rw [count_eq P hf α₀ β₀ hk1 hk2, hcard]

end GeneralLinearForms.GodementJacquet.SatakeParabolic
