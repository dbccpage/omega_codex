import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem continuous_repr_of_congruent_one_on_open_subgroup {l : ℕ} [Fact l.Prime] {G M ι : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [Module ℤ_[l] M] (b : Module.Basis ι ℤ_[l] M)
    (ρ : G →* (M ≃ₗ[ℤ_[l]] M))
    (hρ : ∀ c : ℕ, ∃ U : Subgroup G, IsOpen (U : Set G) ∧
      ∀ g ∈ U, ∀ x : M, ∃ y : M, ρ g x - x = ((l : ℤ_[l]) ^ c) • y) (i j : ι) :
    Continuous fun g => b.repr (ρ g (b j)) i := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (l : ℝ) ^ (-(c : ℤ)) < ε := PadicInt.exists_pow_neg_lt l hε
  obtain ⟨U, hU, hUρ⟩ := hρ c
  have hopen : IsOpen {g : G | g₀⁻¹ * g ∈ U} := hU.preimage (continuous_const_mul g₀⁻¹)
  have hmem : g₀ ∈ {g : G | g₀⁻¹ * g ∈ U} := by simp [U.one_mem]
  filter_upwards [hopen.mem_nhds hmem] with g hg
  obtain ⟨y, hy⟩ := hUρ _ hg (b j)
  have e : ρ g (b j) - ρ g₀ (b j) = ((l : ℤ_[l]) ^ c) • ρ g₀ y := by
    have : ρ g = ρ g₀ * ρ (g₀⁻¹ * g) := by rw [← map_mul, mul_inv_cancel_left]
    rw [this, LinearEquiv.mul_apply, ← map_sub, hy, map_smul]
  rw [dist_eq_norm, ← Finsupp.sub_apply, ← map_sub, e, map_smul, Finsupp.smul_apply,
    smul_eq_mul, norm_mul, norm_pow, PadicInt.norm_p]
  calc ((l : ℝ)⁻¹) ^ c * ‖b.repr (ρ g₀ y) i‖ ≤ ((l : ℝ)⁻¹) ^ c * 1 := by
        gcongr; exact PadicInt.norm_le_one _
    _ = (l : ℝ) ^ (-(c : ℤ)) := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
    _ < ε := hc

end G
end PadicSections
