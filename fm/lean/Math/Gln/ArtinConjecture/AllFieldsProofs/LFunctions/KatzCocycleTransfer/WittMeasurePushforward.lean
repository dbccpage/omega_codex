import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.WittMeasurePushforward
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.WittMeasurePushforward

theorem witt_norm {p : ℕ} [Fact p.Prime] {w : ℂ_[p]} (hw : w ∈ ArtinSoluble.Z.K.Witt p) : ‖w‖ ≤ 1 := by
  have h : closure (↑(Subring.closure {z : ℂ_[p] | ∃ n : ℕ, ¬ p ∣ n ∧ z ^ n = 1}) : Set ℂ_[p]) ⊆ {z | ‖z‖ ≤ 1} := by
    refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const)
    intro z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      obtain ⟨n, hn, e⟩ := hx
      have n0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
      have := congrArg norm e
      rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) n0] at this
      exact this.le
    | zero => simp
    | one => simp
    | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    | neg x _ hx => simpa using hx
    | mul x y _ _ hx hy => exact (norm_mul x y).trans_le (mul_le_one₀ hx (norm_nonneg _) hy)
  exact h hw

end ArtinAllFieldsLemmas.WittMeasurePushforward

namespace ArtinAllFieldsProofs.Z.X

theorem headDistPush_holds : ArtinAllFieldsProofs.Z.X.HeadDistPush := by
  unfold ArtinAllFieldsProofs.Z.X.HeadDistPush
  intro p _ E _ _ n _ Y _ g hg μ hμ w hw
  refine ⟨w • μ.comp (LinearMap.funLeft ℂ_[p] ℂ_[p] g), ⟨fun f hf hs r hr => ?_, fun f hf hs h => ?_⟩, fun f => rfl⟩
  · show ‖w * μ (f ∘ g)‖ ≤ r
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ArtinAllFieldsLemmas.WittMeasurePushforward.witt_norm hw)).trans
      (hμ.bound (f ∘ g) (hf.comp hg.continuous) (hs.comp_homeomorph hg.homeomorph) r fun x => hr (g x))
  · show w * μ (f ∘ g) ∈ ArtinSoluble.Z.K.Witt p
    exact (ArtinSoluble.Z.K.Witt p).mul_mem hw
      (hμ.witt (f ∘ g) (hf.comp hg.continuous) (hs.comp_homeomorph hg.homeomorph) fun x => h (g x))

end ArtinAllFieldsProofs.Z.X
