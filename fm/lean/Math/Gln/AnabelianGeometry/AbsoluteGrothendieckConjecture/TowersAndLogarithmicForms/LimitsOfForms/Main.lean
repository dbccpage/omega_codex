import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LimitsOfForms.PointConvergence

namespace AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
open AbsoluteGrothendieck.L0 Filter Topology MvPolynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lim_main : LimitProperties p := by
  intro U Ω _ _ _ _ _ n δ Cht Ch hiso hF hne hco
  have hB : ∀ᶠ t in (U : Filter ℕ), IsBihomogeneous₂ p δ (Cht t) := hF.mono fun _ h => h.2.1
  have hL2 : ∀ (yt : ℕ → Fin n → Ω) (y : Fin n → Ω), y ≠ 0 → Tendsto yt (U : Filter ℕ) (𝓝 y) →
      (∀ᶠ t in (U : Filter ℕ), Supp p (Cht t) (yt t)) → Supp p Ch y :=
    fun yt y hy hyt hS => lm_supp hiso hB hco hy hyt hS
  have hChF : SplitsOnHyperplanes p Ω δ Ch := by
    refine ⟨hne, lm_bi hB hco, isSymmetricUpToScalar_of_tendsto hiso hF hco, fun θ hθ => ?_⟩
    obtain ⟨ct, yt, c, y, hall, hyt, hyne, hlp, hperp⟩ :=
      lm_pts hiso hF hco (tendsto_const_nhds : Tendsto (fun _ : ℕ => θ) _ _) hθ
    exact ⟨c, y, hlp, fun i => ⟨hperp i, hL2 _ _ (hyne i) (hyt i) (hall.mono fun t ht => (ht.2.2.2 i).2)⟩⟩
  refine ⟨hChF, hL2, fun θt θ hθ hne' => ?_⟩
  obtain ⟨ct, yt, c, y, hall, hyt, hyne, hlp, hperp⟩ := lm_pts hiso hF hco hθ hne'
  have hSy : ∀ i, Supp p Ch (y i) := fun i =>
    hL2 _ _ (hyne i) (hyt i) (hall.mono fun t ht => (ht.2.2.2 i).2)
  refine ⟨hall.mono fun t ht => ht.2.1, fun yt' hyt' => ?_, fun y' hy' hperp' hS' => ?_⟩
  · have hex : ∀ᶠ t in (U : Filter ℕ), ∃ i, ∃ la : Ω, la ≠ 0 ∧ la • yt' t = yt t i := by
      refine (hall.and hyt').mono fun t ⟨ht, h1, h2, h3⟩ => ?_
      obtain ⟨i, la, hla⟩ := (SplitForms.factor_smul_iff_hyperplane_and_supp ht.1 ht.2.1 ht.2.2.1 h1).mpr ⟨h2, h3⟩
      have hla0 : la ≠ 0 := by rintro rfl; apply h1; rw [hla, zero_smul]
      exact ⟨i, la⁻¹, inv_ne_zero hla0, by rw [hla, smul_smul, inv_mul_cancel₀ hla0, one_smul]⟩
    obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ t in (U : Filter ℕ), ∃ la : Ω, la ≠ 0 ∧ la • yt' t = yt t i := by
      by_contra hc
      have hc' := not_exists.mp hc
      have h2 : ∀ᶠ t in (U : Filter ℕ), ∀ i, ¬ ∃ la : Ω, la ≠ 0 ∧ la • yt' t = yt t i :=
        Filter.eventually_all.mpr fun i => Ultrafilter.eventually_not.mpr (hc' i)
      obtain ⟨t, h3, h4⟩ := (hex.and h2).exists
      obtain ⟨i, hi⟩ := h3
      exact h4 i hi
    have hch : ∀ t, ∃ la : Ω, (∃ la' : Ω, la' ≠ 0 ∧ la' • yt' t = yt t i) → la • yt' t = yt t i := by
      intro t
      by_cases h : ∃ la' : Ω, la' ≠ 0 ∧ la' • yt' t = yt t i
      · obtain ⟨la, -, h1⟩ := h; exact ⟨la, fun _ => h1⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose la hla using hch
    exact ⟨la, y i, hyne i, (hyt i).congr' (hi.mono fun t ht => (hla t ht).symm), hperp i, hSy i⟩
  · obtain ⟨i, la, hla⟩ := (SplitForms.factor_smul_iff_hyperplane_and_supp hChF hne' hlp hy').mpr ⟨hperp', hS'⟩
    have hla0 : la ≠ 0 := by rintro rfl; apply hy'; rw [hla, zero_smul]
    refine ⟨fun t => la • yt t i, by rw [hla]; exact (hyt i).const_smul la, hall.mono fun t ht => ⟨?_, ?_, ?_⟩⟩
    · exact smul_ne_zero hla0 ((SplitForms.ne_zero_of_linProd_ne_zero₂ (ht.2.2.1 ▸ ht.2.1)).2 i)
    · rw [SplitForms.sum_mul_smul_apply₂, (ht.2.2.2 i).1, mul_zero]
    · exact SplitForms.supp_smul_of_ne_zero hla0 (ht.2.2.2 i).2

end
end AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
