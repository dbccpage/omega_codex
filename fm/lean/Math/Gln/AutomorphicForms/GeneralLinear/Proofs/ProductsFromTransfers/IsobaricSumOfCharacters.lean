import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricSumOfCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → St_a0 → St_a1 → St_aC := by
  intro hq hok ha0 ha1 k K _ _ _ _ _ S S' e hst hov hc
  have hc' := hc
  obtain ⟨f, hf⟩ := hc
  obtain ⟨Y, hY⟩ := hst.1 f _ hf
  have haut : Aut S' (ch (characterBaseChange K e)) := by
    refine (ha0 K S' _).2 ⟨Y, fun w hw => ?_⟩
    have := hY w hw
    simpa [ch, characterBaseChange] using this
  obtain ⟨m, hm, hev⟩ := haut
  obtain ⟨n, hn, hsz⟩ := ha1 K S' m hm
  obtain ⟨hq2, hinf, -⟩ := hq K
  obtain ⟨w0, hw0⟩ := Infinite.exists_notMem_finset S'
  have hn1 : n = 1 := by
    have := (hsz w0 hw0).1
    rw [hev w0 hw0] at this
    simpa [ch] using this.symm
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := hev w0 hw0
    simp [ev, ch] at this
  have hm1 : m.card = 1 := by
    have : 0 < m.card := Multiset.card_pos.2 hm0
    omega
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 hm1
  obtain ⟨hxc, -⟩ := hm x (Multiset.mem_singleton_self x)
  have hE : ∀ w ∉ S', (x.2 w).map (· * ((q w ^ x.1 : ℝ) : ℂ)) = {characterBaseChange K e w} := by
    intro w hw
    have := hev w hw
    simpa [ev, ch] using this
  have hnE : ∀ w ∉ S', ‖characterBaseChange K e w‖ = 1 := by
    intro w hw
    have hv : w.under (𝓞 k) ∉ S := fun h => hw ((hov w).2 h)
    have := ((hok.api k).nrm S _ hc' _ hv).1
    simp only [ch, Multiset.prod_singleton] at this
    simp [characterBaseChange, this]
  have hy : x.1 = 0 := by
    obtain ⟨c, hc⟩ : ∃ c, x.2 w0 = {c} := by
      apply Multiset.card_eq_one.1
      have := congrArg Multiset.card (hE w0 hw0)
      simpa using this
    have h1 := ((hok.api K).nrm S' _ hxc w0 hw0).1
    have h2 := hE w0 hw0
    rw [hc] at h1 h2
    simp only [Multiset.prod_singleton] at h1
    simp only [Multiset.map_singleton, Multiset.singleton_inj] at h2
    have h3 := congrArg norm h2
    have hq0 : (0 : ℝ) < q w0 := by linarith [hq2 w0]
    rw [norm_mul, h1, hnE w0 hw0, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _)] at h3
    have hq1 : (1 : ℝ) < q w0 := by linarith [hq2 w0]
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd h3 (Real.rpow_lt_one_of_one_lt_of_neg hq1 h).ne
    · exact absurd h3 (Real.one_lt_rpow hq1 h).ne'
  refine (hok.api K).congr S' _ _ (fun w hw => ?_) hxc
  have := hE w hw
  rw [hy] at this
  simpa [ch] using this

end GeneralLinearForms.Proofs₂.IsobaricSumOfCharacters
