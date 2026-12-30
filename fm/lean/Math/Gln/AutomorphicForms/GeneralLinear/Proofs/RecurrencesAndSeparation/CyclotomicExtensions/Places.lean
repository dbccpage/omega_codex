import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.CyclotomicExtensions.ResidueDegrees

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.CyclotomicExtensionPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RecurrencesAndSeparation

theorem main : St_pt → CyclotomicDiscriminantPrimes → CyclotomicPlaceDegrees := by
  intro hpt hcy F K F' K' _ _ _ _ _ _ _ _ _ _ _ m _ _ _ N S hOv v hvS hq v' hv'
  subst hv'
  obtain ⟨hN0, hNd, hS⟩ := hOv
  have hd1 := deg_one m v' hq
  have hm1 : ((m + 1 : ℕ) : 𝓞 K') ∈ v'.asIdeal := by
    rw [← nat_up (K := K), ← hq]; exact Ideal.absNorm_mem _
  have hm := m_out v' m hm1
  have hn' : Ideal.absNorm v'.asIdeal = m + 1 := by
    rw [((hpt K K').2.1 v').1, hd1, pow_one, hq]
  refine ⟨hd1, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (hpt F' K').2.1 v'
    obtain ⟨h3, h4⟩ := big_q (F := F) m (v'.under (𝓞 F')) (by rw [nat_up]; exact hm)
    exact pow_one_of h3 h2 (h1.symm.trans hn') h4
  · have : v'.asIdeal.IsPrime := v'.isPrime
    obtain ⟨p, hp, hpm, hpv⟩ := prime_in v'.asIdeal (m + 1) (Nat.succ_ne_zero m) hm1
    have hNv : (N : 𝓞 K') ∉ v'.asIdeal := by
      rw [← nat_up (K := K), ← hS]; exact hvS
    have hpN : ¬ p ∣ N := by
      rintro ⟨c, rfl⟩
      apply hNv
      rw [Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ hpv
    have hpK : ¬ (p : ℤ) ∣ discr K := by
      intro h
      apply hpN
      have : (p : ℤ) ∣ (N : ℤ) := h.trans ((Dvd.intro_left _ rfl).trans hNd)
      exact Int.natCast_dvd_natCast.1 this
    have hpm' : ¬ p ∣ m := by
      intro h
      exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 hpm))
    have hK' := hcy K K' m p hp hpK hpm'
    have hd : ((discr K').natAbs : 𝓞 K') ∉ v'.asIdeal :=
      cop_out v'.asIdeal v'.isPrime.ne_top hp (by rwa [← Int.natCast_dvd]) hpv
    rw [Nat.cast_mul]
    intro h
    rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
    · exact hNv h
    · exact hd h

end GeneralLinearForms.Proofs₂.CyclotomicExtensionPlaces
