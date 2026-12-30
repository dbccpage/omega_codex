import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.FieldTowerEmbeddingLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.RecurrencesAndSeparation

theorem main : St_em1 := by
  intro F M _ _ _ _ _ _ N S hS u hu u' huu
  obtain ⟨hN, hd, hm⟩ := hS
  have hI : u'.asIdeal.under (𝓞 F) = u.asIdeal.under (𝓞 F) := congrArg HeightOneSpectrum.asIdeal huu
  have hZ : u'.asIdeal.under ℤ = u.asIdeal.under ℤ := by
    rw [← Ideal.under_under (B := 𝓞 F) u'.asIdeal, ← Ideal.under_under (B := 𝓞 F) u.asIdeal, hI]
  haveI := u.isPrime
  haveI := u'.isPrime
  constructor
  · have hne : u.asIdeal.under ℤ ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot u.ne_bot
    have hpr : (u.asIdeal.under ℤ).IsPrime := inferInstance
    obtain ⟨p, hp⟩ : ∃ p : ℤ, u.asIdeal.under ℤ = Ideal.span {p} :=
      ⟨_, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hp)
    have hpp : Prime p := (Ideal.span_singleton_prime hp0).1 (hp ▸ hpr)
    have hpu : ∀ w : Pl M, w.asIdeal.under ℤ = u.asIdeal.under ℤ → ((p : ℤ) : 𝓞 M) ∈ w.asIdeal := by
      intro w hw
      have : p ∈ w.asIdeal.under ℤ := by rw [hw, hp]; exact Ideal.mem_span_singleton_self p
      simpa [Ideal.mem_comap] using this
    have hnd : ¬ p ∣ discr M := by
      intro h
      apply hu
      rw [hm]
      have h2 : p ∣ (N : ℤ) := (h.trans (Dvd.intro_left _ rfl)).trans hd
      obtain ⟨c, hc⟩ := h2
      have : (N : 𝓞 M) = ((p : ℤ) : 𝓞 M) * ((c : ℤ) : 𝓞 M) := by
        rw [← Int.cast_mul, ← hc]; simp
      rw [this]
      exact Ideal.mul_mem_right _ _ (hpu u rfl)
    have hun : Algebra.IsUnramifiedAt ℤ u'.asIdeal :=
      (NumberField.not_dvd_discr_iff_forall_mem M (𝓞 M) hpp).1 hnd u'.asIdeal inferInstance (hpu u' hZ)
    haveI : Algebra.IsUnramifiedAt (𝓞 F) u'.asIdeal := Algebra.IsUnramifiedAt.of_restrictScalars ℤ u'.asIdeal
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  · haveI : u.asIdeal.LiesOver (u.asIdeal.under (𝓞 F)) := ⟨rfl⟩
    haveI : u'.asIdeal.LiesOver (u.asIdeal.under (𝓞 F)) := ⟨hI.symm⟩
    exact Ideal.inertiaDeg_eq_of_isGaloisGroup (u.asIdeal.under (𝓞 F)) u'.asIdeal u.asIdeal Gal(M/F)

end GeneralLinearForms.Proofs₂.FieldTowerEmbeddingLemma
