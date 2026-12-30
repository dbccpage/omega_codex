import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TotallyRealAndCM

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.FieldFamilyRamification
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.FieldFamilies

theorem ramificationIdx_eq_one_of_not_mem {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {N : ℕ}
    {S' : Finset (Pl K)} (hS : OvN N S') (u : Pl K) (hu : u ∉ S') :
    u.asIdeal.ramificationIdx (𝓞 k) = 1 := by
  obtain ⟨hN, hd, hm⟩ := hS
  haveI := u.isPrime
  have hne : u.asIdeal.under ℤ ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot u.ne_bot
  have hpr : (u.asIdeal.under ℤ).IsPrime := inferInstance
  obtain ⟨p, hp⟩ : ∃ p : ℤ, u.asIdeal.under ℤ = Ideal.span {p} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hp)
  have hpp : Prime p := (Ideal.span_singleton_prime hp0).1 (hp ▸ hpr)
  have hpu : ((p : ℤ) : 𝓞 K) ∈ u.asIdeal := by
    have : p ∈ u.asIdeal.under ℤ := by rw [hp]; exact Ideal.mem_span_singleton_self p
    simpa [Ideal.mem_comap] using this
  have hnd : ¬ p ∣ discr K := by
    intro h
    apply hu
    rw [hm]
    have h2 : p ∣ (N : ℤ) := (h.trans (Dvd.intro_left _ rfl)).trans hd
    obtain ⟨c, hc⟩ := h2
    have : (N : 𝓞 K) = ((p : ℤ) : 𝓞 K) * ((c : ℤ) : 𝓞 K) := by
      rw [← Int.cast_mul, ← hc]; simp
    rw [this]
    exact Ideal.mul_mem_right _ _ hpu
  have hun : Algebra.IsUnramifiedAt ℤ u.asIdeal :=
    (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hpp).1 hnd u.asIdeal inferInstance hpu
  haveI : Algebra.IsUnramifiedAt (𝓞 k) u.asIdeal := Algebra.IsUnramifiedAt.of_restrictScalars ℤ u.asIdeal
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

theorem main : RecurrencesAndSeparation.PlacesOverLevelProperties → St_box := by
  intro hov hC k K _ _ _ _ _ hk hK N S S' hS hS'
  haveI : IsTotallyReal k := hk
  obtain ⟨h1, h6⟩ := ((hC k).2.2.2.2 K).2 (Or.inl hK)
  have hO : Over S S' := hov.2.2.1 k K N S S' hS hS'
  constructor
  · intro f a hp
    obtain ⟨Y, -, -, hY, -⟩ := h6 f
    exact ⟨Y, fun w hw => hY w _ (hp _ (fun h => hw ((hO w).2 h)))⟩
  · intro f b hp
    obtain ⟨Y, -, -, hY, -⟩ := h1 f
    refine ⟨Y, fun v hv => hY v b fun w hw => ?_⟩
    have hw' : w ∉ S' := fun h => hv (hw ▸ (hO w).1 h)
    exact ⟨ramificationIdx_eq_one_of_not_mem hS' w hw', hp w hw'⟩

end GeneralLinearForms.Proofs₂.FieldFamilyRamification
