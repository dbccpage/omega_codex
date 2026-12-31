import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.SeparatingRootCounts
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.HeckeCharacters.FormOnGL1

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterPowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Hk GeneralLinearForms.Proofs₂.HeckeCharacterExistence GeneralLinearForms.GodementJacquet.GLOneFormFromCharacter GeneralLinearForms.ComplexPlaces

variable {K : Type} [Field K] [NumberField K]

theorem ac_pow (m : (K →+* ℂ) → ℤ) (t : (K →+* ℂ) → ℝ) {x : K} (hx : x ≠ 0) (n : ℕ) : ac m t (x ^ n) = ac m t x ^ n := by
  induction n with
  | zero =>
    have h1 := ac_mul m t (one_ne_zero (α := K)) (one_ne_zero (α := K))
    rw [mul_one] at h1
    have h2 : ac m t (1 : K) ≠ 0 := norm_ne_zero_iff.1 (by rw [ac_norm _ _ (one_ne_zero (α := K))]; exact one_ne_zero)
    rw [pow_zero, pow_zero]
    exact (mul_eq_left₀ h2).1 h1.symm
  | succ n ih => rw [pow_succ, pow_succ, ac_mul _ _ (pow_ne_zero _ hx) hx, ih]

theorem main : Hk.St_avoid → Hk.CharacterTrivialOnUnitsInfiniteOrder → Hk.ExistsFormOfUnramifiedCharacter → UnramifiedCharactersIndependent := by
  intro hav hA hV K _ _ V fd hfd
  have h0 := classNumber_pos K
  have ex : ∀ v : Pl K, ∃ π : 𝓞 K, v.asIdeal ^ classNumber K = Ideal.span {π} := fun v => by
    have hv : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
    have : ClassGroup.mk0 ((⟨_, hv⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ classNumber K) = 1 := by
      rw [map_pow]; exact pow_card_eq_one
    exact ((ClassGroup.mk0_eq_one_iff (pow_mem hv _)).1 this).1
  choose π hπ using ex
  have π0 : ∀ v, π v ≠ 0 := fun v h => pow_ne_zero _ v.ne_bot ((hπ v).trans (by simp [h]))
  have c0 : ∀ {x : 𝓞 K}, x ≠ 0 → (x : K) ≠ 0 := fun h => RingOfIntegers.coe_ne_zero_iff.2 h
  let Γ : AddSubgroup (((K →+* ℂ) → ℤ) × ((K →+* ℂ) → ℝ)) :=
    { carrier := {g | ∀ u : (𝓞 K)ˣ, ac g.1 g.2 ((u : 𝓞 K) : K) = 1}
      add_mem' := fun a b u => (ac_add _ _ _ _ (c0 u.ne_zero)).trans (by rw [a u, b u, mul_one])
      zero_mem' := fun u => ac_zero _
      neg_mem' := fun {g} a u => by
        have := ac_add g.1 (-g.1) g.2 (-g.2) (c0 u.ne_zero)
        rwa [add_neg_cancel, add_neg_cancel, ac_zero, a u, one_mul, eq_comm] at this }
  have b0 : ∀ v v', (π v : K) ^ fd v' / (π v' : K) ^ fd v ≠ 0 := fun v v' =>
    div_ne_zero (pow_ne_zero _ (c0 (π0 v))) (pow_ne_zero _ (c0 (π0 v')))
  obtain ⟨g, hg⟩ := hav (Multiplicative Γ) (Pl K × Pl K) ((V ×ˢ V).filter fun p => p.1 ≠ p.2)
    (fun p => ⟨⟨fun g => ac g.toAdd.1.1 g.toAdd.1.2 ((π p.1 : K) ^ fd p.2 / (π p.2 : K) ^ fd p.1), ac_zero _⟩,
      fun a b => ac_add _ _ _ _ (b0 _ _)⟩) fun p hp => by
    obtain ⟨hpV, hne⟩ := Finset.mem_filter.1 hp
    have hp2 : p.2 ∈ V := (Finset.mem_product.1 hpV).2
    obtain ⟨m, t, a, b⟩ := hA K _ (b0 p.1 p.2) fun n hn u e => hne (by
      rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ (c0 (π0 _))))] at e
      have e1 : (π p.1 ^ fd p.2) ^ n = u * (π p.2 ^ fd p.1) ^ n := by exact_mod_cast e
      have e2 : (π p.2 ^ fd p.1) ^ n = ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (π p.1 ^ fd p.2) ^ n := by
        rw [e1, ← mul_assoc, Units.inv_mul, one_mul]
      have i2 : π p.1 ∈ p.1.asIdeal :=
        Ideal.pow_le_self h0.ne' (hπ _ ▸ Ideal.mem_span_singleton_self _)
      have i1 := p.1.isPrime.mem_of_pow_mem (fd p.1) (p.1.isPrime.mem_of_pow_mem n
        (e2 ▸ Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Ideal.pow_mem_of_mem _ i2 _ (hfd p.2 hp2)) n hn)))
      rw [← Ideal.span_singleton_le_iff_mem, ← hπ] at i1
      have := p.1.isPrime
      exact (HeightOneSpectrum.ext (p.2.isMaximal.eq_of_le this.ne_top (Ideal.IsPrime.le_of_pow_le i1))).symm)
    exact ⟨.ofAdd ⟨(m, t), a⟩, b⟩
  obtain ⟨⟨m, t⟩, hu⟩ := g
  refine ⟨fun v => ac m t (π v), ⟨fun v => ac_norm _ _ (c0 (π0 v)), fun u hu1 u' hu2 h => ?_⟩, fun N => ?_⟩
  · have h1 := ac_mul m t (b0 u u') (pow_ne_zero (fd u) (c0 (π0 u')))
    rw [div_mul_cancel₀ _ (pow_ne_zero (fd u) (c0 (π0 u'))), ac_pow _ _ (c0 (π0 u)), ac_pow _ _ (c0 (π0 u'))] at h1
    have hn : ac m t (π u' : K) ^ fd u ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [ac_norm _ _ (c0 (π0 _))]; exact one_ne_zero))
    simp only
    rw [h1, mul_div_cancel_right₀ _ hn]
    exact hg (u, u') (by simp [hu1, hu2, h])
  · obtain ⟨f, hf⟩ := form_char hV π π0 hπ (N • m) (N • t) fun u => by
      rw [ac_smul _ _ (c0 u.ne_zero), show ac m t ((u : 𝓞 K) : K) = 1 from hu u, one_pow]
    exact ⟨f, fun v => by simpa only [ac_smul _ _ (c0 (π0 v))] using hf v⟩

end GeneralLinearForms.Proofs₂.HeckeCharacterPowers
