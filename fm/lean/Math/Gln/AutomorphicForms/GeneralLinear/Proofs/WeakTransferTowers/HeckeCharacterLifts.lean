import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.UnramifiedCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.ComplexPlaces.HeckeCharacterPowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterLifts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Hk GeneralLinearForms.Proofs₂.HeckeCharacterExistence GeneralLinearForms.GodementJacquet.GLOneFormFromCharacter GeneralLinearForms.ComplexPlaces GeneralLinearForms.WeakTransferTowers GeneralLinearForms.Proofs₂.HeckeCharacterPowers

theorem gens (K : Type) [Field K] [NumberField K] : ∃ π : Pl K → 𝓞 K, ∀ v, v.asIdeal ^ classNumber K = Ideal.span {π v} := by
  have ex : ∀ v : Pl K, ∃ π : 𝓞 K, v.asIdeal ^ classNumber K = Ideal.span {π} := fun v => by
    have hv : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
    have : ClassGroup.mk0 ((⟨_, hv⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ classNumber K) = 1 := by
      rw [map_pow]; exact pow_card_eq_one
    exact ((ClassGroup.mk0_eq_one_iff (pow_mem hv _)).1 this).1
  choose π hπ using ex
  exact ⟨π, hπ⟩

theorem trivial_on_units_and_not_isOfFinOrder_div {K : Type} [Field K] [NumberField K] (hav : Hk.St_avoid) (hA : Hk.CharacterTrivialOnUnitsInfiniteOrder) (V : Finset (Pl K)) (fd : Pl K → ℕ)
    (hfd : ∀ u ∈ V, 0 < fd u) (π : Pl K → 𝓞 K) (hπ : ∀ v, v.asIdeal ^ classNumber K = Ideal.span {π v}) :
    ∃ m t, (∀ u : (𝓞 K)ˣ, ac m t ((u : 𝓞 K) : K) = 1) ∧
      ∀ u ∈ V, ∀ u' ∈ V, u ≠ u' → ¬ IsOfFinOrder (ac m t (π u : K) ^ fd u' / ac m t (π u' : K) ^ fd u) := by
  have h0 := classNumber_pos K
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
  refine ⟨m, t, hu, fun u hu1 u' hu2 h => ?_⟩
  have h1 := ac_mul m t (b0 u u') (pow_ne_zero (fd u) (c0 (π0 u')))
  rw [div_mul_cancel₀ _ (pow_ne_zero (fd u) (c0 (π0 u'))), ac_pow _ _ (c0 (π0 u)), ac_pow _ _ (c0 (π0 u'))] at h1
  have hn : ac m t (π u' : K) ^ fd u ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [ac_norm _ _ (c0 (π0 _))]; exact one_ne_zero))
  rw [h1, mul_div_cancel_right₀ _ hn]
  exact hg (u, u') (by simp [hu1, hu2, h])

theorem main : Hk.St_avoid → Hk.CharacterTrivialOnUnitsInfiniteOrder → Hk.ExistsFormOfUnramifiedCharacter → InfiniteTypeCharacterPullback → NormGeneratesPrimePower → UnramifiedCharacterLiftsExist := by
  intro hav hA hV hag hnr F E _ _ _ _ _ V fd hfd
  obtain ⟨π, hπ⟩ := gens F
  obtain ⟨ρ, hρ⟩ := gens E
  have π0 : ∀ v, π v ≠ 0 := fun v h => pow_ne_zero _ v.ne_bot ((hπ v).trans (by simp [h]))
  have ρ0 : ∀ v, ρ v ≠ 0 := fun v h => pow_ne_zero _ v.ne_bot ((hρ v).trans (by simp [h]))
  have c0 : ∀ {x : 𝓞 F}, x ≠ 0 → (x : F) ≠ 0 := fun h => RingOfIntegers.coe_ne_zero_iff.2 h
  have c0' : ∀ {x : 𝓞 E}, x ≠ 0 → (x : E) ≠ 0 := fun h => RingOfIntegers.coe_ne_zero_iff.2 h
  obtain ⟨m, t, hu, hfree⟩ := trivial_on_units_and_not_isOfFinOrder_div hav hA V fd hfd π hπ
  have hu' : ∀ u : (𝓞 E)ˣ, ac (fun σ : E →+* ℂ => m (σ.comp (algebraMap F E))) (fun σ : E →+* ℂ => t (σ.comp (algebraMap F E))) ((u : 𝓞 E) : E) = 1 := by
    intro u
    rw [hag F E m t _ (c0' u.ne_zero)]
    exact hu (Units.map (RingOfIntegers.norm F) u)
  have key : ∀ w : Pl E, ac (fun σ : E →+* ℂ => m (σ.comp (algebraMap F E))) (fun σ : E →+* ℂ => t (σ.comp (algebraMap F E))) (ρ w : E) ^ classNumber F
      = ac m t (π (w.under (𝓞 F)) : F) ^ (w.asIdeal.inertiaDeg (𝓞 F) * classNumber E) := by
    intro w
    obtain ⟨ν, hν, hs⟩ := hnr F E w (ρ w) _ (hρ w)
    have e1 : Ideal.span {ν ^ classNumber F} = Ideal.span {π (w.under (𝓞 F)) ^ (w.asIdeal.inertiaDeg (𝓞 F) * classNumber E)} := by
      rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, hs, ← hπ, ← pow_mul, ← pow_mul, mul_comm]
    obtain ⟨a, ha⟩ := Ideal.span_singleton_eq_span_singleton.1 e1
    have ν0 : ν ≠ 0 := by
      intro h
      rw [h, zero_pow (classNumber_pos F).ne', zero_mul] at ha
      exact pow_ne_zero _ (π0 _) ha.symm
    have ha' : (ν : F) ^ classNumber F * ((a : 𝓞 F) : F) = (π (w.under (𝓞 F)) : F) ^ (w.asIdeal.inertiaDeg (𝓞 F) * classNumber E) := by
      exact_mod_cast congrArg (fun x : 𝓞 F => (x : F)) ha
    rw [hag F E m t _ (c0' (ρ0 w)), ← hν, ← ac_pow _ _ (c0 ν0), ← ac_pow _ _ (c0 (π0 _)), ← ha',
      ac_mul _ _ (pow_ne_zero _ (c0 ν0)) (c0 a.ne_zero), hu a, mul_one]
  refine ⟨fun u => ac m t (π u : F) ^ classNumber E, ⟨fun u => ?_, fun u hu1 u' hu2 h hf => ?_⟩, fun N => ?_⟩
  · simp only [norm_pow, ac_norm _ _ (c0 (π0 u)), one_pow]
  · refine hfree u hu1 u' hu2 h (IsOfFinOrder.of_pow (n := classNumber E) ?_ (classNumber_pos E).ne')
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (fd u'), mul_comm (fd u), pow_mul, pow_mul]
    exact hf
  · obtain ⟨f, hf⟩ := form_char hV π π0 hπ ((N * classNumber E) • m) ((N * classNumber E) • t) fun u => by
      rw [ac_smul _ _ (c0 u.ne_zero), hu u, one_pow]
    obtain ⟨f', hf'⟩ := form_char hV ρ ρ0 hρ ((N * classNumber F) • fun σ : E →+* ℂ => m (σ.comp (algebraMap F E)))
      ((N * classNumber F) • fun σ : E →+* ℂ => t (σ.comp (algebraMap F E))) fun u => by
      rw [ac_smul _ _ (c0' u.ne_zero), hu' u, one_pow]
    refine ⟨f, f', fun v => ?_, fun w => ?_⟩
    · have := hf v
      rwa [ac_smul _ _ (c0 (π0 v)), mul_comm, pow_mul] at this
    · have := hf' w
      rw [ac_smul _ _ (c0' (ρ0 w)), mul_comm, pow_mul, key w, mul_comm, pow_mul] at this
      exact this

end GeneralLinearForms.Proofs₂.HeckeCharacterLifts
