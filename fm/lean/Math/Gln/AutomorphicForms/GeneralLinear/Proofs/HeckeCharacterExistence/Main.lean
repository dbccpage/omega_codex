import Gln.AutomorphicForms.GeneralLinear.SeparatingHeckeCharacters.ConjugatePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.Hk

variable {K : Type} [Field K] [NumberField K]

theorem ac_mul (m t) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ac m t (x * y) = ac m t x * ac m t y := by
  rw [ac, ac, ac, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ι _ => ?_
  rw [map_mul, map_mul, norm_mul, Real.log_mul (by simpa using hx) (by simpa using hy), mul_add, Complex.ofReal_add,
    add_mul, Complex.exp_add, mul_div_mul_comm, mul_zpow]
  ring
theorem ac_add (m m' t t') {x : K} (hx : x ≠ 0) : ac (m + m') (t + t') x = ac m t x * ac m' t' x := by
  rw [ac, ac, ac, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ι _ => ?_
  rw [Pi.add_apply, Pi.add_apply, zpow_add₀ (by simpa using hx), add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring
theorem ac_zero (x : K) : ac 0 0 x = 1 := by simp [ac]
theorem ac_norm (m t) {x : K} (hx : x ≠ 0) : ‖ac m t x‖ = 1 := by
  rw [ac, norm_prod]
  refine Finset.prod_eq_one fun ι _ => ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_zpow, norm_div, Complex.norm_conj, div_self (by simpa using hx),
    one_zpow, one_mul]
theorem ac_smul (m t) {x : K} (hx : x ≠ 0) (n : ℕ) : ac (n • m) (n • t) x = ac m t x ^ n := by
  induction n with
  | zero => rw [zero_smul, zero_smul, ac_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, ac_add _ _ _ _ hx, ih, pow_succ]
theorem ac_comp (m t) (σ : K ≃+* K) (x : K) :
    ac (fun ι => m (ι.comp σ.symm)) (fun ι => t (ι.comp σ.symm)) x = ac m t (σ x) :=
  Fintype.prod_equiv ⟨fun ι => ι.comp σ.symm, fun ι => ι.comp σ, fun ι => by ext; simp, fun ι => by ext; simp⟩ _ _
    fun ι => by simp

theorem pf (ψ : 𝓞 K → ℂ) (hm : ∀ x y, x ≠ 0 → y ≠ 0 → ψ (x * y) = ψ x * ψ y) (hu : ∀ u : (𝓞 K)ˣ, ψ u = 1) (π : Pl K → 𝓞 K)
    (π0 : ∀ v, π v ≠ 0) (h : ℕ) (hπ : ∀ v, v.asIdeal ^ h = Ideal.span {π v}) (γ : 𝓞 K) (hγ : γ ≠ 0) :
    ∏ᶠ v : Pl K, ψ (π v) ^ multiplicity v.asIdeal (Ideal.span {γ}) = ψ γ ^ h := by
  let ψ' : 𝓞 K →* ℂ := ⟨⟨fun x => if x = 0 then 0 else ψ x, by simpa using hu 1⟩, fun x y => by
    by_cases a : x = 0 <;> by_cases b : y = 0 <;> simp [a, b, hm]⟩
  have e : ∀ x, x ≠ 0 → ψ' x = ψ x := fun x hx => if_neg hx
  set I := Ideal.span {γ} with hI'
  have hI : I ≠ ⊥ := by rwa [hI', Ne, Ideal.span_singleton_eq_bot]
  have hfin := Ideal.hasFiniteMulSupport (R := 𝓞 K) hI
  have hIT : I = ∏ v ∈ hfin.toFinset, v.asIdeal ^ multiplicity v.asIdeal I := by
    conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_factorization hI]
    rw [finprod_eq_prod_of_mulSupport_subset _ fun x hx => (Set.Finite.mem_toFinset hfin).mpr hx]
    exact Finset.prod_congr rfl fun v _ => HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity hI v
  obtain ⟨u, h1⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (show Ideal.span {γ ^ h} = Ideal.span {∏ v ∈ hfin.toFinset, π v ^ multiplicity v.asIdeal I} by
      rw [← Ideal.span_singleton_pow, ← hI', ← Ideal.prod_span_singleton]
      conv_lhs => rw [hIT]
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, mul_comm, pow_mul, hπ v, Ideal.span_singleton_pow])
  have h2 := congrArg ψ' h1
  simp only [map_mul, map_prod, map_pow, e _ hγ, e _ u.ne_zero, e _ (π0 _), hu, mul_one] at h2
  rw [h2]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => (Set.Finite.mem_toFinset hfin).mpr fun h0 => hv ?_
  simp only [HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity hI] at h0
  have : multiplicity v.asIdeal I = 0 := by
    by_contra hm
    exact v.isPrime.ne_top (top_unique ((h0.trans Ideal.one_eq_top).ge.trans (Ideal.pow_le_self hm)))
  simp only [this, pow_zero]

theorem conj_char (hV : ExistsFormOfUnramifiedCharacter) (π : Pl K → 𝓞 K) (π0 : ∀ v, π v ≠ 0)
    (hπ : ∀ v, v.asIdeal ^ classNumber K = Ideal.span {π v}) (m : (K →+* ℂ) → ℤ) (t : (K →+* ℂ) → ℝ)
    (hu : ∀ u : (𝓞 K)ˣ, ac m t ((u : 𝓞 K) : K) = 1) :
    satakeSystemTheory.Cusp ∅ (ch fun v => ac m t ((π v : 𝓞 K) : K)) := by
  have c0 : ∀ {x : 𝓞 K}, x ≠ 0 → (x : K) ≠ 0 := fun h => RingOfIntegers.coe_ne_zero_iff.2 h
  have hm : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → ac m t ((x * y : 𝓞 K) : K) = ac m t (x : K) * ac m t (y : K) :=
    fun x y a b => by
      rw [show ((x * y : 𝓞 K) : K) = (x : K) * y from map_mul (algebraMap (𝓞 K) K) x y]
      exact ac_mul _ _ (c0 a) (c0 b)
  have hp : ∀ γ : 𝓞 K, γ ≠ 0 → ∏ᶠ v : Pl K, ac m t ((π v : 𝓞 K) : K) ^ multiplicity v.asIdeal (Ideal.span {γ}) =
      ac (classNumber K • m) (classNumber K • t) ((γ : 𝓞 K) : K) := fun γ hγ =>
    (pf (fun x : 𝓞 K => ac m t (x : K)) hm hu π π0 _ hπ γ hγ).trans (ac_smul _ _ (c0 hγ) _).symm
  obtain ⟨f, hf⟩ := hV K (fun v => ac m t ((π v : 𝓞 K) : K)) (classNumber K • m) (classNumber K • t)
    (fun v => ac_norm _ _ (c0 (π0 v))) hp
  exact ⟨f, fun v _ => hf v⟩

theorem main : St_avoid → CharacterTrivialOnUnitsInfiniteOrder → ExistsFormOfUnramifiedCharacter → St_hecke := by
  intro hav hA hV k K _ _ _ _ _ _ w
  have h0 := classNumber_pos K
  have ex : ∀ v : Pl K, ∃ π : 𝓞 K, v.asIdeal ^ classNumber K = Ideal.span {π} := fun v => by
    have hv : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
    have : ClassGroup.mk0 ((⟨_, hv⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ classNumber K) = 1 := by
      rw [map_pow]; exact pow_card_eq_one
    exact ((ClassGroup.mk0_eq_one_iff (pow_mem hv _)).1 this).1
  choose π hπ using ex
  have π0 : ∀ v, π v ≠ 0 := fun v h => pow_ne_zero _ v.ne_bot ((hπ v).trans (by simp [h]))
  have c0 : ∀ {x : 𝓞 K}, x ≠ 0 → (x : K) ≠ 0 := fun h => RingOfIntegers.coe_ne_zero_iff.2 h
  have cm : ∀ x y : 𝓞 K, ((x * y : 𝓞 K) : K) = x * y := fun x y => map_mul (algebraMap (𝓞 K) K) x y
  let Γ : AddSubgroup (((K →+* ℂ) → ℤ) × ((K →+* ℂ) → ℝ)) :=
    { carrier := {g | ∀ u : (𝓞 K)ˣ, ac g.1 g.2 ((u : 𝓞 K) : K) = 1}
      add_mem' := fun a b u => (ac_add _ _ _ _ (c0 u.ne_zero)).trans (by rw [a u, b u, mul_one])
      zero_mem' := fun u => ac_zero _
      neg_mem' := fun {g} a u => by
        have := ac_add g.1 (-g.1) g.2 (-g.2) (c0 u.ne_zero)
        rwa [add_neg_cancel, add_neg_cancel, ac_zero, a u, one_mul, eq_comm] at this }
  have b0 : ∀ v v', (π v : K) / π v' ≠ 0 := fun v v' => div_ne_zero (c0 (π0 v)) (c0 (π0 v'))
  obtain ⟨g, hg⟩ := hav (Multiplicative Γ) (Gal(K/k) × Gal(K/k)) (Finset.univ.filter fun p => gal p.1 w ≠ gal p.2 w)
    (fun p => ⟨⟨fun g => ac g.toAdd.1.1 g.toAdd.1.2 (π (gal p.1 w) / π (gal p.2 w)), ac_zero _⟩,
      fun a b => ac_add _ _ _ _ (b0 _ _)⟩) fun p hp => by
    obtain ⟨m, t, a, b⟩ := hA K _ (b0 (gal p.1 w) (gal p.2 w)) fun n hn u e => (Finset.mem_filter.1 hp).2 (by
      rw [div_pow, div_eq_iff (pow_ne_zero _ (c0 (π0 _)))] at e
      have e1 : π (gal p.1 w) ^ n = u * π (gal p.2 w) ^ n := by exact_mod_cast e
      have i2 : π (gal p.2 w) ∈ (gal p.2 w).asIdeal :=
        Ideal.pow_le_self h0.ne' (hπ _ ▸ Ideal.mem_span_singleton_self _)
      have i1 := (gal p.2 w).isPrime.mem_of_pow_mem n (e1 ▸ Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ i2 n hn))
      rw [← Ideal.span_singleton_le_iff_mem, ← hπ] at i1
      have := (gal p.2 w).isPrime
      exact HeightOneSpectrum.ext ((gal p.1 w).isMaximal.eq_of_le this.ne_top (Ideal.IsPrime.le_of_pow_le i1)))
    exact ⟨.ofAdd ⟨(m, t), a⟩, b⟩
  obtain ⟨⟨m, t⟩, hu⟩ := g
  refine ⟨fun v => ac m t (π v), fun σ => ?_, fun σ τ h => ?_⟩
  · have cs : ∀ x : 𝓞 K, (σ : K ≃+* K) x = (σ • x : 𝓞 K) := fun _ => rfl
    have hu' : ∀ u : (𝓞 K)ˣ, ac m t ((σ : K ≃+* K) (u : 𝓞 K)) = 1 := fun u =>
      hu (Units.map (MulSemiringAction.toRingHom _ (𝓞 K) σ).toMonoidHom u)
    have e : ∀ v, ac m t (π (gal σ v)) = ac m t ((σ : K ≃+* K) (π v)) := fun v => by
      obtain ⟨u, h⟩ := Ideal.span_singleton_eq_span_singleton.mp (show Ideal.span {π (gal σ v)} = Ideal.span {σ • π v} by
        rw [← hπ, ← Set.smul_set_singleton, ← Ideal.smul_closure, ← hπ, smul_pow']; rfl)
      rw [cs, ← h, cm, ac_mul _ _ (c0 (π0 _)) (c0 u.ne_zero), show ac m t ((u : 𝓞 K) : K) = 1 from hu u, mul_one]
    have key : (fun x => ac m t ((π (gal σ x) : 𝓞 K) : K)) = fun v =>
        ac (fun ι => m (ι.comp (σ : K ≃+* K).symm)) (fun ι => t (ι.comp (σ : K ≃+* K).symm)) ((π v : 𝓞 K) : K) :=
      funext fun v => by rw [e, ac_comp]
    show satakeSystemTheory.Cusp ∅ (ch fun x => ac m t ((π (gal σ x) : 𝓞 K) : K))
    rw [key]
    exact conj_char hV π π0 hπ _ _ fun u => by rw [ac_comp]; exact hu' u
  · have := ac_mul m t (b0 (gal σ w) (gal τ w)) (c0 (π0 (gal τ w)))
    rw [div_mul_cancel₀ _ (c0 (π0 _))] at this
    simp only
    rw [this, mul_div_cancel_right₀ _ (norm_ne_zero_iff.1 (by rw [ac_norm _ _ (c0 (π0 _))]; exact one_ne_zero))]
    exact hg (σ, τ) (by simpa using h)

end GeneralLinearForms.Proofs₂.HeckeCharacterExistence
