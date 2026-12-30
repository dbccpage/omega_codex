import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.Statement
section

open scoped NumberField Pointwise nonZeroDivisors
open IsDedekindDomain

namespace CharactersWithLocalConditions

def FinitelyCoveredModPowers {M : Type} [CommGroup M] (r : ℕ) (A : Set M) : Prop :=
  ∃ U : Finset M, ∀ u ∈ A, ∃ u₀ ∈ U, ∃ b : M, u = u₀ * b ^ r

lemma finitelyCoveredModPowers_of_finite_cover {M ι : Type} [CommGroup M] [Finite ι] {r : ℕ} {A A' : Set M} (R : M → ι → Prop)
    (h1 : ∀ u ∈ A, ∃ i, R u i)
    (h2 : ∀ i u u', u ∈ A → u' ∈ A → R u i → R u' i → ∃ w ∈ A', ∃ b, u = u' * w * b ^ r)
    (h : FinitelyCoveredModPowers r A') : FinitelyCoveredModPowers r A := by
  classical
  obtain ⟨U, hU⟩ := h
  have := Fintype.ofFinite ι
  have : ∀ i, ∃ x : M, (∃ u ∈ A, R u i) → x ∈ A ∧ R x i := fun i => by
    by_cases h : ∃ u ∈ A, R u i
    · obtain ⟨u, hu⟩ := h; exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose f hf using this
  refine ⟨(Finset.univ ×ˢ U).image fun p => f p.1 * p.2, fun u hu => ?_⟩
  obtain ⟨i, hi⟩ := h1 u hu
  obtain ⟨w, hw, b, e⟩ := h2 i u (f i) hu (hf i ⟨u, hu, hi⟩).1 hi (hf i ⟨u, hu, hi⟩).2
  obtain ⟨u₀, hu₀, c, e'⟩ := hU w hw
  refine ⟨f i * u₀, Finset.mem_image.2 ⟨(i, u₀), by simp [hu₀], rfl⟩, c * b, ?_⟩
  rw [e, e', mul_pow]; simp only [mul_assoc]

variable {k : Fld} [NumberField k]

lemma ord_mul (v : HeightOneSpectrum (𝓞 k)) (a b : kˣ) : ord v (a * b) = ord v a + ord v b := by
  simp only [ord, Units.val_mul, map_mul]
  rw [WithZero.log_mul (by simp) (by simp)]; ring

lemma ord_pow (v : HeightOneSpectrum (𝓞 k)) (a : kˣ) (n : ℕ) : ord v (a ^ n) = n * ord v a := by
  simp [ord, WithZero.log_pow]

lemma ord_inv (v : HeightOneSpectrum (𝓞 k)) (a : kˣ) : ord v a⁻¹ = - ord v a := by
  simp [ord, WithZero.log_inv]

lemma finitelyCoveredModPowers_units {r : ℕ} (hr : 0 < r) :
    FinitelyCoveredModPowers r (Set.range (Units.map (algebraMap (𝓞 k) k).toMonoidHom)) := by
  have : Group.FG (𝓞 k)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (𝓞 k)ˣ hr.ne'
  refine finitelyCoveredModPowers_of_finite_cover (ι := (𝓞 k)ˣ ⧸ (powMonoidHom r : (𝓞 k)ˣ →* _).range) (A' := {1})
    (fun u i => ∃ e : (𝓞 k)ˣ, Units.map (algebraMap (𝓞 k) k).toMonoidHom e = u ∧ (e : _ ⧸ _) = i)
    ?_ ?_ ⟨{1}, fun u hu => ⟨1, by simp, 1, by simpa using hu⟩⟩
  · rintro _ ⟨e, rfl⟩; exact ⟨_, e, rfl, rfl⟩
  · rintro i _ _ - - ⟨e, rfl, h⟩ ⟨e', rfl, rfl⟩
    obtain ⟨b, hb⟩ := QuotientGroup.eq.1 h.symm
    refine ⟨1, rfl, Units.map (algebraMap (𝓞 k) k).toMonoidHom b, ?_⟩
    rw [← map_pow, mul_one, ← map_mul, show b ^ r = _ from hb]; simp

lemma root_ideal {r : ℕ} (hr : 0 < r) (u : kˣ) (hu : ∀ v, (r : ℤ) ∣ ord v u) :
    ∃ (a : 𝓞 k) (b : kˣ) (I : (Ideal (𝓞 k))⁰), (u : k) * b ^ r = a ∧
      Ideal.span {a} = (I : Ideal (𝓞 k)) ^ r := by
  classical
  obtain ⟨x, y, hy, e⟩ := IsFractionRing.div_surjective (A := 𝓞 k) (u : k)
  have hy0 : (algebraMap (𝓞 k) k y) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hy
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have e2 : (u : k) * (Units.mk0 _ hy0 : kˣ) ^ s.succ = ((x * y ^ s : 𝓞 k) : k) := by
    rw [← e, Units.val_mk0, pow_succ]
    change _ = algebraMap (𝓞 k) k _
    rw [map_mul, map_pow]; field_simp
  have ha : x * y ^ s ≠ 0 := by
    intro h; rw [h] at e2; simp [hy0] at e2
  have hs : (Ideal.span {x * y ^ s} : Ideal (𝓞 k)) ≠ 0 := by simpa using ha
  obtain ⟨J, hJ⟩ := Associates.is_pow_of_dvd_count (k := s.succ) (Associates.mk_ne_zero.2 hs)
    (fun p hp => by
      obtain ⟨p, rfl⟩ := Associates.mk_surjective p
      have hp' := (Associates.irreducible_mk.1 hp).prime
      let v : HeightOneSpectrum (𝓞 k) := ⟨p, Ideal.isPrime_of_prime hp', hp'.ne_zero⟩
      have h1 := (hu v).add (dvd_mul_right _ (ord v (Units.mk0 _ hy0)))
      rw [← ord_pow, ← ord_mul, ord, Units.val_mul, Units.val_pow_eq_pow_val, e2] at h1
      have h2 := v.valuation_of_algebraMap (K := k) (x * y ^ s)
      change _ ∣ - WithZero.log (v.valuation k (algebraMap _ k (x * y ^ s))) at h1
      erw [h2] at h1
      rw [v.intValuation_if_neg ha, WithZero.log_exp, neg_neg] at h1
      exact_mod_cast h1)
  obtain ⟨J, rfl⟩ := Associates.mk_surjective J
  rw [← Associates.mk_pow, Associates.mk_eq_mk_iff_associated, associated_iff_eq] at hJ
  refine ⟨_, _, ⟨J, mem_nonZeroDivisors_of_ne_zero ?_⟩, e2, hJ⟩
  rintro rfl; simp [hJ] at hs

lemma finitelyCoveredModPowers_dvd_normalisedAddVal {r : ℕ} (hr : 0 < r) : FinitelyCoveredModPowers r {u : kˣ | ∀ v, (r : ℤ) ∣ ord v u} := by
  refine finitelyCoveredModPowers_of_finite_cover (ι := ClassGroup (𝓞 k))
    (fun u i => ∃ (a : 𝓞 k) (b : kˣ) (I : (Ideal (𝓞 k))⁰), (u : k) * b ^ r = a ∧
      Ideal.span {a} = (I : Ideal (𝓞 k)) ^ r ∧ ClassGroup.mk0 I = i) ?_ ?_ (finitelyCoveredModPowers_units hr)
  · intro u hu
    obtain ⟨a, b, I, h1, h2⟩ := root_ideal hr u hu
    exact ⟨_, a, b, I, h1, h2, rfl⟩
  · rintro i u u' - - ⟨a, b, I, h1, h2, h3⟩ ⟨a', b', I', h1', h2', rfl⟩
    obtain ⟨x, y, hx, hy, h⟩ := ClassGroup.mk0_eq_mk0_iff.1 h3
    have h4 := congrArg (· ^ r) h
    simp only [mul_pow, ← h2, ← h2', Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_span_singleton] at h4
    obtain ⟨e, he⟩ := h4.symm
    have hx0 : (algebraMap (𝓞 k) k x) ≠ 0 := by simpa using hx
    have hy0 : (algebraMap (𝓞 k) k y) ≠ 0 := by simpa using hy
    refine ⟨_, ⟨e, rfl⟩, Units.mk0 _ hy0 * b' / (Units.mk0 _ hx0 * b), Units.ext ?_⟩
    have he' := congrArg (algebraMap (𝓞 k) k) he
    simp only [map_mul, map_pow] at he'
    change _ = algebraMap (𝓞 k) k a at h1
    change _ = algebraMap (𝓞 k) k a' at h1'
    rw [← h1, ← h1'] at he'
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_mk0,
      Units.coe_map, div_pow, mul_pow]
    have := b.ne_zero
    field_simp
    change _ = _ * algebraMap (𝓞 k) k e * _ * _
    linear_combination -he'

theorem vFinite : SelmerGroupModPowersFinite := by
  intro k _ r hr P
  have : NeZero r := ⟨hr.ne'⟩
  refine finitelyCoveredModPowers_of_finite_cover (A := {u : kˣ | ∀ v ∉ P, (r : ℤ) ∣ ord v u}) (ι := P → ZMod r)
    (fun u i => (fun v : P => (ord v.1 u : ZMod r)) = i) (fun u _ => ⟨_, rfl⟩) ?_ (finitelyCoveredModPowers_dvd_normalisedAddVal hr)
  rintro i u u' hu hu' h rfl
  refine ⟨u'⁻¹ * u, fun v => ?_, 1, by simp⟩
  rw [ord_mul, ord_inv]
  by_cases hv : v ∈ P
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrFun h ⟨v, hv⟩
    simp only at this
    push_cast; rw [this]; ring
  · exact (hu' v hv).neg_right.add (hu v hv)

end CharactersWithLocalConditions
end
section

open scoped NumberField Pointwise
open IsDedekindDomain

namespace CharactersWithLocalConditions

lemma extend_add {A M : Type} [AddCommGroup A] [AddCommGroup M] {r : ℕ} (hr : r.Prime)
    (f : A →+ M) (l : A →+ ZMod r) (h : ∀ u, (∃ z, f u = r • z) → l u = 0) :
    ∃ m : M →+ ZMod r, ∀ u, m (f u) = l u := by
  have := Fact.mk hr
  let H := (nsmulAddMonoidHom r : M →+ M).range
  let _ : Module (ZMod r) (M ⧸ H) := QuotientAddGroup.zmodModule (fun x => ⟨x, rfl⟩)
  let g : A →+ M ⧸ H := (QuotientAddGroup.mk' H).comp f
  let l' : g.range →+ ZMod r := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective
    ⟨l, fun u hu => h u (by
      rw [AddMonoidHom.ker_rangeRestrict, AddMonoidHom.mem_ker] at hu
      obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff _).1 hu
      exact ⟨z, hz.symm⟩)⟩
  obtain ⟨m, hm⟩ := LinearMap.exists_extend (p := AddSubgroup.toZModSubmodule r g.range)
    (AddMonoidHom.toZModLinearMap r l')
  refine ⟨m.toAddMonoidHom.comp (QuotientAddGroup.mk' H), fun u => ?_⟩
  have h1 := congrArg (fun F => F ⟨g u, u, rfl⟩) hm
  have h2 : l' (g.rangeRestrict u) = l u := AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u
  exact h1.trans h2

lemma extend_mul {A M : Type} [CommGroup A] [CommGroup M] {r : ℕ} (hr : r.Prime)
    (f : A →* M) (l : A →* Multiplicative (ZMod r)) (h : ∀ u, (∃ z, f u = z ^ r) → l u = 1) :
    ∃ m : M →* Multiplicative (ZMod r), ∀ u, m (f u) = l u := by
  obtain ⟨m, hm⟩ := extend_add hr (MonoidHom.toAdditive f) (MonoidHom.toAdditiveLeft l)
    (fun u hu => h u hu)
  exact ⟨AddMonoidHom.toMultiplicativeRight m, hm⟩

variable {k : Fld} [NumberField k]

noncomputable def unr (v : HeightOneSpectrum (𝓞 k)) {r : ℕ} (a : ZMod r) :
    (v.adicCompletion k)ˣ →* Multiplicative (ZMod r) where
  toFun x := Multiplicative.ofAdd
    (a * ((- WithZero.log (Valued.v (x : v.adicCompletion k)) : ℤ) : ZMod r))
  map_one' := by simp
  map_mul' x y := by
    rw [← ofAdd_add, Units.val_mul, Valuation.map_mul, WithZero.log_mul (by simp) (by simp)]
    congr 1; push_cast; ring

lemma ord_eq (v : HeightOneSpectrum (𝓞 k)) (u : kˣ) :
    ord v u = - WithZero.log (Valued.v ((loc v u : (v.adicCompletion k)ˣ) : v.adicCompletion k)) := by
  rw [ord, ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (u : k)]; rfl

lemma unr_loc (v : HeightOneSpectrum (𝓞 k)) {r : ℕ} (a : ZMod r) (u : kˣ) :
    unr v a (loc v u) = Multiplicative.ofAdd (a * (ord v u : ZMod r)) := by
  rw [ord_eq]; rfl

theorem criterion_of_PT (hPT : PoitouTate) : Criterion := by
  classical
  intro k _ r hr P T hd hP a ha
  let A : Subgroup kˣ :=
    { carrier := {u | ∀ v ∉ P ∪ T, (r : ℤ) ∣ ord v u}
      mul_mem' := fun {x y} hx hy v hv => by rw [ord_mul]; exact (hx v hv).add (hy v hv)
      one_mem' := fun v _ => by simp [ord]
      inv_mem' := fun {x} hx v hv => by rw [ord_inv]; exact (hx v hv).neg_right }
  let f : A →* (∀ t : T, (t.1.adicCompletion k)ˣ) := Pi.monoidHom fun t => (loc t.1).comp A.subtype
  let l : A →* Multiplicative (ZMod r) := ∏ v ∈ P, ((unr v (a v)).comp (loc v)).comp A.subtype
  have hl : ∀ u : A, l u = ∏ v ∈ P, unr v (a v) (loc v u) := fun u => by
    simp [l, MonoidHom.finset_prod_apply]
  obtain ⟨m, hm⟩ := extend_mul hr f l (by
    rintro u ⟨z, hz⟩
    have hz' : ∀ t ∈ T, ∃ z, loc t u = z ^ r := fun t ht => ⟨z ⟨t, ht⟩, congrFun hz ⟨t, ht⟩⟩
    have := ha u (fun v hv => by
      by_cases hT : v ∈ T
      · obtain ⟨w, hw⟩ := hz' v hT
        rw [ord_eq, hw, Units.val_pow_eq_pow_val, map_pow, WithZero.log_pow, dvd_neg, nsmul_eq_mul]
        exact dvd_mul_right _ _
      · exact u.2 v (by simp [hv, hT])) hz'
    rw [hl]; simp_rw [unr_loc]
    rw [← ofAdd_sum, this, ofAdd_zero])
  let χ : (v : HeightOneSpectrum (𝓞 k)) → ((v.adicCompletion k)ˣ →* Multiplicative (ZMod r)) :=
    fun v => if h : v ∈ T then
      (m.comp (MonoidHom.mulSingle (fun t : T => (t.1.adicCompletion k)ˣ) ⟨v, h⟩))⁻¹
      else unr v (a v)
  have hχ : ∀ v ∈ P, χ v = unr v (a v) := fun v hv => dif_neg (Finset.disjoint_left.1 hd hv)
  obtain ⟨ξ, h1, h2, h3, h4⟩ := hPT k r hr (P ∪ T) (fun v hv => Finset.mem_union_left _ (hP v hv)) χ
    (fun u hu => by
      rw [Finset.prod_union hd, Finset.prod_congr rfl (fun v hv => by rw [hχ v hv]),
        ← hl ⟨u, hu⟩, ← hm, ← Finset.prod_coe_sort T]
      have : ∀ t : T, χ t (loc t u) = (m (Pi.mulSingle t (f ⟨u, hu⟩ t)))⁻¹ := fun t => by
        simp only [χ, dif_pos t.2]; rfl
      simp_rw [this]
      rw [Finset.prod_inv_distrib, ← map_prod, Finset.univ_prod_mulSingle, mul_inv_cancel])
  have h5 := fun v (hv : v ∈ P) => h4 v (Finset.mem_union_left _ hv) (fun x hx => by
    rw [hχ v hv]; change Multiplicative.ofAdd _ = 1; rw [hx]; simp)
  refine ⟨ξ, h1, h2, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases h : v ∈ P
    · exact (h5 v h).1
    · exact h3 v (by simp [h, hv])
  · obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer k
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp; exact WithZero.exp_ne_zero hp.symm
    have e : Valued.v ((loc v (Units.mk0 p hp0) : (v.adicCompletion k)ˣ) : v.adicCompletion k) =
        WithZero.exp (-1 : ℤ) := by
      rw [← hp, ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v p]; rfl
    have := (h5 v hv).2 _ e
    rw [hχ v hv, unr_loc, ord_eq, e] at this
    simpa using this

end CharactersWithLocalConditions
end
