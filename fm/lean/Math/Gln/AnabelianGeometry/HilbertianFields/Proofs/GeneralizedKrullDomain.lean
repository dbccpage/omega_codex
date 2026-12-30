import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.GeneralizedKrullDomain
open Filter

def valuationCenter {R : Type} [CommRing R] (w : Valuation R NNReal) (h : ∀ a, w a ≤ 1) : Ideal R where
  carrier := {a | w a < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (w.map_add a b) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c a ha => by
    show w (c * a) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (h c)) ha

theorem mem_valuationCenter {R : Type} [CommRing R] (w : Valuation R NNReal) (h : ∀ a, w a ≤ 1) (a : R) : a ∈ valuationCenter w h ↔ w a < 1 := Iff.rfl

theorem valuationCenter_isPrime₂ {R : Type} [CommRing R] (w : Valuation R NNReal) (h : ∀ a, w a ≤ 1) : (valuationCenter w h).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_valuationCenter]
    simp
  · intro a b hab
    rw [mem_valuationCenter, map_mul] at hab
    rw [mem_valuationCenter, mem_valuationCenter]
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    rw [le_antisymm (h a) hc.1, le_antisymm (h b) hc.2, mul_one] at hab
    exact lt_irrefl _ hab

theorem exists_not_mem_span_pow_pair {R V : Type} [CommRing R] [IsDomain R] (w : V → Valuation R NNReal) (h1 : ∀ p a, w p a ≤ 1)
    (h0 : ∀ p a, a ≠ 0 → w p a ≠ 0) (hf : ∀ a, a ≠ 0 → {p | w p a ≠ 1}.Finite)
    (hd : ∀ a b, a ≠ 0 → (∀ p, w p b ≤ w p a) → a ∣ b) (hs : ∀ p q, p ≠ q → ∃ a, w p a < 1 ∧ w q a = 1)
    (p₀ : V) (M : Ideal R) (hM : M ≠ ⊤) (hMp : ∀ p, ¬ M ≤ valuationCenter (w p) (h1 p)) (x : R) (hx0 : x ≠ 0) (hxM : x ∈ M)
    (c : R) (hc : c ≠ 0) : ∃ (e : ℕ) (y : R), (∀ p, w p x < 1 → w p y = 1) ∧ c ∉ Ideal.span {x ^ e, y} := by
  classical
  have avoid : ∀ I : Ideal R, (∀ p, w p x < 1 → ¬ I ≤ valuationCenter (w p) (h1 p)) → ∃ a ∈ I, ∀ p, w p x < 1 → w p a = 1 := by
    intro I hI
    by_contra hn
    have hsub : (I : Set R) ⊆ ⋃ p ∈ (((hf x hx0).toFinset : Finset V) : Set V), (valuationCenter (w p) (h1 p) : Set R) := by
      intro a ha
      by_contra hb
      refine hn ⟨a, ha, fun p hp => ?_⟩
      by_contra hpa
      refine hb (Set.mem_biUnion (x := p) ?_ ?_)
      · simpa using hp.ne
      · exact lt_of_le_of_ne (h1 p a) hpa
    obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime p₀ p₀ (fun p _ _ _ => valuationCenter_isPrime₂ (w p) (h1 p))).1 hsub
    exact hI p (lt_of_le_of_ne (h1 p x) (by simpa using hp)) hle
  have big : ∀ u : R, ∃ N : ℕ, ∀ p, w p u < 1 → w p u ^ N ≤ w p c := by
    intro u
    have h : ∀ᶠ N : ℕ in atTop, ∀ p ∈ {p | w p c ≠ 1}, w p u < 1 → w p u ^ N ≤ w p c := by
      rw [eventually_all_finite (hf c hc)]
      intro p _
      by_cases hu : w p u < 1
      · obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 (h0 p c hc)) hu
        filter_upwards [eventually_ge_atTop n] with N hN _
        exact (pow_le_pow_right_of_le_one' hu.le hN).trans hn.le
      · exact Eventually.of_forall fun _ h => absurd h hu
    obtain ⟨N, hN⟩ := h.exists
    refine ⟨N, fun p hp => ?_⟩
    by_cases hpc : w p c = 1
    · rw [hpc]
      exact pow_le_one' hp.le _
    · exact hN p hpc hp
  obtain ⟨y, hyM, hy⟩ := avoid M fun p _ => hMp p
  obtain ⟨u, huS, hu⟩ := avoid (((hf c hc).toFinset.filter fun q => w q x = 1).inf fun q => valuationCenter (w q) (h1 q)) (by
    intro p hp hle
    obtain ⟨q, hq, hqp⟩ := (valuationCenter_isPrime₂ (w p) (h1 p)).inf_le'.1 hle
    have hq1 : w q x = 1 := (Finset.mem_filter.1 hq).2
    obtain ⟨a, ha, ha'⟩ := hs q p (by
      rintro rfl
      exact hp.ne hq1)
    exact ((mem_valuationCenter _ _ _).1 (hqp ((mem_valuationCenter _ _ _).2 ha))).ne ha')
  obtain ⟨N, hN⟩ := big u
  obtain ⟨E, hE⟩ := big x
  have hu' : ∀ q, ¬ w q x < 1 → ∀ z, w q (z * u ^ N) ≤ w q c := by
    intro q hq z
    by_cases hqc : w q c = 1
    · rw [hqc]
      exact h1 _ _
    · have hm : q ∈ (hf c hc).toFinset.filter fun q => w q x = 1 :=
        Finset.mem_filter.2 ⟨by simpa using hqc, le_antisymm (h1 _ _) (not_lt.1 hq)⟩
      have hle := Finset.inf_le (f := fun q => valuationCenter (w q) (h1 q)) hm
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left' (h1 q z)).trans (hN q ((mem_valuationCenter _ _ _).1 (hle huS)))
  refine ⟨E + 1, y * u ^ N, fun p hp => by rw [map_mul, map_pow, hy p hp, hu p hp, one_pow, one_mul], fun hmem => ?_⟩
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hmem
  obtain ⟨s, hs1⟩ : c ∣ a * x ^ E := by
    refine hd _ _ hc fun p => ?_
    by_cases hp : w p x < 1
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left' (h1 p a)).trans (hE p hp)
    · have e1 : a * x ^ E * x = c - (b * y) * u ^ N := by linear_combination hab
      have e2 : w p (a * x ^ E) = w p (a * x ^ E * x) := by
        rw [map_mul (w p) _ x, le_antisymm (h1 p x) (not_lt.1 hp), mul_one]
      rw [e2, e1]
      exact ((w p).map_sub _ _).trans (max_le le_rfl (hu' p hp _))
  obtain ⟨t, ht1⟩ : c ∣ b * u ^ N := by
    refine hd _ _ hc fun p => ?_
    by_cases hp : w p x < 1
    · have e1 : b * u ^ N * y = (1 - s * x) * c := by linear_combination hab - x * hs1
      have e2 : w p (b * u ^ N) = w p (b * u ^ N * y) := by rw [map_mul (w p) _ y, hy p hp, mul_one]
      rw [e2, e1, map_mul]
      exact mul_le_of_le_one_left' (h1 p _)
    · exact hu' p hp b
  have e3 : s * x + t * y = 1 := mul_left_cancel₀ hc (by linear_combination hab - x * hs1 - y * ht1)
  exact hM ((Ideal.eq_top_iff_one _).2 (e3 ▸ M.add_mem (M.mul_mem_left _ hxM) (M.mul_mem_left _ hyM)))

noncomputable def valuationAbsoluteValue {R : Type} [CommRing R] (w : Valuation R NNReal) (h0 : ∀ a, a ≠ 0 → w a ≠ 0) : AbsoluteValue R ℝ where
  toFun a := (w a : ℝ)
  map_mul' a b := by rw [map_mul, NNReal.coe_mul]
  nonneg' a := (w a).2
  eq_zero' a := by
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    by_contra ha
    exact h0 a ha (NNReal.coe_eq_zero.1 h)
  add_le' a b := by
    have h : w (a + b) ≤ w a + w b := (w.map_add a b).trans (max_le le_self_add le_add_self)
    exact_mod_cast h

theorem valuationAbsoluteValue_apply {R : Type} [CommRing R] (w : Valuation R NNReal) (h0 : ∀ a, a ≠ 0 → w a ≠ 0) (a : R) : valuationAbsoluteValue w h0 a = (w a : ℝ) := rfl

end HilbertianFields.HilbertianProofs.GeneralizedKrullDomain

open HilbertianFields.HilbertianProofs.GeneralizedKrullDomain in
theorem HilbertianFields.HilbertianProofs.hilbertianGeneralizedKrullDomain_of_twoGeneratedIdeals (nhi : HilbertianFields.HilbertianOfRootlessHilbertian) (kl : HilbertianFields.RootlessHilbertianOfTwoGeneratedIdeals) : HilbertianFields.HilbertianGeneralizedKrullDomain := by
  intro R K V _ _ _ _ v hf hR hs hP
  obtain ⟨p₀, P, hP0, hPm, hP⟩ := hP
  have inj := IsFractionRing.injective R K
  haveI : IsDomain R := inj.isDomain _
  have hne : ∀ a : R, a ≠ 0 → algebraMap R K a ≠ 0 := fun a ha h => ha (inj (by rw [h, map_zero]))
  let w : V → Valuation R NNReal := fun p => (v p).comap (algebraMap R K)
  have hw : ∀ p a, w p a = v p (algebraMap R K a) := fun _ _ => rfl
  have h1 : ∀ p a, w p a ≤ 1 := fun p a => (hR _).1 ⟨a, rfl⟩ p
  have h0 : ∀ p a, a ≠ 0 → w p a ≠ 0 := fun p a ha => (v p).ne_zero_iff.2 (hne a ha)
  have hf' : ∀ a, a ≠ 0 → {p | w p a ≠ 1}.Finite := fun a ha => hf _ (hne a ha)
  have hd : ∀ a b, a ≠ 0 → (∀ p, w p b ≤ w p a) → a ∣ b := by
    intro a b ha h
    obtain ⟨z, hz⟩ := (hR (algebraMap R K b / algebraMap R K a)).2 fun p => by
      rw [map_div₀]
      exact (div_le_one (pos_iff_ne_zero.2 (h0 p a ha))).2 (h p)
    refine ⟨z, inj ?_⟩
    rw [map_mul, hz, mul_div_cancel₀ _ (hne a ha)]
  haveI : IsIntegrallyClosed R := by
    refine (isIntegrallyClosed_iff K).2 fun {z} hz => (hR z).2 fun p => ?_
    have hz' : IsIntegral (v p).integer (RingHom.id K z) :=
      hz.map_of_comp_eq ((algebraMap R K).codRestrict (v p).integer (h1 p)) (RingHom.id K) (by ext a; rfl)
    exact (Valuation.integer.integers (v p)).mem_of_integral hz'
  have hPt : P ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, hP]
    simp
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hPt
  have hMp : ∀ p, ¬ M ≤ valuationCenter (w p) (h1 p) := by
    intro p hle
    by_cases hp : p₀ = p
    · subst hp
      have : P = M := le_antisymm hPM fun a ha => (hP a).2 (hle ha)
      exact hPm (this ▸ hM)
    · obtain ⟨a, ha, ha'⟩ := hs p₀ p hp
      exact ((mem_valuationCenter _ _ _).1 (hle (hPM ((hP a).2 ha)))).ne ha'
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  haveI : Finite {p // w p x < 1} := ((hf' x hx0).subset fun p (hp : w p x < 1) => hp.ne).to_subtype
  haveI : Nonempty {p // w p x < 1} := ⟨⟨p₀, (hP x).1 hxP⟩⟩
  refine nhi K (kl R R K {p // w p x < 1} (RingHom.id R) (fun i => valuationAbsoluteValue (w i.1) (h0 i.1)) x Function.injective_id hx0 ?_ ?_ ?_)
  · intro i
    rw [valuationAbsoluteValue_apply]
    exact_mod_cast i.2
  · intro z n
    simp only [valuationAbsoluteValue_apply, RingHom.id_apply]
    constructor
    · rintro ⟨s, rfl⟩ i
      have h : w i.1 (x ^ n * s) ≤ w i.1 x ^ n := by
        rw [map_mul, map_pow]
        exact mul_le_of_le_one_right' (h1 _ _)
      exact_mod_cast h
    · intro h
      refine hd _ _ (pow_ne_zero _ hx0) fun p => ?_
      rw [map_pow]
      by_cases hp : w p x < 1
      · exact_mod_cast h ⟨p, hp⟩
      · rw [le_antisymm (h1 p x) (not_lt.1 hp), one_pow]
        exact h1 _ _
  · intro c hc
    obtain ⟨e, y, hy, hm⟩ := exists_not_mem_span_pow_pair w h1 h0 hf' hd hs p₀ M hM.ne_top hMp x hx0 (hPM hxP) c hc
    refine ⟨e, y, fun i => ?_, hm⟩
    rw [valuationAbsoluteValue_apply, RingHom.id_apply, hy i.1 i.2, NNReal.coe_one]
