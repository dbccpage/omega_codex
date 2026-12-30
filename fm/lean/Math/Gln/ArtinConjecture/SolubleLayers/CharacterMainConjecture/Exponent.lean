import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DistinctLeadingPrimes

noncomputable section
namespace ArtinSoluble.C
open Iwasawa Expansion System Finset PowerSeries

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K L : LimitField p} {S T : Set (Place p)} {w : Place p} {W κ ι : Type}
  [CommRing W] [Field κ] [Algebra W κ] [Algebra ℤ_[p] W] {χ χ' ψ : K.toSubgroup →* κˣ}
  {Θ : ∀ (K : LimitField p) T, Iwasawa W (Cl K.toSubgroup T)} {a b : ℕ}

def Pole (E : ImagQuad p) (θ : Iwasawa W (Cl K.toSubgroup T)) : Prop :=
  ∃ u : Wˣ, ∀ l : Dir p (Cl K.toSubgroup T), ∃ c, Lead (nPrimes K.toSubgroup (T \ E.P) - 1) (ser (aug W _) l (xi W E K T)) c ∧
    Lead (nPrimes K.toSubgroup (T \ E.P) - 1) (ser (aug W _) l θ) (u * c)

variable (κ E Θ K) in
structure Zeta : Prop where
  odd : p ≠ 2
  le : K ≤ E.E
  sys : ∀ L ≤ K, IsSys (Θ L)
  artin : ∀ L ≤ K, Artin κ Θ L
  pole : ∀ L ≤ K, ∀ T, IsLevel L.toSubgroup T → Pole E (Θ L T)

theorem Zeta.mono (H : Zeta E K κ Θ) (h : L ≤ K) : Zeta E L κ Θ :=
  ⟨H.odd, h.trans H.le, fun M k => H.sys M (k.trans h), fun M k => H.artin M (k.trans h), fun M k => H.pole M (k.trans h)⟩

variable (p) in
def special : Set (Subgroup (𝔾 p)) := insert (epsKer p) (Place.D '' pPlaces p)

def Adm (χ : K.toSubgroup →* κˣ) : Prop := χ ≠ 1 ∧ ∀ D ∈ special p, ∃ g : K.toSubgroup, ↑g ∈ D ∧ orderOf (χ g) = orderOf χ

structure Lev (T : Set (Place p)) (χ : K.toSubgroup →* κˣ) : Prop extends IsCh T χ where
  deep : ∀ w ∈ T, TrivOn χ w.D → w.IsDeep K

theorem Lev.mono' (h : Lev S χ) (hT : IsLevel K T) (k : S ⊆ T) (d : ∀ w ∈ T \ S, w.IsDeep K) : Lev T χ :=
  ⟨h.mono hT k, fun w a t => by by_cases b : w ∈ S; exacts [h.deep w b t, d w ⟨a, b⟩]⟩

variable (E Θ) in
def IsExp (χ : K.toSubgroup →* κˣ) (a : ℕ) : Prop :=
  ¬ p ∣ a ∧ ∀ T, Lev T χ → Same (nTriv E T χ) (germ (Θ K) T χ) (germ (xi W E K) T (χ ^ a))

theorem IsCh.pow_iff (h : IsCh T χ) (ha : ¬ p ∣ a) (g) : (χ ^ a) g = 1 ↔ χ g = 1 := by
  obtain ⟨n, hn⟩ := h.pow_eq
  exact ⟨fun e => (pow_eq_one_iff_of_coprime (((Fact.out : p.Prime).coprime_iff_not_dvd.2 ha).pow_left n)).1
    ⟨DFunLike.congr_fun hn g, e⟩, fun e => by simp [e]⟩

theorem isLevel_biUnion (hT : IsLevel K T) (s : Finset ι) {U : ι → Set (Place p)} (h : ∀ i ∈ s, IsLevel K (U i)) :
    IsLevel K (T ∪ ⋃ i ∈ s, U i) := by
  classical
  refine hT.union ?_
  induction s using Finset.induction_on with
  | empty => simpa using isPrimeSet_empty _
  | insert i s _ ih => rw [set_biUnion_insert]; exact (h i (by simp)).toIsPrimeSet.union (ih fun j hj => h j (by simp [hj]))

variable [CA.IsCNL W] [PComplete p W] [CharZero κ]

theorem ser_one (hT : IsLevel K T) (l : Dir p _) (x) :
    ser (pt W T (1 : K.toSubgroup →* κˣ)) l x = PowerSeries.map (algebraMap W κ) (ser (aug W _) l x) := by
  rw [← (IsCh.one hT).eq_pt ((Algebra.ofId W κ).comp (aug W _)) (by simp)]; rfl

theorem Pole.same (h : Pole E (Θ K T)) (hT : IsLevel K T) :
    Same (nPrimes K.toSubgroup (T \ E.P) - 1) (germ (Θ K) T (1 : _ →* κˣ)) (germ (xi W E K) T 1) := by
  have := zpFinite hT
  have s := (IsCh.one (κ := κ) hT).smooth (W := W)
  obtain ⟨u, h⟩ := h
  choose c h1 h2 using h
  have e : ∀ l, PolyFn.ev l (coeff (nPrimes K.toSubgroup (T \ E.P) - 1) (germ (xi W E K) T (1 : _ →* κˣ))) = algebraMap W κ (c l) :=
    fun l => by rw [germ, s.ev_coeff, ser_one hT, coeff_map, (h1 l).coeff]
  refine ⟨_, coeff (nPrimes K.toSubgroup (T \ E.P) - 1) (germ (xi W E K) T 1), s.lead_tay.2 fun l => ?_, s.lead_tay.2 fun l => ?_,
    associated_unit_mul_left _ _ ((u.isUnit.map (algebraMap W κ)).map (algebraMap κ _))⟩
  · rw [map_mul, e, ser_one hT]; simpa using lead_map (algebraMap W κ) (h2 l)
  · rw [e, ser_one hT]; exact lead_map _ (h1 l)

theorem Zeta.prod_init (H : Zeta E K κ Θ) (hL : L.toSubgroup ≤ K.toSubgroup) (e : ∀ g : K.toSubgroup, ↑g ∈ L ↔ ψ g = 1)
    (k : IsCh T ψ) (h : IsCh T χ) (h' : IsCh T χ') {n : ℕ}
    (s : Same n (germ (Θ L) T (χ.comp (Subgroup.inclusion hL))) (germ (xi W E L) T (χ'.comp (Subgroup.inclusion hL))))
    (o : ∑ i ∈ range (orderOf ψ), (germ (xi W E K) T (χ' * ψ ^ i)).order ≤ n) :
    Associated (∏ i ∈ range (orderOf ψ), init (germ (Θ K) T (χ * ψ ^ i))) (∏ i ∈ range (orderOf ψ), init (germ (xi W E K) T (χ' * ψ ^ i))) := by
  have := zpFinite k.level
  have := zpFinite (k.level.mono hL)
  have r : ∀ {χ : K.toSubgroup →* κˣ}, IsCh T χ → (pt W T χ).comp (push W (Cl.map hL subset_rfl)) = pt W T (χ.comp (Subgroup.inclusion hL)) :=
    fun h => (h.res hL).eq_pt _ fun g => by simp [h.pt_of]
  replace s := s.map (restr p κ (Cl.map hL (subset_refl T))).toRingHom
  rw [germ, germ, ← r h, ← r h', ← h.smooth.tay_push, ← h'.smooth.tay_push] at s
  have a1 := H.artin K le_rfl L hL T χ ψ h k e
  have a2 := artin_xi W κ H.odd H.le L hL T χ' ψ h' k e
  rw [← map_prod, ← map_prod]
  refine (a1.map init).symm.trans ((s.init (le_trans ?_ o)).trans (a2.map init))
  obtain ⟨u, hu⟩ := a2
  rw [← order_prod, ← hu, order_mul]; exact le_self_add

theorem Zeta.C8_2 (H : Zeta E K κ Θ) (hL : L.toSubgroup ≤ K.toSubgroup) (e : ∀ g : K.toSubgroup, ↑g ∈ L ↔ ψ g = 1)
    (k : IsCh T ψ) (h : IsCh T χ) (lev : ∀ w ∈ T, ¬ w.IsDeep K → ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ψ g = 1 ∧ χ g ≠ 1)
    {g : K.toSubgroup} (g1 : eps p g = 1) (g2 : ψ g = 1) (g3 : χ g ≠ 1)
    (ha : IsExp E Θ χ a) (hb : IsExp E Θ (χ.comp (Subgroup.inclusion hL)) b) : χ g ^ a = χ g ^ b := by
  let 𝒳 := insert (χ ^ a) ((fun i : ℕ => χ ^ b * ψ ^ i) '' range (orderOf ψ))
  have nt : ∀ ν ∈ 𝒳, ∀ g, ψ g = 1 → χ g ≠ 1 → ν g ≠ 1 := by
    rintro _ (rfl | ⟨i, -, rfl⟩) g g2 g3 e
    exacts [g3 ((h.pow_iff ha.1 g).1 e), g3 ((h.pow_iff hb.1 g).1 (by simpa [g2] using e))]
  obtain ⟨U, TU, dU, -, sp⟩ := exists_separates W (𝒳 := 𝒳) H.odd H.le h.level (((range _).finite_toSet.image _).insert _)
    (by rintro _ (rfl | ⟨i, -, rfl⟩); exacts [h.pow a, (h.pow b).mul (k.pow i)])
    (fun ν hν w hw t => by by_contra d; obtain ⟨g, a, b, c⟩ := lev w hw d; exact nt ν hν g b c (t g a)) g g1 fun ν hν => nt ν hν g g2 g3
  have l1 : Lev T χ := ⟨h, fun w hw t => by by_contra d; obtain ⟨g, a, b, c⟩ := lev w hw d; exact c (t g a)⟩
  have l2 : Lev T (χ.comp (Subgroup.inclusion hL)) := ⟨h.res hL, fun w hw t => Place.IsDeep.mono (by
    by_contra d; obtain ⟨g, a, b, c⟩ := lev w hw d; exact c (t ⟨g, (e g).2 b⟩ a)) hL⟩
  have hU := h.mono sp.level TU
  have a1 := (ha.2 U (l1.mono' sp.level TU dU)).init (by rw [sp.order _ (.inl rfl), nTriv_congr (h.pow_iff ha.1)])
  have a2 := H.prod_init hL e (k.mono sp.level TU) hU (hU.pow b) (hb.2 U (l2.mono' (sp.level.mono hL) TU fun w hw => (dU w hw).mono hL)) (by
    rw [sum_congr rfl fun i hi => sp.order _ (.inr ⟨i, hi, rfl⟩), ← Nat.cast_sum, Nat.cast_le, ← nTriv_congr ((h.res hL).pow_iff hb.1)]
    exact sum_nTriv_le H.le sp.level hL _ _ _ (fun i hi j hj e => pow_injOn_Iio_orderOf (mem_range.1 hi) (mem_range.1 hj) (mul_left_cancel (a := χ ^ b) e))
      fun i g => by simp [(e (Subgroup.inclusion hL g)).1 g.2])
  have d := (dvd_prod_of_mem _ (mem_range.2 k.orderOf_pos)).trans a2.dvd
  rw [pow_zero ψ, mul_one χ] at d
  obtain ⟨i, hi, d⟩ := (sp.prime _ (.inl rfl)).exists_mem_finset_dvd (a1.symm.dvd.trans d)
  have m : χ ^ b * ψ ^ i ∈ 𝒳 := .inr ⟨i, hi, rfl⟩
  simpa [g2] using DFunLike.congr_fun (sp.inj _ (.inl rfl) _ m ((sp.prime _ (.inl rfl)).associated_of_dvd (sp.prime _ m) d)) g

variable [FaithfulSMul W κ]

open Classical in
variable (W) in
theorem exists_exact (hp : p ≠ 2) (hK : K ≤ E.E) (h : IsCh T χ) (nt : χ ≠ 1 → ∀ D ∈ special p, ¬ TrivOn χ D) :
    ∃ U, IsCh U χ ∧ (∀ w ∈ U \ T, w.IsDeep K) ∧ ¬ X ^ (nTriv E U χ + if χ = 1 then 0 else 1) ∣ germ (xi W E K) U χ := by
  split_ifs with c
  · subst c
    have := IsDomain.of_faithfulSMul W κ
    have := (algebraMap W κ).charZero
    obtain ⟨U, l, hU, d, n⟩ := exists_exact_order W hp hK
    have := zpFinite hU
    refine ⟨U, .one hU, fun w hw => d w ⟨hw.1, fun a => hw.2 (h.level.pPlaces_subset a)⟩, fun k => n (X_pow_dvd_iff.2 fun i hi => ?_)⟩
    have := congrArg (PolyFn.ev l) (X_pow_dvd_iff.1 k i (by rwa [nTriv_one]))
    rw [germ, (IsCh.one hU).smooth.ev_coeff, ser_one hU] at this
    simpa using this
  · have m := h.min fun w hw => nt c _ (.inr ⟨w, hw, rfl⟩)
    obtain ⟨g, a, b⟩ := not_forall₂.1 (nt c _ (.inl rfl))
    obtain ⟨U, k, d, -, sp⟩ := exists_separates W hp hK m.level (Set.finite_singleton χ) (by simpa)
      (by rintro _ rfl w hw t; exact absurd t hw.2) g a (by simpa)
    refine ⟨U, m.mono sp.level k, fun w hw => d w ⟨hw.1, fun a => hw.2 a.1⟩, fun k => ?_⟩
    exact (order_eq_nat.1 (sp.order χ rfl)).1 (X_pow_dvd_iff.1 k _ (by simp))

theorem Zeta.C8_1_level (H : Zeta E K κ Θ) (ad : Adm χ) (h : Lev T χ) : ∃ a < orderOf χ, ¬ p ∣ a ∧
    ∀ S ⊆ T, IsCh S χ → Same (nTriv E S χ) (germ (Θ K) S χ) (germ (xi W E K) S (χ ^ a)) := by
  classical
  have nt : ∀ i : ℕ, χ ^ i ≠ 1 → ∀ D ∈ special p, ¬ TrivOn (χ ^ i) D := fun i hi D hD t => by
    obtain ⟨g, a, b⟩ := ad.2 D hD
    exact hi (orderOf_dvd_iff_pow_eq_one.1 (b ▸ orderOf_dvd_of_pow_eq_one (t g a)))
  choose V cV dV eV using fun i => exists_exact W H.odd H.le (h.pow i) (nt i)
  have h1 := h.mono' (isLevel_biUnion h.level (range (orderOf χ)) fun i _ => (cV i).level) Set.subset_union_left fun w hw => by
    obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.1 (hw.1.resolve_left hw.2)
    exact dV i w ⟨hi, hw.2⟩
  let s := (range (orderOf χ)).filter fun i => ¬ p ∣ i
  obtain ⟨g, g1, g2⟩ := ad.2 _ (.inl rfl)
  obtain ⟨U, TU, -, chn, sp⟩ := exists_separates W (𝒳 := (fun i : ℕ => χ ^ i) '' s) H.odd H.le h1.level (s.finite_toSet.image _)
    (by rintro _ ⟨i, -, rfl⟩; exact h1.pow i)
    (by rintro _ ⟨i, hi, rfl⟩ w hw t; exact h1.deep w hw fun g hg => (h.pow_iff (mem_filter.1 hi).2 g).1 (t g hg)) g g1
    (by rintro _ ⟨i, hi, rfl⟩ e; exact ad.1 (orderOf_eq_one_iff.1 (by rw [← g2, (h.pow_iff (mem_filter.1 hi).2 g).1 e, orderOf_one])))
  have hU := h1.mono sp.level TU
  have := zpFinite sp.level
  have ex : ∀ i : ℕ, ∃ o : ℕ, (germ (xi W E K) U (χ ^ i)).order = o ∧ o < nTriv E U (χ ^ i) + if χ ^ i = 1 then 0 else 1 := fun i => by
    have := order_lt fun d => eV (i % orderOf χ) ((chn _ (fun w hw => (Or.inr (Set.mem_iUnion₂.2 ⟨_, mem_range.2 (Nat.mod_lt i h.orderOf_pos), hw⟩)))
      (cV _).level).dvd (isSys_xi W H.odd H.le) (cV _) d)
    rw [pow_mod_orderOf χ] at this
    obtain ⟨o, ho⟩ := ENat.ne_top_iff_exists.1 this.ne_top
    exact ⟨o, ho.symm, Nat.cast_lt.1 (ho.trans_lt this)⟩
  choose o eo lo using ex
  have cls : ∀ k : ℕ, Associated (∏ i ∈ range (orderOf (χ ^ k)), init (germ (Θ K) U (χ ^ (k * i))))
      (∏ i ∈ range (orderOf (χ ^ k)), init (germ (xi W E K) U (χ ^ (k * i)))) := fun k => by
    obtain ⟨L, hL, e⟩ := (hU.pow k).exists_field
    have r : ∀ i : ℕ, 1 * (χ ^ k) ^ i = χ ^ (k * i) := fun i => by ext; simp [pow_mul]
    have := H.prod_init hL e (hU.pow k) (.one sp.level) (.one sp.level) ((H.pole L hL U (sp.level.mono hL)).same (sp.level.mono hL))
    simp only [r, eo] at this
    refine this ?_
    rw [← Nat.cast_sum, Nat.cast_le, ← nTriv_one (M := κˣ)]
    refine Nat.le_sub_one_of_lt (lt_of_lt_of_le ?_ (sum_nTriv_le H.le sp.level hL _ (range (orderOf (χ ^ k))) (fun i => (χ ^ k) ^ i)
      (fun i hi j hj => pow_injOn_Iio_orderOf (mem_range.1 hi) (mem_range.1 hj)) fun i g => by
        rw [MonoidHom.pow_apply, (e (Subgroup.inclusion hL g)).1 g.2]; simp))
    simp only [← pow_mul χ]
    refine sum_lt_sum (fun i _ => ?_) ⟨0, mem_range.2 (hU.pow k).orderOf_pos, by simpa using lo 0⟩
    have := lo (k * i); split_ifs at this <;> omega
  have pp := (Fact.out : p.Prime)
  have pN : p ∣ orderOf χ := by
    obtain ⟨n, hn⟩ := h.orderOf_eq
    exact hn ▸ dvd_pow_self p (by rintro rfl; exact ad.1 (orderOf_eq_one_iff.1 hn))
  have split : ∀ f : ℕ → PolyFn κ (Dir p (Cl K.toSubgroup U)), ∏ i ∈ range (orderOf χ), f i = (∏ i ∈ range (orderOf (χ ^ p)), f (p * i)) * ∏ i ∈ s, f i := fun f => by
    rw [← prod_filter_mul_prod_filter_not _ (p ∣ ·) f, orderOf_pow_of_dvd pp.ne_zero pN, ← prod_image (mul_right_injective₀ pp.ne_zero).injOn]
    congr 2; ext i
    simp only [mem_filter, mem_range, mem_image, Nat.lt_div_iff_mul_lt' pN]
    exact ⟨fun ⟨a, j, e⟩ => ⟨j, e ▸ a, e.symm⟩, fun ⟨j, a, e⟩ => ⟨e ▸ a, j, e.symm⟩⟩
  have a1 := cls 1
  simp only [one_mul] at a1
  rw [pow_one χ, split, split] at a1
  have a2 := (a1.symm.of_mul_left (cls p).symm (prod_ne_zero_iff.2 fun i _ => init_ne_zero fun e => by simpa [e] using eo (p * i))).symm
  obtain ⟨a, ha, as⟩ := (match_primes rfl (fun i hi u => by
    obtain ⟨w, w1, w2, t⟩ := sp.line
    have l := lead_init (germ (Θ K) U (χ ^ i))
    rw [(hU.pow i).smooth.degree_eq hU.smooth l (y := 1) (.zero _) (by simpa [associated_one_iff_isUnit] using u) (by simp)] at l
    refine u.ne_zero ((l.unique (.zero _)).trans ?_)
    rw [germ, (hU.pow i).smooth.constantCoeff_tay, (H.sys K le_rfl).pt_eq_zero (hU.pow i) w1 w2 (t _ ⟨i, hi, rfl⟩), map_zero])
    (fun j hj => sp.prime _ ⟨j, hj, rfl⟩) a2.dvd).2 1 (mem_filter.2 ⟨mem_range.2 (pp.one_lt.trans_le (Nat.le_of_dvd h.orderOf_pos pN)), pp.not_dvd_one⟩)
  rw [pow_one χ] at as
  obtain ⟨lt, pa⟩ := mem_filter.1 ha
  refine ⟨a, mem_range.1 lt, pa, fun S k hS => (chn S (fun w hw => .inl (k hw)) hS.level).same (H.sys K le_rfl)
    (isSys_xi W H.odd H.le) hS (hS.pow a) (h.pow_iff pa) ?_⟩
  have l1 := lead_init (germ (Θ K) U χ)
  have l2 := lead_init (germ (xi W E K) U (χ ^ a))
  rw [sp.order _ ⟨a, ha, rfl⟩, nTriv_congr (h.pow_iff pa)] at l2
  rw [hU.smooth.degree_eq (hU.pow a).smooth l1 l2 as (sp.prime _ ⟨a, ha, rfl⟩).ne_zero] at l1
  exact ⟨_, _, l1, l2, as⟩

theorem Zeta.C8_1 (H : Zeta E K κ Θ) (ad : Adm χ) (h : Lev T χ) : ∃ a, IsExp E Θ χ a := by
  unfold IsExp
  by_contra! n
  choose! V lV nV using n
  obtain ⟨a, lt, pa, s⟩ := H.C8_1_level ad ⟨h.mono (isLevel_biUnion h.level ((range (orderOf χ)).filter fun i => ¬ p ∣ i)
    fun i hi => (lV i (mem_filter.1 hi).2).level) Set.subset_union_left, by
      rintro w (a | a)
      · exact h.deep w a
      · obtain ⟨i, hi, a⟩ := Set.mem_iUnion₂.1 a; exact (lV i (mem_filter.1 hi).2).deep w a⟩
  exact nV a pa (s _ (fun w hw => .inr (Set.mem_iUnion₂.2 ⟨a, by simp [lt, pa], hw⟩)) (lV a pa).toIsCh)

structure Apart (T : Set (Place p)) (χ ψ : K.toSubgroup →* κˣ) : Prop where
  ch : IsCh T χ
  ne : χ ≠ 1
  gen : ∀ D ∈ special p, ∃ g : K.toSubgroup, ↑g ∈ D ∧ ψ g = 1 ∧ orderOf (χ g) = orderOf χ
  lev : ∀ w ∈ T, ¬ w.IsDeep K → ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ψ g = 1 ∧ χ g ≠ 1

theorem Zeta.exp_mul (H : Zeta E K κ Θ) (h : Apart T χ ψ) (k : IsCh T ψ) (ha : IsExp E Θ χ a) (hb : IsExp E Θ (χ * ψ) b) :
    a ≡ b [MOD orderOf χ] := by
  obtain ⟨L, hL, e⟩ := k.exists_field
  obtain ⟨g, g1, g2, g3⟩ := h.gen _ (.inl rfl)
  have g4 : χ g ≠ 1 := fun e => h.ne (orderOf_eq_one_iff.1 (by rw [← g3, e, orderOf_one]))
  obtain ⟨c, hc⟩ := (H.mono hL).C8_1 (χ := χ.comp (Subgroup.inclusion hL)) ⟨fun n => g4 (DFunLike.congr_fun n ⟨g, (e g).2 g2⟩), fun D hD => by
    obtain ⟨g, a, b, c⟩ := h.gen D hD
    exact ⟨⟨g, (e g).2 b⟩, a, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (apply_pow_orderOf _ _))
      ((orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun _ => apply_pow_orderOf χ _)).trans c.symm.dvd)⟩⟩
    ⟨h.ch.res hL, fun w hw t => Place.IsDeep.mono (by by_contra d; obtain ⟨g, a, b, c⟩ := h.lev w hw d; exact c (t ⟨g, (e g).2 b⟩ a)) hL⟩
  rw [← g3, ← pow_eq_pow_iff_modEq, H.C8_2 hL e k h.ch h.lev g1 g2 g4 ha hc]
  simpa [g2] using (H.C8_2 (b := c) hL e k (h.ch.mul k) (fun w hw d => (h.lev w hw d).imp fun g ⟨a, b, c⟩ => ⟨a, b, by simpa [b]⟩) g1 g2 (by simpa [g2]) hb
    (by convert hc using 1; ext g; simp [(e (Subgroup.inclusion hL g)).1 g.2])).symm

theorem Zeta.exp_of_apart (H : Zeta E K κ Θ) (h : Apart T χ ψ) (k : Apart T ψ χ) (d : orderOf χ ∣ orderOf ψ)
    (hb : IsExp E Θ ψ b) : IsExp E Θ χ b := by
  obtain ⟨a, ha⟩ := H.C8_1 ⟨h.ne, fun D hD => (h.gen D hD).imp fun g e => ⟨e.1, e.2.2⟩⟩
    ⟨h.ch, fun w hw t => by by_contra d; obtain ⟨g, a, b, c⟩ := h.lev w hw d; exact c (t g a)⟩
  have gen : ∀ g, χ g = 1 → orderOf (ψ g) = orderOf ψ → orderOf ψ = orderOf (χ * ψ) := fun g a b =>
    Nat.dvd_antisymm (b ▸ orderOf_dvd_of_pow_eq_one (by simpa [a] using apply_pow_orderOf (χ * ψ) g))
      ((Commute.all χ ψ).orderOf_mul_dvd_lcm.trans (Nat.lcm_dvd d dvd_rfl))
  obtain ⟨c, hc⟩ := H.C8_1 (χ := χ * ψ) ⟨fun e => by
      obtain ⟨g, -, a, b⟩ := k.gen _ (.inl rfl)
      exact k.ne (orderOf_eq_one_iff.1 ((gen g a b).trans (orderOf_eq_one_iff.2 e))),
    fun D hD => (k.gen D hD).imp fun g ⟨e, a, b⟩ => ⟨e, by rw [← gen g a b, ← b]; simp [a]⟩⟩
    ⟨h.ch.mul k.ch, fun w hw t => by by_contra d; obtain ⟨g, a, b, c⟩ := h.lev w hw d; exact c (by simpa [b] using t g a)⟩
  have : χ ^ a = χ ^ b := pow_eq_pow_iff_modEq.2 ((H.exp_mul h k.ch ha hc).trans ((H.exp_mul k h.ch hb (mul_comm χ ψ ▸ hc)).of_dvd d).symm)
  exact ⟨hb.1, this ▸ ha.2⟩

end ArtinSoluble.C
