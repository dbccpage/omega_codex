import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TaylorCoefficients

noncomputable section
namespace ArtinSoluble.C
open PowerSeries Expansion Finset

section algebra
variable {R R' ι : Type} [CommRing R] [CommRing R'] {a b e : R⟦X⟧} {c d : R} {n k : ℕ}

theorem lead_iff : Lead n a c ↔ (∀ i < n, coeff i a = 0) ∧ coeff n a = c := by
  refine ⟨fun h => ⟨X_pow_dvd_iff.1 (h.imp fun _ h => h.1), h.coeff⟩, fun ⟨h, e⟩ => ?_⟩
  obtain ⟨b, hb⟩ := X_pow_dvd_iff.2 h
  exact ⟨b, hb, (Lead.coeff ⟨b, hb, rfl⟩).symm.trans e⟩

theorem lead_map (f : R →+* R') (h : Lead n a c) : Lead n (map f a) (f c) := by
  obtain ⟨b, rfl, rfl⟩ := h
  exact ⟨PowerSeries.map f b, by simp, rfl⟩

theorem order_of_lead (h : Lead n a c) (hc : c ≠ 0) : a.order = n := order_eq_nat.2 ⟨h.coeff ▸ hc, (lead_iff.1 h).1⟩

theorem order_lt (h : ¬ X ^ n ∣ a) : a.order < n := by
  by_contra! k
  exact h (X_pow_dvd_iff.2 fun i hi => coeff_of_lt_order i ((Nat.cast_lt.2 hi).trans_le k))

def Same (n : ℕ) (a b : R⟦X⟧) : Prop := ∃ c d, Lead n a c ∧ Lead n b d ∧ Associated c d

theorem Same.map (f : R →+* R') : Same n a b → Same n (PowerSeries.map f a) (PowerSeries.map f b) :=
  fun ⟨_, _, h, k, e⟩ => ⟨_, _, lead_map f h, lead_map f k, e.map f⟩

variable [IsDomain R]

theorem lead_cancel (he : Lead k e c) (hc : c ≠ 0) (h : Lead (k + n) (e * a) d) : ∃ d', Lead n a d' ∧ d = c * d' := by
  obtain ⟨b, hb⟩ : X ^ n ∣ a := by
    obtain ⟨e, rfl, rfl⟩ := he
    obtain ⟨b, hb, -⟩ := h
    refine X_prime.pow_dvd_of_dvd_mul_left n (a := e) (by rwa [X_dvd_iff]) ⟨b, mul_left_cancel₀ (pow_ne_zero k X_ne_zero) ?_⟩
    linear_combination hb
  exact ⟨_, ⟨b, hb, rfl⟩, h.unique (he.mul ⟨b, hb, rfl⟩)⟩

def init : R⟦X⟧ →* R := constantCoeff.toMonoidHom.comp divXPowOrderHom

theorem lead_init (a : R⟦X⟧) : Lead a.order.toNat a (init a) := ⟨_, X_pow_order_mul_divXPowOrder.symm, rfl⟩

theorem init_ne_zero (h : a ≠ 0) : init a ≠ 0 := (lead_init a).coeff ▸ coeff_order h

theorem init_of_lead (h : Lead n a c) (hc : c ≠ 0) : init a = c := (lead_init a).unique (by simpa [order_of_lead h hc])

theorem Same.init (h : Same n a b) (hb : b.order ≤ n) : Associated (init a) (init b) := by
  obtain ⟨c, d, h, k, e⟩ := h
  have hd : d ≠ 0 := by
    rintro rfl
    have := (nat_le_order b (n + 1) fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim ((lead_iff.1 k).1 i) (· ▸ k.coeff)).trans hb
    exact Nat.not_succ_le_self n (Nat.cast_le.1 this)
  rwa [init_of_lead h (e.ne_zero_iff.2 hd), init_of_lead k hd]

theorem exists_prime_dvd {P : ι → R} {t : Finset ι} (hP : ∀ j ∈ t, Prime (P j)) (hc : ¬ IsUnit c) (h : c ∣ ∏ j ∈ t, P j) :
    ∃ j ∈ t, P j ∣ c := by
  induction t using Finset.cons_induction with
  | empty => exact absurd (isUnit_of_dvd_one h) hc
  | cons j t hj ih =>
    rw [prod_cons] at h
    rcases (hP j (by simp)).left_dvd_or_dvd_right_of_dvd_mul h with h | h
    · exact ⟨j, by simp, h⟩
    · obtain ⟨i, hi, h⟩ := ih (fun j hj => hP j (by simp [hj])) h
      exact ⟨i, by simp [hi], h⟩

theorem match_primes {A P : ι → R} {s t : Finset ι} (hc : s.card = t.card) (hA : ∀ i ∈ s, ¬ IsUnit (A i))
    (hP : ∀ j ∈ t, Prime (P j)) (h : ∏ i ∈ s, A i ∣ ∏ j ∈ t, P j) :
    ∏ j ∈ t, P j ∣ ∏ i ∈ s, A i ∧ ∀ i ∈ s, ∃ j ∈ t, Associated (A i) (P j) := by
  classical
  induction s using Finset.strongInduction generalizing t with | H s ih => ?_
  have key : ∀ i ∈ s, ∏ j ∈ t, P j ∣ ∏ i ∈ s, A i ∧ ∃ j ∈ t, Associated (A i) (P j) := by
    intro i hi
    obtain ⟨j, hj, d⟩ := exists_prime_dvd hP (hA i hi) ((dvd_prod_of_mem A hi).trans h)
    rw [← mul_prod_erase s A hi, ← mul_prod_erase t P hj] at h ⊢
    have d' := (@ih _ (erase_ssubset hi) (t.erase j) (by simp [hi, hj, hc]) (fun _ h => hA _ (mem_of_mem_erase h))
      (fun _ h => hP _ (mem_of_mem_erase h)) ((mul_dvd_mul_iff_left (hP j hj).ne_zero).1 ((mul_dvd_mul_right d _).trans h))).1
    exact ⟨mul_dvd_mul d d', j, hj, associated_of_dvd_dvd ((mul_dvd_mul_iff_right
      (prod_ne_zero_iff.2 fun _ h => (hP _ (mem_of_mem_erase h)).ne_zero)).1 ((mul_dvd_mul_left _ d').trans h)) d⟩
  refine ⟨?_, fun i hi => (key i hi).2⟩
  obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
  · simp [card_eq_zero.1 hc.symm]
  · exact (key i hi).1

end algebra

open Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {W G κ : Type} [CommRing W] [CommGroup G] [TopologicalSpace G] [Field κ] [Algebra W κ]
  [Algebra ℤ_[p] W] [CA.IsCNL W] [PComplete p W] [IsFiniteZpModule p G] {f f' : Iwasawa W G →ₐ[W] κ} {n m : ℕ} {x y : Iwasawa W G}

theorem lead_double {l : Dir p G} {c : κ} (h : Lead n (ser f l x) c) : Lead n (ser f (l * l) x) (2 ^ n * c) := by
  have hs : ∀ (R : Type) [CommRing R], HasSubst (X * (2 + X) : R⟦X⟧) := fun R _ => .of_constantCoeff_zero' (by simp)
  let σ := fun (R : Type) [CommRing R] => substAlgHom (R := R) (hs R)
  have nat : ∀ {R R' : Type} [CommRing R] [CommRing R'] (j : R →+* R') (a), PowerSeries.map j (σ R a) = σ R' (PowerSeries.map j a) := by
    intro R R' _ _ j a
    simp only [σ, coe_substAlgHom]
    refine (map_subst (hs R) a).trans ?_
    congr 1
    change PowerSeries.map j _ = _
    simp [map_ofNat]
  have σX : ∀ (R : Type) [CommRing R], σ R X = X * (2 + X) := fun R _ => substAlgHom_X _
  have σC : ∀ (R : Type) [CommRing R] (r : R), σ R (PowerSeries.C r) = PowerSeries.C r := fun R _ r => (σ R).commutes r
  have σ0 : ∀ (R : Type) [CommRing R] (a), constantCoeff (σ R a) = constantCoeff a := fun R _ a => by
    conv_lhs => rw [eq_X_mul_shift_add_const a]
    simp [σX, σC]
  have hb : ∀ a : ℤ_[p], σ ℤ_[p] (binomialSeries ℤ_[p] a) = binomialSeries ℤ_[p] (a + a) := fun a => PowerSeries.ext fun k => by
    refine PadicInt.denseRange_natCast.induction_on a (isClosed_eq ?_ ?_) fun a => ?_
    · have : ∀ b : ℤ_[p]⟦X⟧, coeff k (σ _ b) = ∑ i ∈ range (k + 1), coeff i b * coeff k (σ ℤ_[p] (X ^ i)) := fun b => by
        conv_lhs => rw [eq_X_pow_mul_shift_add_trunc (k + 1) b, ← Polynomial.eval₂_C_X_eq_coe, eval₂_trunc_eq_sum_range]
        rw [map_add, LinearMap.map_add, map_mul, map_pow, σX, mul_pow, mul_assoc, coeff_X_pow_mul']
        simp [σC]
      simp only [fun a : ℤ_[p] => this (binomialSeries ℤ_[p] a), binomialSeries_coeff]; fun_prop
    · simp only [binomialSeries_coeff]; fun_prop
    · rw [binomialSeries_add, binomialSeries_nat, map_pow, ← mul_pow, map_add, σX, map_one]; congr 2; ring
  have hb' : ∀ a : Multiplicative ℤ_[p], bin W (Iwasawa W G) a =
      PowerSeries.map ((algebraMap W _).comp (algebraMap ℤ_[p] W)) (binomialSeries ℤ_[p] a.toAdd) := fun a =>
    PowerSeries.ext fun k => by simp [coeff_bin]
  have : arc W (l * l) = (σ _).toRingHom.comp (arc W l) := ringHom_ext' (maximalIdeal _)
    (by rw [mem_max, map_natCast]; exact PComplete.mem_maximalIdeal p _)
    (fun g => mem_max.2 (by simpa [(arcSpec (l * l)).2] using of_sub_one_mem (W := W) g))
    (by simp [(arcSpec l).1, (arcSpec (l * l)).1, σC]) fun g => by
      change _ = σ _ (arc W l _)
      rw [(arcSpec _).2, (arcSpec _).2, map_mul, σC, hb', hb', ← nat, hb]; rfl
  have e : ser f (l * l) x = σ κ (ser f l x) := by rw [ser, this]; exact nat _ _
  obtain ⟨b, h, rfl⟩ := h
  exact ⟨(2 + X) ^ n * σ κ b, by rw [e, h, map_mul, map_pow, σX, mul_pow, mul_assoc], by simp [σ0, map_ofNat]⟩

variable [CharZero κ] {c d : PolyFn κ (Dir p G)}

theorem Smooth.lead_tay (hf : Smooth f) : Lead n (tay p f x) c ↔ ∀ l, Lead n (ser f l x) (PolyFn.ev l c) := by
  simp only [lead_iff, PolyFn.ext_iff, hf.ev_coeff, map_zero]
  exact ⟨fun h l => ⟨fun i hi => h.1 i hi l, h.2 l⟩, fun h => ⟨fun i hi l => (h l).1 i hi, fun l => (h l).2⟩⟩

theorem Smooth.degree_eq (hf : Smooth f) (hf' : Smooth f') (h : Lead n (tay p f x) c) (k : Lead m (tay p f' y) d)
    (e : Associated c d) (hd : d ≠ 0) : n = m := by
  obtain ⟨l, hl⟩ : ∃ l, PolyFn.ev l d ≠ 0 := by simpa [PolyFn.ext_iff] using hd
  obtain ⟨u, rfl⟩ := e
  obtain ⟨a, -, ha⟩ := PolyFn.eq_of_isUnit u.isUnit
  rw [hf.lead_tay] at h; rw [hf'.lead_tay] at k
  have h1 := (h (l * l)).unique (lead_double (h l))
  have h2 := (k (l * l)).unique (lead_double (k l))
  have : (2 : κ) ^ n = 2 ^ m := mul_right_cancel₀ hl (by rw [← h2]; simp [h1, ha, mul_assoc])
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast this)

end ArtinSoluble.C
