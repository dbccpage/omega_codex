import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Heights

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] {j : T →ₜ* T₀} {σ : T →ₜ* T}

structure Arc (c : CyclicCover p r j σ) (q : Ideal (Iwasawa p T)) (V : Type) [CommRing V] where
  hom : Iwasawa p T →+* V
  isUnit : ∀ a ∉ q, IsUnit (hom a)
  step : Fin r → V
  hom_up : ∀ l (n : ℕ), hom (Iwasawa.of p (c.up (.inr (l, n)))) =
    hom (Iwasawa.of p (c.up (.inr (l, 0)))) + n * step l
  index : Fin r
  ne_zero : step index ≠ 0
  not_isUnit : ¬ IsUnit (step index)
  dvd : ∀ l, step index ∣ step l

namespace Arc

private theorem exists_valuationRing {R : Type} [CommRing R] {P q : Ideal R} [P.IsPrime] [q.IsPrime]
    (h : P ≤ q) : ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (φ : R →+* V),
      (∀ a, φ a = 0 ↔ a ∈ P) ∧ ∀ a, IsUnit (φ a) ↔ a ∉ q := by
  let f : Localization.AtPrime q →+* P.ResidueField :=
    IsLocalization.lift (M := q.primeCompl) (g := algebraMap R _) fun y =>
      isUnit_iff_ne_zero.2 fun hy => y.2 (h (Ideal.algebraMap_residueField_eq_zero.1 hy))
  obtain ⟨A, hA, hl⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, inferInstance, inferInstance, inferInstance,
    (f.codRestrict A.toSubring hA).comp (algebraMap R _), fun a => ?_, fun a => ?_⟩
  · refine Subtype.ext_iff.trans (?_ : f (algebraMap R _ a) = 0 ↔ _)
    rw [IsLocalization.lift_eq, Ideal.algebraMap_residueField_eq_zero]
  · exact (isUnit_map_iff (f.codRestrict A.toSubring hA) _).trans
      (IsLocalization.AtPrime.isUnit_to_map_iff _ q a)

variable {q : Ideal (Iwasawa p T)}

theorem exists_hom_eq_zero (c : CyclicCover p r j σ) (hr : 2 ≤ r) (hq : IsGoodPrime j q)
    {h : Iwasawa p T} (hh : h ∈ q) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : CharP V p) (A : Arc c q V), A.hom h = 0 := by
  classical
  have := c.isFree_up
  have := c.isFree_down
  have := hq.isPrime
  have hp : p.Prime := Fact.out
  let y (l : Fin r) (i : ZMod p) := Iwasawa.of p (c.up (.inr (l, i)))
  have hy (l i) : y l i - y l 0 ∈ q := hq.ker_le (by simp [y, c.map_inr])
  let s := insert (p : Iwasawa p T) <| insert h <| (Finset.univ ×ˢ Finset.Ico 2 p).image
    fun a : Fin r × ℕ => y a.1 a.2 - y a.1 0 - a.2 * (y a.1 1 - y a.1 0)
  obtain ⟨P, hP, hPq⟩ := Ideal.exists_minimalPrimes_le (I := .span (s : Set (Iwasawa p T))) (J := q) <| by
    simp only [Ideal.span_le, s, Finset.coe_insert, Set.insert_subset_iff, Finset.coe_image,
      Set.image_subset_iff]
    exact ⟨hq.natCast_mem, hh, fun a _ => q.sub_mem (hy _ _) (q.mul_mem_left _ (hy _ _))⟩
  have := hP.1.1
  have hs {a} (ha : a ∈ s) : a ∈ P := hP.1.2 (Ideal.subset_span ha)
  have hpP : (p : Iwasawa p T) ∈ P := hs (Finset.mem_insert_self _ _)
  have hJ : ¬ RingHom.ker (Iwasawa.map p j) ≤ P := fun hle => by
    have := c.isPrime_ker
    have h₁ := (Ideal.height_add_one_le_of_lt_of_isPrime (hle.lt_of_not_ge fun h => by
      simpa [hp.ne_zero] using h hpP)).trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP)
    rw [c.height_ker] at h₁
    have h₂ : r * (p - 1) + 1 ≤ s.card := by exact_mod_cast h₁
    have h₃ : s.card ≤ r * (p - 2) + 1 + 1 := by
      unfold s
      grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_image_le]
      simp
    rw [show p - 1 = p - 2 + 1 by have := hp.two_le; omega, mul_add] at h₂
    omega
  obtain ⟨V, _, _, _, φ, h0, hu⟩ := exists_valuationRing hPq
  have : CharP V p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using (h0 _).2 hpP)
  let d (l) := φ (y l 1 - y l 0)
  have hd (l) (n : ℕ) : φ (y l n) = φ (y l 0) + n * d l := by
    rw [CharP.cast_eq_mod V p n, ← ZMod.natCast_mod n p]
    have hn := Nat.mod_lt n hp.pos
    generalize n % p = n at hn
    rcases lt_or_ge n 2 with h2 | h2
    · interval_cases n <;> simp [d]
    · have := (h0 _).2 (hs (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (a := (l, n)) (by simp [hn, h2])))))
      simp only [d, map_sub, map_mul, map_natCast] at this ⊢
      linear_combination this
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨l₀, hl⟩ := Finite.exists_max fun l => Ideal.span {d l}
  replace hl (l) : d l₀ ∣ d l := Ideal.span_singleton_le_span_singleton.1 (hl l)
  refine ⟨V, _, ‹_›, ‹_›, ⟨φ, fun a => (hu a).2, d, hd, l₀, fun hz => hJ ?_,
    fun h => (hu _).1 h (hy _ _), hl⟩,
    (h0 _).2 (hs (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩
  rw [← c.span_normal, Ideal.span_le, Set.range_subset_iff]
  rintro ⟨l, i, hi⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective i
  refine (h0 (y l n - y l 0)).1 ?_
  rw [map_sub, hd, show d l = 0 by simpa [hz] using hl l]
  ring

variable {c : CyclicCover p r j σ} {V : Type} [CommRing V] (A : Arc c q V)

def orbit : Iwasawa p T →+* ℕ → V :=
  RingHom.pi fun i => A.hom.comp (Iwasawa.map p σ ^ i).toRingHom

theorem orbit_apply (a : Iwasawa p T) (i : ℕ) : A.orbit a i = A.hom ((Iwasawa.map p σ ^ i) a) := rfl

theorem orbit_up (l : Fin r) (n i : ℕ) : A.orbit (Iwasawa.of p (c.up (.inr (l, n)))) i =
    A.hom (Iwasawa.of p (c.up (.inr (l, 0)))) + (n + i) * A.step l := by
  rw [orbit_apply, c.map_deck_pow_inr, ← Nat.cast_add, A.hom_up, Nat.cast_add]

theorem orbit_up_zero (l : Fin r) (i : ℕ) : A.orbit (Iwasawa.of p (c.up (.inr (l, 0)))) i =
    A.hom (Iwasawa.of p (c.up (.inr (l, 0)))) + i * A.step l := by
  simpa using A.orbit_up l 0 i

private theorem dvd_fwdDiff_of_map_eq_zero {n : ℕ}
    (h : ∀ a, A.step A.index ^ n ∣ (fwdDiff 1)^[n] (A.orbit a) 0) {b : Iwasawa p T}
    (hb : Iwasawa.map p j b = 0) : A.step A.index ^ (n + 1) ∣ (fwdDiff 1)^[n] (A.orbit b) 0 := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (c.span_normal.ge hb)
  rw [map_sum, fwdDiff_iter_finsetSum, Finset.sum_apply]
  refine Finset.dvd_sum fun k _ => ?_
  obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective k.2.1
  have : A.orbit (a k * c.normal k) = (m * A.step k.1) • A.orbit (a k) := funext fun i => by
    simp only [CyclicCover.normal, ← hm, map_mul, map_sub, Pi.mul_apply, Pi.sub_apply, orbit_up,
      orbit_up_zero, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, fwdDiff_iter_const_smul, pow_succ']
  exact mul_dvd_mul ((A.dvd _).mul_left _) (h _)

private theorem dvd_fwdDiff (n : ℕ) (a : Iwasawa p T) :
    A.step A.index ^ n ∣ (fwdDiff 1)^[n] (A.orbit a) 0 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have : fwdDiff 1 (A.orbit a) = A.orbit (Iwasawa.map p σ a - a) := funext fun i => by
      simp only [fwdDiff, map_sub, orbit_apply, pow_succ, AlgHom.mul_apply]
    rw [Function.iterate_succ_apply, this]
    exact A.dvd_fwdDiff_of_map_eq_zero ih (by rw [map_sub, c.map_map_deck, sub_self])

def orbitSum : Iwasawa p T →+ V :=
  .mk' (fun a => ∑ i ∈ .range p, A.orbit a i) fun _ _ => by simp [Finset.sum_add_distrib]

theorem orbitSum_apply (a : Iwasawa p T) : A.orbitSum a = ∑ i ∈ .range p, A.orbit a i := rfl

theorem orbitSum_mul {s : Iwasawa p T} (hs : Iwasawa.map p σ s = s) (a : Iwasawa p T) :
    A.orbitSum (s * a) = A.hom s * A.orbitSum a := by
  simp only [orbitSum_apply, Finset.mul_sum, map_mul, Pi.mul_apply, A.orbit_apply s, AlgHom.coe_pow,
    Function.iterate_fixed hs]

variable [CharP V p]

private theorem dvd_sum_of_dvd_fwdDiff {t : V} {f : ℕ → V} (h : t ∣ (fwdDiff 1)^[p - 1] f 0) :
    t ∣ ∑ i ∈ .range p, f i := by
  have hp : p.Prime := Fact.out
  have h₁ : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hc (k) (hk : k < p) : ((p - 1).choose k : V) = (-1) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := congrArg (Nat.cast (R := V)) (Nat.choose_succ_succ' (p - 1) k)
      rw [h₁, (CharP.cast_eq_zero_iff V p _).2 (hp.dvd_choose_self k.succ_ne_zero hk), Nat.cast_add,
        ih (by omega)] at this
      linear_combination -this
  rw [fwdDiff_iter_eq_sum_shift, h₁] at h
  rw [← (isUnit_one.neg.pow (p - 1)).dvd_mul_left, Finset.mul_sum]
  convert h using 2 with k hk
  rw [Finset.mem_range] at hk
  simp [hc k hk, ← pow_add, show p - 1 - k + k = p - 1 by omega]

theorem pow_dvd_orbitSum (a : Iwasawa p T) : A.step A.index ^ (p - 1) ∣ A.orbitSum a :=
  dvd_sum_of_dvd_fwdDiff (A.dvd_fwdDiff _ a)

theorem pow_dvd_orbitSum_of_map_eq_zero {a : Iwasawa p T} (h : Iwasawa.map p j a = 0) :
    A.step A.index ^ (p - 1 + 1) ∣ A.orbitSum a :=
  dvd_sum_of_dvd_fwdDiff (A.dvd_fwdDiff_of_map_eq_zero (A.dvd_fwdDiff _) h)

private theorem sum_range_pow {k : ℕ} (hk : k ≤ p - 1) :
    ∑ i ∈ .range p, (i : V) ^ k = if k = p - 1 then -1 else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have : ∑ i ∈ .range p, (i : V) ^ k = ZMod.castHom dvd_rfl V (∑ x : ZMod p, x ^ k) := by
    rw [map_sum]
    exact Finset.sum_nbij' Nat.cast ZMod.val (by simp) (by simp [ZMod.val_lt])
      (fun _ h => ZMod.val_cast_of_lt (Finset.mem_range.1 h)) (by simp) (by simp)
  rw [this]
  split_ifs with h
  · have (x : ZMod p) : x ^ k = 1 - if x = 0 then 1 else 0 := by
      rw [h, ZMod.pow_card_sub_one]
      split_ifs <;> simp_all
    simp [this]
  · rw [FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega), map_zero]

theorem orbitSum_pow (l : Fin r) {n : ℕ} (hn : n ≤ p - 1) :
    A.orbitSum (Iwasawa.of p (c.up (.inr (l, 0))) ^ n) =
      A.step l ^ (p - 1) * if n = p - 1 then -1 else 0 := by
  simp only [orbitSum_apply, map_pow, Pi.pow_apply, orbit_up_zero, add_comm (A.hom _), add_pow, mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [Finset.sum_range_succ, sum_range_pow hn, Finset.sum_eq_zero fun k hk => ?_]
  · split_ifs with h <;> simp [h]
  · rw [Finset.mem_range] at hk
    simp [sum_range_pow (V := V) (hk.le.trans hn), (hk.trans_le hn).ne]

end Arc

end MainClauses.AnabelianReciprocity.Tower.Cyclic
