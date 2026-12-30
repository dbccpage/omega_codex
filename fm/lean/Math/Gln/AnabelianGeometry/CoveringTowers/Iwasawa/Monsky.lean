import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Characters

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Iwasawa

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]

namespace Monsky

section Character

variable {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T))
include hχ

theorem norm_sub_one_lt (x : T) : ‖χ x - 1‖ < 1 := by
  simpa using (norm_eval_lt_one_iff hχ (a := of p x - 1)).2 fun h => by
    simpa using h.map (augmentation p T)

theorem norm_pow_sub_one_le (x : T) (m : ℕ) : ‖χ x ^ m - 1‖ ≤ ‖χ x - 1‖ := by
  simpa using norm_eval_le_of_dvd hχ (sub_one_dvd_pow_sub_one (of p x) m)

theorem norm_p_le {x : T} (hx : χ x ≠ 1) : ‖(p : PadicAlgCl p)‖ ≤ ‖χ x - 1‖ := by
  obtain ⟨n, hn⟩ := exists_character_pow_eq_one hχ
  replace hn := hn x
  induction n generalizing x with
  | zero => simp [hx] at hn
  | succ n ih =>
    by_cases h : χ x ^ p = 1
    · simpa [geom_sum_eq hx, h] using norm_eval_le_of_dvd hχ
        (Finset.dvd_sum (s := .range p) fun m _ => sub_one_dvd_pow_sub_one (of p x) m)
    · refine (ih (x := x ^ p) (by rwa [map_pow]) (by rwa [map_pow, ← pow_mul, ← pow_succ'])).trans ?_
      simpa using norm_pow_sub_one_le hχ x p

theorem norm_pow_prime_pow_sub_one_le {x : T} {n : ℕ} (hx : χ (x ^ p ^ n) ≠ 1) :
    ‖χ (x ^ p ^ n) - 1‖ ≤ ‖χ x - 1‖ ^ n := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (of p x - 1) 1 n
  have h : ‖χ (x ^ p ^ n) - 1 - (χ x - 1) ^ p ^ n‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖χ x - 1‖ := by
    simpa using norm_eval_le_of_dvd hχ (a := p * (of p x - 1))
      (b := of p x ^ p ^ n - 1 - (of p x - 1) ^ p ^ n) ⟨r, by linear_combination hr⟩
  replace h := (h.trans_lt (mul_lt_of_lt_one_right (by simpa using hp.ne_zero)
    (norm_sub_one_lt hχ x))).trans_le (norm_p_le hχ hx)
  have h' := IsUltrametricDist.norm_add_le_max (χ (x ^ p ^ n) - 1 - (χ x - 1) ^ p ^ n)
    ((χ x - 1) ^ p ^ n)
  rw [sub_add_cancel, le_max_iff, norm_pow] at h'
  exact (h'.resolve_left h.not_ge).trans <|
    pow_le_pow_of_le_one (norm_nonneg _) (norm_sub_one_lt hχ x).le (Nat.lt_pow_self hp.one_lt).le

theorem exists_generator {κ : Type*} [Finite κ] [Nonempty κ] (x : κ → T) :
    ∃ j, ∀ l, ∃ m : ℕ, χ (x j) ^ m = χ (x l) := by
  obtain ⟨n, hn⟩ := exists_character_pow_eq_one hχ
  choose k _ hk using fun l => (Nat.dvd_prime_pow Fact.out).1 (orderOf_dvd_of_pow_eq_one (hn (x l)))
  obtain ⟨j, hj⟩ := Finite.exists_max k
  refine ⟨j, fun l => ?_⟩
  obtain ⟨m, -, hm⟩ := (hk j ▸ IsPrimitiveRoot.orderOf (χ (x j))).eq_pow_of_pow_eq_one
    (orderOf_dvd_iff_pow_eq_one.1 ((hk l).dvd.trans (pow_dvd_pow p (hj l))))
  exact ⟨m, hm⟩

theorem norm_smul_sub_one_le {V : Type*} [AddCommGroup V] [Module ℤ_[p] V] (E : AddChar V T)
    (c : ℤ_[p]) (v : V) : ‖χ (E (c • v)) - 1‖ ≤ ‖χ (E v) - 1‖ := by
  obtain ⟨n, hn⟩ := exists_character_pow_eq_one hχ
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (c.appr_spec n)
  have h : c • v = c.appr n • v + p ^ n • t • v := by linear_combination (norm := module) ht • v
  simpa [h, E.map_add_eq_mul, E.map_nsmul_eq_pow, hn] using norm_pow_sub_one_le hχ (E v) (c.appr n)

end Character

variable {ι : Type*} (F : Ultrafilter ι) {χ : ι → T →* PadicAlgCl p}
  (hχ : ∀ i, IsOpen ((χ i).ker : Set T))

def negligible (x : T) : Ideal (Iwasawa p T) where
  carrier := {a | ∀ n : ℕ, ∀ᶠ i in F, ‖eval p _ (hχ i) a‖ ≤ ‖χ i x - 1‖ ^ n}
  zero_mem' := by simp
  add_mem' ha hb n := ((ha n).and (hb n)).mono fun i h => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.1 h.2)
  smul_mem' c a ha n := (ha n).mono fun i => (norm_eval_le_of_dvd (hχ i) (dvd_mul_left a c)).trans

instance instIsPrimeNegligible (x : T) : (negligible F hχ x).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} h => ?_⟩
  · obtain ⟨i, hi⟩ := ((Ideal.eq_top_iff_one _).1 h 1).exists
    exact (norm_sub_one_lt (hχ i) x).not_ge (by simpa using hi)
  · refine forall_or_right.1 fun m => forall_or_left.1 fun n => F.eventually_or.1 ?_
    filter_upwards [h (m + n)] with i hi
    contrapose! hi
    rw [map_mul, norm_mul, pow_add]
    exact mul_lt_mul'' hi.1 hi.2 (by positivity) (by positivity)

def IsConvex (Q : Ideal (Iwasawa p T)) : Prop :=
  ∀ a ∈ Q, ∀ b, (∀ᶠ i in F, ‖eval p _ (hχ i) b‖ ≤ ‖eval p _ (hχ i) a‖) → b ∈ Q

theorem isConvex_negligible (x : T) : IsConvex F hχ (negligible F hχ x) :=
  fun _ ha _ hb n => (hb.and (ha n)).mono fun _ h => h.1.trans h.2

variable {F hχ}

theorem IsConvex.negligible_lt {Q : Ideal (Iwasawa p T)} (hQ : IsConvex F hχ Q) {x : T}
    (hxQ : of p x - 1 ∈ Q) (hx : ∀ᶠ i in F, χ i x ≠ 1) : negligible F hχ x < Q := by
  refine lt_of_le_not_ge (fun a ha => hQ _ hxQ a (by simpa using ha 1)) fun h => ?_
  obtain ⟨i, hi, hx⟩ := ((h hxQ 2).and hx).exists
  exact (pow_lt_self_of_lt_one₀ (norm_sub_pos_iff.2 hx) (norm_sub_one_lt (hχ i) x) one_lt_two).not_ge
    (by simpa using hi)

theorem p_mem_negligible {x : T} (hx : ∀ n, ∀ᶠ i in F, χ i (x ^ p ^ n) ≠ 1) :
    (p : Iwasawa p T) ∈ negligible F hχ x := fun n => (hx n).mono fun i h => by
  simpa using (norm_p_le (hχ i) h).trans (norm_pow_prime_pow_sub_one_le (hχ i) h)

variable {V : Type*} [AddCommGroup V] [Module ℤ_[p] V] (E : AddChar V T)

theorem exists_sub_smul_mem_negligible {v w : V} (hv : ∀ n, ∀ᶠ i in F, χ i (E v ^ p ^ n) ≠ 1)
    (hw : ∀ᶠ i in F, ∃ m : ℕ, χ i (E v) ^ m = χ i (E w)) :
    ∃ c : ℤ_[p], of p (E (w - c • v)) - 1 ∈ negligible F hχ (E v) := by
  obtain ⟨m, hm⟩ := hw.choice
  obtain ⟨c, hc⟩ : ∃ c, Tendsto (fun i => (m i : ℤ_[p])) F (𝓝 c) :=
    ⟨_, (F.map fun i => (m i : ℤ_[p])).le_nhds_lim⟩
  refine ⟨c, fun n => ?_⟩
  filter_upwards [hm, hv n, Metric.tendsto_nhds.1 hc (p ^ (-n : ℤ))
    (zpow_pos (Nat.cast_pos.2 (NeZero.pos p)) _)] with i hm hv hc
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1
    ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (dist_eq_norm _ c ▸ hc.le))
  have h : t • p ^ n • v = m i • v + -(c • v) := by linear_combination (norm := module) -ht • v
  refine le_trans ?_ (norm_pow_prime_pow_sub_one_le (hχ i) hv)
  simpa [h, sub_eq_add_neg w, E.map_add_eq_mul, E.map_nsmul_eq_pow, hm] using
    norm_smul_sub_one_le (hχ i) E t (p ^ n • v)

theorem IsConvex.exists_height_add_le [Module.IsTorsionFree ℤ_[p] V]
    (hE : ∀ v ≠ 0, ∀ᶠ i in F, χ i (E v) ≠ 1) {k : ℕ} {v : Fin k → V}
    (hv : LinearIndependent ℤ_[p] v) {Q : Ideal (Iwasawa p T)} [Q.IsPrime] (hQ : IsConvex F hχ Q)
    (hp : (p : Iwasawa p T) ∈ Q) (hvQ : ∀ j, of p (E (v j)) - 1 ∈ Q) :
    ∃ P : Ideal (Iwasawa p T), P.IsPrime ∧ IsConvex F hχ P ∧ (p : Iwasawa p T) ∈ P ∧
      P.height + k ≤ Q.height := by
  induction k generalizing Q with
  | zero => exact ⟨Q, ‹_›, hQ, hp, by simp⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := F.eventually_exists_iff.1
      (.of_forall fun i => exists_generator (hχ i) fun l => E (v l))
    have hn (n : ℕ) : ∀ᶠ i in F, χ i (E (v j) ^ p ^ n) ≠ 1 := by
      rw [← E.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
      exact hE _ (smul_ne_zero (NeZero.ne _) (hv.ne_zero j))
    choose c hc using fun l => exists_sub_smul_mem_negligible (hχ := hχ) E hn
      (hj.mono fun _ h => h (j.succAbove l))
    have hw : LinearIndependent ℤ_[p] fun l => v (j.succAbove l) - c l • v j := by
      rw [Fintype.linearIndependent_iff] at hv ⊢
      intro g hg l
      simpa using hv (j.insertNth (-∑ l, g l * c l) g) (by
        simpa [Fin.sum_univ_succAbove _ j, smul_sub, Finset.sum_smul, mul_smul, neg_add_eq_sub]
          using hg) (j.succAbove l)
    obtain ⟨P, h₁, h₂, h₃, h₄⟩ := ih hw (isConvex_negligible F hχ _) (p_mem_negligible hn) hc
    refine ⟨P, h₁, h₂, h₃, ?_⟩
    grw [Nat.cast_succ, ← add_assoc, h₄]
    exact Ideal.height_add_one_le_of_lt_of_isPrime (hQ.negligible_lt (hvQ j) (hE _ (hv.ne_zero j)))

variable (hχ) in
theorem isConvex_span_p (hF : ∀ x ≠ 1, ∀ᶠ i in F, χ i x ≠ 1) :
    IsConvex F hχ (Ideal.span {(p : Iwasawa p T)}) := by
  obtain ⟨d, x, hx⟩ := IsFree.exists_basis (p := p) (T := T)
  have hd := hx.height_maximalIdeal
  obtain ⟨e, -⟩ := hx
  have hm : IsConvex F hχ (IsLocalRing.maximalIdeal _) := fun a ha b h =>
    h.exists.elim fun i hi => (norm_eval_lt_one_iff _).1 (hi.trans_lt ((norm_eval_lt_one_iff _).2 ha))
  obtain ⟨P, _, hP, hp, h⟩ := hm.exists_height_add_le (AddChar.toMonoidHomEquiv.symm e.symm.toMonoidHom)
    (fun v hv => hF _ (e.symm.map_ne_one_iff.2 hv)) (Pi.basisFun ℤ_[p] (Fin d)).linearIndependent
    (p_mem_maximalIdeal p T) fun j => mem_maximalIdeal_iff_dvd.2 (by simp)
  obtain rfl | hlt := ((Ideal.span_singleton_le_iff_mem _).2 hp).eq_or_lt
  · exact hP
  have h₀ : ⊥ < Ideal.span {(p : Iwasawa p T)} := by
    simpa [bot_lt_iff_ne_bot] using (prime_p p T).ne_zero
  grw [← Ideal.height_add_one_le_of_lt_of_isPrime hlt, ← Ideal.height_add_one_le_of_lt_of_isPrime h₀,
    Ideal.height_bot, hd, Nat.card_fin] at h
  norm_cast at h
  omega

end Monsky

theorem exists_finset_lt_norm_eval {a : Iwasawa p T} (ha : ¬(p : Iwasawa p T) ∣ a) {r : ℝ}
    (hr : r < 1) :
    ∃ S : Finset T, 1 ∉ S ∧ ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)),
      (∀ x ∈ S, χ x ≠ 1) → r < ‖eval p χ hχ a‖ := by
  classical
  contrapose! ha
  choose χ hχ hS ha using fun S : Finset T => ha (S.erase 1) (by simp)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (NeZero.ne (p : PadicAlgCl p))) hr
  refine (prime_p p T).dvd_of_dvd_pow (n := n) <| Ideal.mem_span_singleton.1 <|
    Monsky.isConvex_span_p (F := .of atTop) hχ (fun x hx => Ultrafilter.of_le _ ?_) _
      (Ideal.mem_span_singleton_self _) _ (.of_forall fun S => ?_)
  · exact (eventually_ge_atTop {x}).mono fun S h => hS S x (by simpa [hx] using h)
  · simpa using (pow_le_pow_left₀ (norm_nonneg _) (ha S) n).trans hn.le

theorem exists_finset_eval_ne_zero {a : Iwasawa p T} (ha : a ≠ 0) :
    ∃ S : Finset T, 1 ∉ S ∧ ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)),
      (∀ x ∈ S, χ x ≠ 1) → eval p χ hχ a ≠ 0 := by
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor ha (prime_p p T).irreducible
  obtain ⟨S, hS, h⟩ := exists_finset_lt_norm_eval hb one_pos
  exact ⟨S, hS, fun χ hχ hx => by simpa [NeZero.ne p] using h χ hχ hx⟩

end MainClauses.AnabelianReciprocity.Tower.Iwasawa
