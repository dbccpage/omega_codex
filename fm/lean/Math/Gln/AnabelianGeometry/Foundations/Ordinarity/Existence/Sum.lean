import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Statements

universe u v

namespace PadicSections
namespace O

section OrthogonalitySumLemmas

variable {P : Type u} [AddCommGroup P]

private theorem pow_add_nsmul_eq_zero_of_pow_nsmul_eq_zero {m : ℕ} {x : P} {a : ℕ} (b : ℕ) (h : (m ^ a) • x = 0) :
    (m ^ (a + b)) • x = 0 := by
  rw [pow_add, mul_comm, mul_smul, h, smul_zero]

private theorem coprime_card_div_card_primary_torsion (G : AddSubgroup P) (hG : (G : Set P).Finite) (T : Set P)
    (m : ℕ) (hT : ∀ c, c ∈ T ↔ c ∈ G ∧ ∃ n : ℕ, (m ^ n) • c = 0) :
    Nat.Coprime (Nat.card G / Nat.card T) m := by
  have : Finite G := hG.to_subtype
  let S : AddSubgroup G :=
    { carrier := {x | ∃ n : ℕ, (m ^ n) • (x : P) = 0}
      add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a + b, ?_⟩
        show (m ^ (a + b)) • ((x : P) + (y : P)) = 0
        rw [smul_add, pow_add_nsmul_eq_zero_of_pow_nsmul_eq_zero b ha, add_comm a b, pow_add_nsmul_eq_zero_of_pow_nsmul_eq_zero a hb, add_zero]
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := by
        rintro x ⟨a, ha⟩
        refine ⟨a, ?_⟩
        show (m ^ a) • (-(x : P)) = 0
        rw [smul_neg, ha, neg_zero] }
  have hST : Nat.card S = Nat.card T := Nat.card_congr
    { toFun := fun x => ⟨((x : G) : P), (hT _).2 ⟨(x : G).2, x.2⟩⟩
      invFun := fun t => ⟨⟨t, ((hT t).1 t.2).1⟩, ((hT t).1 t.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpos : 0 < Nat.card S := Nat.card_pos
  have hN : Nat.card G / Nat.card T = Nat.card (G ⧸ S) := by
    rw [← hST, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S,
      Nat.mul_div_cancel _ hpos]
  rw [hN]
  refine Nat.coprime_of_dvd fun l hl hlQ hlm => ?_
  have : Fact l.Prime := ⟨hl⟩
  have := Fintype.ofFinite (G ⧸ S)
  rw [Nat.card_eq_fintype_card] at hlQ
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card l hlQ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h1 : ((l • x : G) : G ⧸ S) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, ← hy, addOrderOf_nsmul_eq_zero]
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff _).1 h1
  obtain ⟨d, hd⟩ := hlm
  have hx : x ∈ S := by
    refine ⟨n + 1, ?_⟩
    have e : m ^ (n + 1) = d * (m ^ n * l) := by
      rw [pow_succ]; nth_rewrite 2 [hd]; ring
    show (m ^ (n + 1)) • (x : P) = 0
    rw [e, mul_smul, mul_smul, ← AddSubgroup.coe_nsmul, hn, smul_zero]
  rw [(QuotientAddGroup.eq_zero_iff x).2 hx, addOrderOf_zero] at hy
  exact absurd hy (ne_of_lt hl.one_lt)

variable {k : Type v} [Field k]

private theorem bicharacter_nsmul_left (A G : AddSubgroup P) (ch : P → P → k)
    (h1 : ∀ M ∈ A, ∀ M' ∈ A, ∀ c ∈ G, ch (M + M') c = ch M c * ch M' c)
    (h0 : ∀ c ∈ G, ch 0 c = 1) {M : P} (hM : M ∈ A) {c : P} (hc : c ∈ G) (j : ℕ) :
    ch (j • M) c = ch M c ^ j := by
  induction j with
  | zero => rw [zero_nsmul, h0 c hc, pow_zero]
  | succ j ih => rw [succ_nsmul, h1 _ (AddSubgroup.nsmul_mem A hM j) _ hM _ hc, ih, pow_succ]

private theorem bicharacter_nsmul_right (A G : AddSubgroup P) (ch : P → P → k)
    (h2 : ∀ M ∈ A, ∀ c ∈ G, ∀ c' ∈ G, ch M (c + c') = ch M c * ch M c')
    (hz : ∀ M ∈ A, ch M 0 = 1) {M : P} (hM : M ∈ A) {c : P} (hc : c ∈ G) (j : ℕ) :
    ch M (j • c) = ch M c ^ j := by
  induction j with
  | zero => rw [zero_nsmul, hz M hM, pow_zero]
  | succ j ih => rw [succ_nsmul, h2 M hM _ (AddSubgroup.nsmul_mem G hc j) _ hc, ih, pow_succ]

private theorem bicharacter_mul_neg_right_eq_one (A G : AddSubgroup P) (ch : P → P → k)
    (h2 : ∀ M ∈ A, ∀ c ∈ G, ∀ c' ∈ G, ch M (c + c') = ch M c * ch M c')
    (hz : ∀ M ∈ A, ch M 0 = 1) {M : P} (hM : M ∈ A) {c : P} (hc : c ∈ G) :
    ch M c * ch M (-c) = 1 := by
  rw [← h2 M hM c hc (-c) (G.neg_mem hc), add_neg_cancel, hz M hM]

private theorem prod_bicharacter_eq_sum_right (A G : AddSubgroup P) (ch : P → P → k)
    (h2 : ∀ M ∈ A, ∀ c ∈ G, ∀ c' ∈ G, ch M (c + c') = ch M c * ch M c')
    (hz : ∀ M ∈ A, ch M 0 = 1) {M : P} (hM : M ∈ A) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → P) (hf : ∀ i, f i ∈ G) :
    ∏ i ∈ s, ch M (f i) = ch M (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, hz M hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      h2 M hM _ (hf j) _ (G.sum_mem fun i _ => hf i), ih]

private theorem bicharacter_eq_one_of_mem_primary_torsion (A G : AddSubgroup P) (T : Set P) (m N : ℕ) (ch : P → P → k)
    (hT : ∀ c, c ∈ T ↔ c ∈ G ∧ ∃ n : ℕ, (m ^ n) • c = 0) (hcop : Nat.Coprime N m)
    (hNA : ∀ M ∈ A, N • M = 0)
    (h1 : ∀ M ∈ A, ∀ M' ∈ A, ∀ c ∈ G, ch (M + M') c = ch M c * ch M' c)
    (h2 : ∀ M ∈ A, ∀ c ∈ G, ∀ c' ∈ G, ch M (c + c') = ch M c * ch M c')
    (h0 : ∀ c ∈ G, ch 0 c = 1) (hz : ∀ M ∈ A, ch M 0 = 1) {M : P} (hM : M ∈ A) {t : P}
    (ht : t ∈ T) : ch M t = 1 := by
  obtain ⟨htG, n, hn⟩ := (hT t).1 ht
  have e1 : ch M t ^ N = 1 := by
    rw [← bicharacter_nsmul_left A G ch h1 h0 hM htG N, hNA M hM, h0 t htG]
  have e2 : ch M t ^ (m ^ n) = 1 := by
    rw [← bicharacter_nsmul_right A G ch h2 hz hM htG, hn, hz M hM]
  have e3 := pow_gcd_eq_one.2 ⟨e1, e2⟩
  rwa [Nat.Coprime.gcd_eq_one (hcop.pow_right n), pow_one] at e3

private theorem sum_bicharacter_eq_zero_of_ne_one (A G : AddSubgroup P) (hA : (A : Set P).Finite)
    (ch : P → P → k) (h1 : ∀ M ∈ A, ∀ M' ∈ A, ∀ c ∈ G, ch (M + M') c = ch M c * ch M' c)
    {c : P} (hc : c ∈ G) {M0 : P} (hM0 : M0 ∈ A) (hne : ch M0 c ≠ 1) :
    ∑ M ∈ hA.toFinset, ch M c = 0 := by
  have key : ∑ M ∈ hA.toFinset, ch (M0 + M) c = ∑ M ∈ hA.toFinset, ch M c := by
    refine Finset.sum_nbij' (fun M => M0 + M) (fun M => -M0 + M) ?_ ?_ ?_ ?_ ?_
    · intro M hM
      simp only [Set.Finite.mem_toFinset, SetLike.mem_coe] at hM ⊢
      exact A.add_mem hM0 hM
    · intro M hM
      simp only [Set.Finite.mem_toFinset, SetLike.mem_coe] at hM ⊢
      exact A.add_mem (A.neg_mem hM0) hM
    · intro M _
      exact neg_add_cancel_left M0 M
    · intro M _
      exact add_neg_cancel_left M0 M
    · intro M _
      rfl
  have key2 : ∑ M ∈ hA.toFinset, ch (M0 + M) c = ch M0 c * ∑ M ∈ hA.toFinset, ch M c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    exact h1 M0 hM0 M (hA.mem_toFinset.1 hM) c hc
  rw [key] at key2
  have h3 : (1 - ch M0 c) * ∑ M ∈ hA.toFinset, ch M c = 0 := by
    rw [sub_mul, one_mul, ← key2, sub_self]
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h

private theorem card_cast_ne_zero_of_coprime_torsion (A : AddSubgroup P) (hA : (A : Set P).Finite) (p m N : ℕ)
    (hp : p.Prime) [CharP k p] (hpm : p ∣ m) (hcop : Nat.Coprime N m)
    (hNA : ∀ M ∈ A, N • M = 0) : (hA.toFinset.card : k) ≠ 0 := by
  have hc : Nat.card A = hA.toFinset.card := Nat.card_eq_card_finite_toFinset hA
  rw [Ne, CharP.cast_eq_zero_iff k p, ← hc]
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have : Finite A := hA.to_subtype
  have := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  have hNx : N • x = 0 := Subtype.ext (by simp [hNA x.1 x.2])
  have hpN : p ∣ N := by rw [← hx]; exact addOrderOf_dvd_of_nsmul_eq_zero hNx
  have h1 := Nat.dvd_gcd hpN hpm
  rw [hcop.gcd_eq_one] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

theorem TExSum_holds : CharacterOrthogonalitySum.{u, v} := by
  intro P k _ _ p m hp hchar hpm hm0 A G T W N ch hA hG hT hN hNA hWG h1 h2 h0 hz hnd E r a
    hE ha hEW hIW
  classical
  have hcop : Nat.Coprime N m := hN ▸ coprime_card_div_card_primary_torsion G hG T m hT
  have hW : W.Finite := hG.subset hWG
  have hT0 : (0 : P) ∈ T := (hT 0).2 ⟨G.zero_mem, 0, by simp⟩
  have hEW' : E ∈ W := by simpa using (hEW 0 hT0).2 rfl
  have hsG : ∀ t : Finset (Fin r), ∑ i ∈ t, -a i ∈ G :=
    fun t => G.sum_mem fun i _ => G.neg_mem (ha i)
  have hwG : ∀ w ∈ hW.toFinset, w ∈ G := fun w hw => hWG (hW.mem_toFinset.1 hw)
  have hzero : ∀ c ∈ G, c ∉ T → ∀ x : k, ∑ M ∈ hA.toFinset, x * ch M c = 0 := by
    intro c hc hcT x
    rw [← Finset.mul_sum]
    obtain ⟨M0, hM0, hne⟩ : ∃ M0 ∈ A, ch M0 c ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact hcT (hnd c hc hcon)
    rw [sum_bicharacter_eq_zero_of_ne_one A G hA ch h1 hc hM0 hne, mul_zero]
  have hΦ : ∀ M ∈ A, (∑ w ∈ hW.toFinset, ch M w) * ch M (-E) * ∏ i, (1 - ch M (-a i)) =
      ∑ t ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ w ∈ hW.toFinset,
        (-1) ^ t.card * ch M (w + -E + ∑ i ∈ t, -a i) := by
    intro M hM
    have hp1 : ∏ i, (1 - ch M (-a i)) = ∑ t ∈ (Finset.univ : Finset (Fin r)).powerset,
        (-1) ^ t.card * ch M (∑ i ∈ t, -a i) := by
      have e : ∀ i, (1 - ch M (-a i)) = (-ch M (-a i)) + 1 := fun i => by ring
      simp only [e]
      have := Finset.prod_add (fun i => -ch M (-a i)) (fun _ => (1 : k)) Finset.univ
      beta_reduce at this
      rw [this]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_neg,
        prod_bicharacter_eq_sum_right A G ch h2 hz hM t (fun i => -a i) (fun i => G.neg_mem (ha i))]
    rw [hp1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [h2 M hM _ (G.add_mem (hwG w hw) (G.neg_mem hE)) _ (hsG t),
      h2 M hM _ (hwG w hw) _ (G.neg_mem hE)]
    ring
  have hsum : ∑ M ∈ hA.toFinset,
      (∑ w ∈ hW.toFinset, ch M w) * ch M (-E) * ∏ i, (1 - ch M (-a i)) =
      (hA.toFinset.card : k) := by
    rw [Finset.sum_congr rfl fun M hM => hΦ M (hA.mem_toFinset.1 hM), Finset.sum_comm,
      Finset.sum_eq_single (∅ : Finset (Fin r))]
    · rw [Finset.sum_comm, Finset.sum_eq_single E]
      · rw [Finset.sum_congr rfl fun M hM => by
          rw [Finset.sum_empty, add_neg_cancel, add_zero, hz M (hA.mem_toFinset.1 hM),
            Finset.card_empty, pow_zero, one_mul]]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro w hw hne
        have hwW : w ∈ W := hW.mem_toFinset.1 hw
        refine hzero _ (G.add_mem (G.add_mem (hwG w hw) (G.neg_mem hE)) (hsG ∅)) ?_ _
        intro hcT
        have e : E + (w + -E + ∑ i ∈ (∅ : Finset (Fin r)), -a i) = w := by
          rw [Finset.sum_empty]; abel
        have h3 := (hEW _ hcT).1 (by rw [e]; exact hwW)
        rw [Finset.sum_empty, add_zero, add_neg_eq_zero] at h3
        exact hne h3
      · intro h
        exact absurd (hW.mem_toFinset.2 hEW') h
    · intro t _ ht
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hwW : w ∈ W := hW.mem_toFinset.1 hw
      refine hzero _ (G.add_mem (G.add_mem (hwG w hw) (G.neg_mem hE)) (hsG t)) ?_ _
      intro hcT
      apply hIW t (Finset.nonempty_iff_ne_empty.2 ht) _ hcT
      have e : E + ∑ i ∈ t, a i + (w + -E + ∑ i ∈ t, -a i) = w := by
        rw [Finset.sum_neg_distrib]; abel
      rw [e]
      exact hwW
    · intro h
      exact absurd (Finset.empty_mem_powerset _) h
  have : CharP k p := hchar
  have hne : ∑ M ∈ hA.toFinset,
      (∑ w ∈ hW.toFinset, ch M w) * ch M (-E) * ∏ i, (1 - ch M (-a i)) ≠ 0 := by
    rw [hsum]
    exact card_cast_ne_zero_of_coprime_torsion A hA p m N hp hpm hcop hNA
  obtain ⟨M, hMs, hMne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hM : M ∈ A := hA.mem_toFinset.1 hMs
  refine ⟨M, hM, ?_, ?_⟩
  · rw [finsum_mem_eq_finite_toFinset_sum _ hW]
    intro h
    apply hMne
    rw [h, zero_mul, zero_mul]
  · intro i hi
    apply hMne
    have e : ch M (-a i) = 1 := by
      have := bicharacter_mul_neg_right_eq_one A G ch h2 hz hM (ha i)
      rwa [hi, one_mul] at this
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e, sub_self]), mul_zero]

end OrthogonalitySumLemmas

end O
end PadicSections
