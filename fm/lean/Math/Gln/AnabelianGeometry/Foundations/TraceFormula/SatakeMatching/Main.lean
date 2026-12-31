import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
import Gln.AnabelianGeometry.Foundations.TraceFormula.SatakeMatching.NonProportionality
import Gln.AnabelianGeometry.Foundations.TraceFormula.SatakeMatching.Descent
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ConjugateBounds
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
private theorem root {F : Type} [Field F] (x : F) (h : IsOfFinOrder x) (e : ℕ) (he : e.Prime) (hl : orderOf x < e) : ∃ r < orderOf x, (x ^ r) ^ e = x := by
  obtain ⟨r, hr⟩ := exists_pow_eq_self_of_coprime (x := x) (Nat.coprime_of_lt_prime h.orderOf_pos.ne' hl he)
  exact ⟨r % orderOf x, Nat.mod_lt _ h.orderOf_pos, by rw [pow_mod_orderOf, ← pow_mul, mul_comm, pow_mul, hr]⟩
theorem j4s_holds : J4s := by
  rintro ⟨-, -, -, -, -, -, -, rt, cl, -⟩ ⟨-, av, mg, -⟩ bg bc co mo l _ ka K _ _ _ C _ S j sq ok lp hs k A sc
  have := isAlgebraic_rat_Qb
  obtain ⟨S₁, N, M, n₀, R, κ, γ, o, m, s1, f1, ls, hκ, hm⟩ := mo l ka K C S j sq ok lp hs k A sc
  have ok1 := admissible_of_subset_of_finite ok s1 f1
  obtain ⟨S₂, e₀, s2, f2, hb⟩ := bg l ka K C S₁ j N 2 4 R ok1 lp ls
  obtain ⟨φ, v, v1, v2, v3, ⟨Nn, g1, g2, g3⟩, v5⟩ := sc
  have hA := ((co l ka K C S j sq ok lp hs (k + 1) A).1 ⟨by omega, φ, Nn, g1, g2, g3⟩).2.2
  obtain ⟨e₁, hc⟩ := bc l ka K C S₂ j sq (admissible_of_subset_of_finite ok1 s2 f2) lp hs k A ⟨φ, v, s2 (s1 v1), v2, v3, ⟨Nn, g1, g2, fun V hV => g3 V fun a => hV (s2 (s1 a))⟩, v5⟩
  let io : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ)
  have κ0 : ∀ i, κ i ≠ 0 := fun i e => by simpa [e] using (hκ i).2 io
  have step : ∀ e, e.Prime → e₀ + e₁ + ∑ i, (R i).c + ∑ s, orderOf (κ s) < e → ∃ q : Fin N × Σ s : Fin M, Fin (orderOf (κ s)), (R q.1).c = 1 ∧
      ∃ t₁, ∀ t, t₁ ≤ t → ∀ x ∈ RationalChartPoints C S₁ (e * t), A.av C (e * t) x = j (κ q.2.1 ^ q.2.2.1 * γ q.2.1) ^ (e * t) * (R q.1).tr (e * t) x := by
    intro e he hl
    obtain ⟨ta, tv, N', om, ka', D, be, -, hom, hta, hD, hsum, hrel⟩ := hb e he (by omega)
    have ep := he.pos
    have hD2 : ∀ i, 2 ≤ D i := fun i => by have := hD i; omega
    have fin := fun t (ht : n₀ + 1 ≤ t) => ((av l ka K C S₂ j sq (admissible_of_subset_of_finite ok1 s2 f2) lp hs).1 (e * t) (by nlinarith)).1
    have E : ∀ r t, n₀ + 1 ≤ t → ∑ᶠ z ∈ RationalChartPoints C S₂ (e * t), A.av C (e * t) z * (ta r).tr (e * t) z =
        -j (κ (m (e * t)) * (γ (m (e * t)) ^ e) ^ t * ∑ a, ((ka' (o (e * t)) : Qb) * be (om (o (e * t))) r a) ^ t) := by
      intro r t ht
      obtain ⟨a1, a2⟩ := hm (e * t) (by nlinarith)
      have := hsum (o (e * t)) r (e * t) (by nlinarith) (dvd_mul_right _ _) a1
      rw [Nat.mul_div_cancel_left _ ep, finsum_mem_eq_finite_toFinset_sum _ (fin t ht)] at this
      rw [map_mul, map_sum, ← mul_neg, ← this, finsum_mem_eq_finite_toFinset_sum _ (fin t ht), Finset.mul_sum, ← pow_mul]
      exact Finset.sum_congr rfl fun z hz => by rw [a2 z (XQ_antitone s2 ((fin t ht).mem_toFinset.1 hz)), mul_assoc]
    choose B B' hB HB using fun r => hc e he (by omega) (ta r) (hta r).1 (hta r).2.1 (hta r).2.2.1
    obtain ⟨r, hr⟩ : ∃ r, B' r = 0 := by
      by_contra! hne
      choose c hc' using fun r => ((hB r).resolve_left (hne r)).2
      have rel := eq_or_eq_of_isOfFinOrder_ratio (fun p : (i : Fin N') × Fin 2 × Fin (D i) => be p.1 p.2.1 p.2.2) fun u h1 h2 => by
        have := hrel (fun i r a => u ⟨i, r, a⟩) (by simpa only [Fintype.sum_sigma, Fintype.sum_prod_type, Nat.cast_ofNat] using h1)
          fun z => h2 (funext fun p => congrFun (congrFun (congrFun z p.1) p.2.1) p.2.2)
        simpa only [Fintype.prod_sigma, Fintype.prod_prod_type] using this
      have E' : ∀ t, n₀ + 1 ≤ t → ∃ w, ∀ r, ∑ a, j (be (om (o (e * t))) r a) ^ t = w * c r ^ t := by
        intro t ht
        refine ⟨-((fin t ht).toFinset.card : PadicAlgCl l) / j (κ (m (e * t)) * (γ (m (e * t)) ^ e) ^ t * (ka' (o (e * t)) : Qb) ^ t), fun r => ?_⟩
        have := E r t ht
        rw [finsum_mem_eq_finite_toFinset_sum _ (fin t ht), Finset.sum_congr rfl fun z hz => hc' r (e * t) (by nlinarith) (dvd_mul_right _ _) z ((fin t ht).mem_toFinset.1 hz),
          Nat.mul_div_cancel_left _ ep, Finset.sum_const, nsmul_eq_mul] at this
        rw [div_mul_eq_mul_div, eq_div_iff (by simp [κ0, (hκ _).1]), neg_mul, this]
        simp only [mul_pow, ← Finset.mul_sum, map_mul, map_sum, map_pow]
        ring
      have ex := powerSums_not_proportional j D hD2 (fun i => be i 0) (fun i => be i 1) fun i a b c d h => by
        simpa using rel ⟨i, 0, a⟩ ⟨i, 0, b⟩ ⟨i, 1, d⟩ ⟨i, 1, c⟩ h
      have ex' := powerSums_not_proportional j D hD2 (fun i => be i 1) (fun i => be i 0) fun i a b c d h => by
        simpa using rel ⟨i, 1, a⟩ ⟨i, 1, b⟩ ⟨i, 0, d⟩ ⟨i, 0, c⟩ h
      by_cases c1 : c 1 = 0
      · refine ex' 1 0 one_ne_zero (fun t => om (o (e * t))) (n₀ + 1) fun t ht => ?_
        obtain ⟨w, hw⟩ := E' t ht
        rw [hw 1, c1, zero_pow (by omega)]; simp
      · refine ex (c 1) (c 0) c1 (fun t => om (o (e * t))) (n₀ + 1) fun t ht => ?_
        obtain ⟨w, hw⟩ := E' t ht
        rw [hw 0, hw 1]; ring
    have E2 := fun t (ht : n₀ + 1 ≤ t) => (E r t ht).symm.trans (HB r (e * t) (by nlinarith) (dvd_mul_right _ _))
    simp only [hr, Nat.mul_div_cancel_left _ ep, psm, Multiset.map_zero, Multiset.sum_zero, zero_sub, neg_inj] at E2
    obtain ⟨B₀, h0⟩ := exists_eq_map_of_powerSums_mem_range j (B r) (n₀ + 1) fun t ht => ⟨_, E2 t ht⟩
    obtain ⟨i, s, t₁, c1, fo, H⟩ := exists_eventually_constant_index cl io D (fun i => be i r) B₀ κ (fun s => γ s ^ e) ka' om (fun i => (R i).c) e (fun t => o (e * t)) (fun t => m (e * t)) (n₀ + 1) hD2
      (fun i => ⟨(hκ i).2 io, pow_ne_zero _ (hκ i).1⟩) (fun u h1 h2 => by
        have := hrel (fun i r' a => if r' = r then u i a else 0) (by simpa [apply_ite abs] using h1)
          fun z => h2 (funext₂ fun i a => by simpa using congrFun (congrFun (congrFun z i) r) a)
        simpa using this)
      (fun i => ⟨(R i).hc, (Nat.coprime_of_lt_prime (by have := (R i).hc; omega) (by
        have := Finset.single_le_sum (f := fun i => (R i).c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega) he).symm⟩) hom
      fun t ht => ⟨(hm (e * t) (by nlinarith)).1, j.injective (by rw [E2 t ht, h0, map_multiset_sum]; simp [Multiset.map_map])⟩
    obtain ⟨a, ha, hx⟩ := root (κ s) fo e he (by
      have := Finset.single_le_sum (f := fun i => orderOf (κ i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s); omega)
    refine ⟨⟨i, s, a, ha⟩, c1, t₁ + n₀, fun t ht x hx' => ?_⟩
    obtain ⟨b1, b2⟩ := H t (by omega)
    rw [(hm (e * t) (by nlinarith)).2 x hx', b1, pow_mul, b2, ← map_pow, pow_mul, mul_pow _ _ e, hx]
  obtain ⟨q, hq⟩ : ∃ q : Fin N × Σ s : Fin M, Fin (orderOf (κ s)), {e : ℕ | e.Prime ∧ (R q.1).c = 1 ∧
      ∃ t₁, ∀ t, t₁ ≤ t → ∀ x ∈ RationalChartPoints C S₁ (e * t), A.av C (e * t) x = j (κ q.2.1 ^ q.2.2.1 * γ q.2.1) ^ (e * t) * (R q.1).tr (e * t) x}.Infinite := by
    by_contra! hf
    obtain ⟨b, hb⟩ := (Set.finite_iUnion hf).bddAbove
    obtain ⟨e, h1, he⟩ := Nat.exists_infinite_primes (e₀ + e₁ + ∑ i, (R i).c + ∑ s, orderOf (κ s) + b + 1)
    obtain ⟨q, hq⟩ := step e he (by omega)
    have := hb (Set.mem_iUnion.2 ⟨q, he, hq⟩)
    omega
  obtain ⟨R', h1, h2⟩ := exists_system_satake_eq_of_infinite_trace_eq rt ok1 (av l ka K C S₁ j sq ok1 lp hs) (mg l ka K C S₁ j sq ok1 lp hs) A (fun V hV => hA V fun a => hV (s1 a)) (R q.1)
    hq.nonempty.choose_spec.2.1 (ls.1 _).1.1 _ (by simp [κ0, (hκ _).1]) (hq.mono fun e he => ⟨he.1, he.2.2⟩)
  exact ⟨S₁, R', f1, by simp, h1, h2⟩
end PadicSections.G.FunctionFieldLanglands
