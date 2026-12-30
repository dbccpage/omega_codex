import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Polynomial Finset ProPGrothendieck.CurveTowers.U.V

variable {K : Type} [Field K]

theorem mem_liftsRing_subtype_iff_coeff_mem (E : Subfield K) (P : K[X]) : P ∈ liftsRing E.subtype ↔ ∀ m, P.coeff m ∈ E := by
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  refine forall_congr' fun m => ⟨?_, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rintro ⟨a, ha⟩
  exact ha ▸ a.2

theorem C_mem_liftsRing_subtype (E : Subfield K) {a : K} (h : a ∈ E) : C a ∈ liftsRing E.subtype :=
  ⟨C ⟨a, h⟩, by simp⟩

theorem X_mem_liftsRing_subtype (E : Subfield K) : (X : K[X]) ∈ liftsRing E.subtype := ⟨X, by simp⟩

theorem cubic_toPoly_mem_liftsRing (E : Subfield K) (f : Cubic K) (ha : f.a = 1) (hb : f.b ∈ E) (hc : f.c ∈ E) (hd : f.d ∈ E) :
    f.toPoly ∈ liftsRing E.subtype := by
  have h1 : f.a ∈ E := ha ▸ E.one_mem
  unfold Cubic.toPoly
  exact add_mem (add_mem (add_mem (mul_mem (C_mem_liftsRing_subtype E h1) (pow_mem (X_mem_liftsRing_subtype E) _)) (mul_mem (C_mem_liftsRing_subtype E hb) (pow_mem (X_mem_liftsRing_subtype E) _)))
    (mul_mem (C_mem_liftsRing_subtype E hc) (X_mem_liftsRing_subtype E))) (C_mem_liftsRing_subtype E hd)

theorem eq_zero_of_eval_add_eval_mul_eq_zero (F : Subfield K) (g : K[X]) (hg : g ∈ liftsRing F.subtype) (h3 : g.natDegree = 3) {x y : K}
    (hy : y ^ 2 = g.eval x) (hx : Transcendental F x) (P Q : K[X]) (hP : P ∈ liftsRing F.subtype)
    (hQ : Q ∈ liftsRing F.subtype) (h : P.eval x + Q.eval x * y = 0) : P = 0 ∧ Q = 0 := by
  obtain ⟨R, hR⟩ : P ^ 2 - Q ^ 2 * g ∈ liftsRing F.subtype := sub_mem (pow_mem hP _) (mul_mem (pow_mem hQ _) hg)
  have hR' : R.map F.subtype = P ^ 2 - Q ^ 2 * g := hR
  have h0 : aeval x R = 0 := by
    have : aeval x R = (R.map F.subtype).eval x := by rw [eval_map, aeval_def]; rfl
    rw [this, hR']
    simp only [eval_sub, eval_pow, eval_mul, ← hy]
    linear_combination (P.eval x - Q.eval x * y) * h
  have hR0 : R = 0 := by
    by_contra hne
    exact hx ⟨R, hne, h0⟩
  have he : P ^ 2 = Q ^ 2 * g := by rw [← sub_eq_zero, ← hR', hR0, Polynomial.map_zero]
  have hg0 : g ≠ 0 := by rintro rfl; simp at h3
  have hQ0 : Q = 0 := by
    by_contra hne
    have := congrArg natDegree he
    rw [natDegree_mul (pow_ne_zero _ hne) hg0, natDegree_pow, natDegree_pow, h3] at this
    omega
  subst hQ0
  exact ⟨by simpa using he, rfl⟩

theorem exists_eval_add_eval_mul_of_mem_closure (E : Subfield K) (g : K[X]) (hg : g ∈ liftsRing E.subtype) {x y : K} (hy : y ^ 2 = g.eval x) {a : K}
    (ha : a ∈ Subring.closure ((E : Set K) ∪ {x, y})) :
    ∃ P ∈ liftsRing E.subtype, ∃ Q ∈ liftsRing E.subtype, a = P.eval x + Q.eval x * y := by
  induction ha using Subring.closure_induction with
  | mem a h =>
    rcases h with h | rfl | rfl
    · exact ⟨C a, C_mem_liftsRing_subtype E h, 0, zero_mem _, by simp⟩
    · exact ⟨X, X_mem_liftsRing_subtype E, 0, zero_mem _, by simp⟩
    · exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  | add a b _ _ h1 h2 =>
    obtain ⟨P, hP, Q, hQ, rfl⟩ := h1
    obtain ⟨P', hP', Q', hQ', rfl⟩ := h2
    exact ⟨P + P', add_mem hP hP', Q + Q', add_mem hQ hQ', by simp only [eval_add]; ring⟩
  | neg a _ h1 =>
    obtain ⟨P, hP, Q, hQ, rfl⟩ := h1
    exact ⟨-P, neg_mem hP, -Q, neg_mem hQ, by simp only [eval_neg]; ring⟩
  | mul a b _ _ h1 h2 =>
    obtain ⟨P, hP, Q, hQ, rfl⟩ := h1
    obtain ⟨P', hP', Q', hQ', rfl⟩ := h2
    refine ⟨P * P' + Q * Q' * g, add_mem (mul_mem hP hP') (mul_mem (mul_mem hQ hQ') hg), P * Q' + P' * Q,
      add_mem (mul_mem hP hQ') (mul_mem hP' hQ), ?_⟩
    simp only [eval_add, eval_mul, ← hy]; ring

theorem exists_denominator_of_mem_subfield_closure (s : Set K) {a : K} (ha : a ∈ Subfield.closure s) :
    ∃ d ∈ Subring.closure s, d ≠ 0 ∧ d * a ∈ Subring.closure s := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 ha
  by_cases h : z = 0
  · exact ⟨1, one_mem _, one_ne_zero, by simp [h]⟩
  · exact ⟨z, hz, h, by rwa [mul_div_cancel₀ _ h]⟩

theorem cubic_first_statement_holds : NormedFieldAuxiliaryLemma := by
  intro K _ E F f x y n a u hEF hOn hb hc hd hx hu hau hs i
  classical
  obtain ⟨ha, -, hy⟩ := hOn
  have hg := cubic_toPoly_mem_liftsRing E f ha hb hc hd
  have hle : ∀ P ∈ liftsRing E.subtype, P ∈ liftsRing F.subtype := fun P hP =>
    (mem_liftsRing_subtype_iff_coeff_mem F P).2 fun m => hEF ((mem_liftsRing_subtype_iff_coeff_mem E P).1 hP m)
  have h3 : f.toPoly.natDegree = 3 := Cubic.natDegree_of_a_ne_zero (by rw [ha]; exact one_ne_zero)
  choose d hd1 hd2 hd3 using fun j => exists_denominator_of_mem_subfield_closure _ (hau j).2
  obtain ⟨e, he1, he2, he3⟩ := exists_denominator_of_mem_subfield_closure _ hs
  set D := e * ∏ j, d j with hD
  have hD0 : D ≠ 0 := mul_ne_zero he2 (prod_ne_zero_iff.2 fun j _ => hd2 j)
  have h1 : ∀ j, D * u j ∈ Subring.closure ((E : Set K) ∪ {x, y}) := fun j => by
    have : D * u j = e * (∏ k ∈ univ.erase j, d k) * (d j * u j) := by
      rw [hD, ← mul_prod_erase univ d (mem_univ j)]; ring
    rw [this]
    exact mul_mem (mul_mem he1 (prod_mem fun k _ => hd1 k)) (hd3 j)
  have h2 : D * ∑ j, a j * u j ∈ Subring.closure ((E : Set K) ∪ {x, y}) := by
    have : D * ∑ j, a j * u j = (∏ k, d k) * (e * ∑ j, a j * u j) := by rw [hD]; ring
    rw [this]
    exact mul_mem (prod_mem fun k _ => hd1 k) he3
  choose P hP Q hQ hPQ using fun j => exists_eval_add_eval_mul_of_mem_closure E _ hg hy (h1 j)
  obtain ⟨P', hP', Q', hQ', hPQ'⟩ := exists_eval_add_eval_mul_of_mem_closure E _ hg hy h2
  obtain ⟨k1, k2⟩ := eq_zero_of_eval_add_eval_mul_eq_zero F _ (hle _ hg) h3 hy hx (∑ j, C (a j) * P j - P') (∑ j, C (a j) * Q j - Q')
    (sub_mem (sum_mem fun j _ => mul_mem (C_mem_liftsRing_subtype F (hau j).1) (hle _ (hP j))) (hle _ hP'))
    (sub_mem (sum_mem fun j _ => mul_mem (C_mem_liftsRing_subtype F (hau j).1) (hle _ (hQ j))) (hle _ hQ')) (by
      have : ∑ j, a j * (D * u j) = D * ∑ j, a j * u j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      simp only [hPQ, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul] at this
      simp only [eval_sub, eval_finsetSum, eval_mul, eval_C]
      linear_combination this + hPQ')
  by_contra hi
  have hi' : a i ∉ Submodule.span E ({1} : Set K) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    apply hi
    rw [← hc, Subfield.smul_def, smul_eq_mul, mul_one]
    exact c.2
  obtain ⟨φ, hφ, hk⟩ := Submodule.exists_le_ker_of_notMem hi'
  have hφE : ∀ c ∈ E, ∀ t : K, ((φ (t * c) : E) : K) = φ t * c := fun c hc t => by
    have : t * c = (⟨c, hc⟩ : E) • t := by rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    rw [this, map_smul, smul_eq_mul, mul_comm]; rfl
  have hφ1 : φ 1 = 0 := hk (Submodule.mem_span_singleton_self _)
  have key : ∀ (S : Fin n → K[X]) (S' : K[X]), (∀ j, S j ∈ liftsRing E.subtype) → S' ∈ liftsRing E.subtype →
      ∑ j, C (a j) * S j - S' = 0 → ∑ j, (φ (a j) : K) * (S j).eval x = 0 := by
    intro S S' hS hS' h
    have : ∑ j, C (φ (a j) : K) * S j = 0 := by
      ext m
      have h' := congrArg (fun T : K[X] => ((φ (T.coeff m) : E) : K)) (sub_eq_zero.1 h)
      have h'' := hφE _ ((mem_liftsRing_subtype_iff_coeff_mem E _).1 hS' m) 1
      rw [one_mul, hφ1] at h''
      simp only [finsetSum_coeff, coeff_C_mul, map_sum, h''] at h'
      rw [AddSubmonoidClass.coe_finsetSum] at h'
      simp only [finsetSum_coeff, coeff_C_mul, coeff_zero]
      rw [← sum_congr rfl fun j _ => hφE _ ((mem_liftsRing_subtype_iff_coeff_mem E _).1 (hS j) m) (a j), h']
      simp
    simpa [eval_finsetSum] using congrArg (eval x) this
  have q1 := key P P' hP hP' k1
  have q2 := key Q Q' hQ hQ' k2
  have q : ∑ j, (⟨φ (a j), hEF (φ (a j)).2⟩ : F) • u j = 0 := by
    apply mul_left_cancel₀ hD0
    have : D * ∑ j, (⟨φ (a j), hEF (φ (a j)).2⟩ : F) • u j = ∑ j, (φ (a j) : K) * (D * u j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [Subfield.smul_def, smul_eq_mul]; ring
    rw [this]
    simp only [hPQ, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, q1, q2]
    simp
  have := Fintype.linearIndependent_iff.1 hu _ q i
  have h' : ((φ (a i) : E) : K) = 0 := congrArg (fun t : F => (t : K)) this
  exact hφ (Subtype.ext h')

end ProPGrothendieck.CurveTowers.U
