import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.BoundedPoleOrder

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Polynomial
variable {p : ℕ} [Fact p.Prime]
theorem a2_eq {g : Rb p} (g0 : g ≠ 0) {E : QuadraticArtinSchreierPoint p →₀ ℤ} (e : 0 ≤ E) (m : g ∈ mE E) (d : a1_d g ≤ E.degree) : E ∈ PrincipalDivisors₃ p := by
  have := a0_fin g0 (Ideal.mem_span_singleton_self g)
  refine AddSubgroup.subset_closure ⟨e, g, (((Ideal.span_singleton_le_iff_mem _).2 m).eq_or_lt.resolve_right fun l => ?_).symm⟩
  have := a0_lt (k := PrimeFieldAlgClosure p) l
  have := a1_deg E e
  have := a1_df g0
  omega
theorem a2_two (p2 : p ≠ 2) : (2 : PrimeFieldAlgClosure p) ≠ 0 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff (PrimeFieldAlgClosure p) p 2).1 h))
theorem a2_inj (p2 : p ≠ 2) {x y : QuadraticArtinSchreierPoint p} (s : x.1.1 ≠ 0) (h : ((Finsupp.single y 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p) = (Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ)) : y.1.2 = x.1.2 := by
  classical
  let t : QuadraticArtinSchreierPoint p := ⟨(-x.1.1, x.1.2), x.2.trans (neg_sq _).symm⟩
  have n (x : QuadraticArtinSchreierPoint p) : 0 ≤ Finsupp.single x (1 : ℤ) := Finsupp.single_nonneg.2 zero_le_one
  have dg (x : QuadraticArtinSchreierPoint p) : Finsupp.degree (Finsupp.single x (1 : ℤ) + Finsupp.single t 1) = 2 := by rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; rfl
  have eu (x : QuadraticArtinSchreierPoint p) (u : (PrimeFieldAlgClosure p)[X]) : a2_ev x (aeval a1_Y u) = u.eval x.1.2 := by rw [← aeval_algHom_apply, evalAtPoint_second_coordinate, coe_aeval_eq_eval]
  have ne : x ≠ t := fun e => s (by
    have : x.1.1 = -x.1.1 := congrArg (·.1.1) e
    exact (mul_eq_zero.1 (show 2 * x.1.1 = 0 by linear_combination this)).resolve_left (a2_two p2))
  obtain ⟨g0, d⟩ := poleOrder_aeval (X - C x.1.2) (X_sub_C_ne_zero _)
  have a := a2_eq g0 (add_nonneg (n x) (n t)) (by
    rw [a1_s x (n t), a1_one, Ideal.mul_eq_inf_of_isCoprime (a0_co ne)]
    exact ⟨a2_m.2 (by rw [eu]; simp), a2_m.2 (by rw [eu]; simp [t])⟩) (by rw [d, dg, natDegree_X_sub_C]; rfl)
  obtain ⟨g, g1, q⟩ := exists_divisorIdeal_eq_span_of_principal (add_nonneg (n y) (n t)) ((QuotientAddGroup.eq_zero_iff _).1 (by
    rw [QuotientAddGroup.mk_add, h]; exact (QuotientAddGroup.eq_zero_iff _).2 a))
  have d := a1_deg _ (add_nonneg (n y) (n t))
  rw [q, a1_df g1, dg] at d
  have m := q.ge (Ideal.mem_span_singleton_self g)
  rw [a1_s y (n t), a1_one] at m
  obtain ⟨u, v, rfl⟩ := exists_eq_aeval_add_aeval_mul₂ g
  obtain ⟨du, dv⟩ := (poleOrder_aeval_add_le_iff p2 u v 2).1 (by omega)
  obtain rfl : v = 0 := by_contra fun z => by
    have := (Fact.out : p.Prime).two_le
    rw [degree_eq_natDegree z] at dv
    norm_cast at dv; omega
  rw [map_zero, zero_mul, add_zero] at m g1
  have u0 : u ≠ 0 := fun z => g1 (by rw [z, map_zero])
  rw [degree_eq_natDegree u0] at du
  norm_cast at du
  by_contra z
  have := card_le_degree_of_subset_roots (p := u) (Z := {y.1.2, x.1.2}) fun c hc => (mem_roots u0).2 (by
    rcases Finset.mem_insert.1 (Finset.mem_def.2 hc) with rfl | hc
    · exact (eu y u).symm.trans (a2_m.1 (Ideal.mul_le_left m))
    · rw [Finset.mem_singleton.1 hc]; exact (eu t u).symm.trans (a2_m.1 (Ideal.mul_le_right m)))
  rw [Finset.card_pair z] at this
  omega
theorem a2_F (p2 : p ≠ 2) {m : ℕ} (hm : 2 * m = p + 1) {x y : QuadraticArtinSchreierPoint p} (s : x.1.1 ≠ 0) (h : y.1 = ((-1) ^ m * (x.1.1 ^ p) ^ p, (x.1.2 ^ p) ^ p)) : Finsupp.single x (p : ℤ) + Finsupp.single y 1 ∈ PrincipalDivisors₃ p := by
  have := charP_coordinateRing (p := p)
  have n1 : 0 ≤ Finsupp.single x (p : ℤ) := Finsupp.single_nonneg.2 (by positivity)
  have n2 : 0 ≤ Finsupp.single y (1 : ℤ) := Finsupp.single_nonneg.2 zero_le_one
  have x2 := x.2
  have y1 : y.1.1 = _ := congrArg Prod.fst h
  have y2 : y.1.2 = _ := congrArg Prod.snd h
  generalize hs : x.1.1 = a at *
  generalize hc : x.1.2 = c at *
  have e2 : ((-1 : PrimeFieldAlgClosure p) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have r : (c ^ p) ^ p - c ^ p = (a ^ p) ^ 2 := by rw [← sub_pow_char, x2, pow_right_comm]
  let ι := algebraMap (PrimeFieldAlgClosure p) (Rb p)
  let g' : Rb p := (a1_Y - ι (c ^ p)) ^ m + ι ((-1) ^ m * a ^ p) * a1_S
  have co (t : QuadraticArtinSchreierPoint p) (h : a2_ev t g' ≠ 0) : IsCoprime (Ideal.span {g'}) (a0_m t) :=
    Ideal.isCoprime_iff_sup_eq.2 (Ideal.eq_top_of_isUnit_mem _ (sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self g')) (Ideal.mem_sup_right (a1_c t g'))) (by
      rw [sub_sub_cancel]; exact h.isUnit.map ι))
  have ev (t : QuadraticArtinSchreierPoint p) : a2_ev t g' = (t.1.2 - c ^ p) ^ m + (-1) ^ m * a ^ p * t.1.1 := by
    simp only [g', ι, map_add (a2_ev t), map_mul (a2_ev t), map_pow (a2_ev t), map_sub (a2_ev t), AlgHom.commutes, evalAtPoint_first_coordinate, evalAtPoint_second_coordinate]; rfl
  have m0 : (-1 : PrimeFieldAlgClosure p) ^ m ≠ 0 := by simp
  have c1 := co x (by
    rw [ev, hs, hc, ← neg_sub, x2, neg_pow, ← pow_mul, hm, pow_succ a, ← mul_assoc, ← two_mul]
    exact mul_ne_zero (a2_two p2) (mul_ne_zero (mul_ne_zero m0 (pow_ne_zero _ s)) s))
  have c2 := co y (by
    rw [ev, y1, y2, r, ← pow_mul, hm, mul_mul_mul_comm, ← sq, e2, one_mul, ← pow_succ', ← two_mul]
    exact mul_ne_zero (a2_two p2) (pow_ne_zero _ (pow_ne_zero _ s)))
  obtain ⟨i, hi, j, hj, ij⟩ := Ideal.isCoprime_iff_exists.1 ((c1.pow_right (n := p)).mul_right c2)
  obtain ⟨i, rfl⟩ := Ideal.mem_span_singleton'.1 hi
  have u0 : (X - C (c ^ p)) ^ m ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  refine a2_eq (poleOrder_aeval_add_aeval_mul p2 _ (C (-((-1) ^ m * a ^ p))) (Or.inl u0)).1 (add_nonneg n1 n2) ?_ ?_
  · have q : ((a1_Y - ι (c ^ p)) ^ m - ι ((-1) ^ m * a ^ p) * a1_S) * g' = (a1_Y - ι c) ^ p * (a1_Y - ι ((c ^ p) ^ p)) := by
      have k : ((a1_Y - ι (c ^ p)) ^ m) ^ 2 = (a1_Y ^ p - ι ((c ^ p) ^ p)) * (a1_Y - ι (c ^ p)) := by
        rw [← pow_mul, mul_comm m, hm, pow_succ (a1_Y - _), sub_pow_char a1_Y, ← map_pow ι]
      have l : ι ((-1) ^ m * a ^ p) ^ 2 = ι ((c ^ p) ^ p) - ι (c ^ p) := by rw [← map_pow ι, mul_pow, e2, one_mul, ← r, map_sub]
      rw [sub_pow_char a1_Y (ι c), ← map_pow ι c]
      linear_combination k - a1_S ^ 2 * l - (ι ((c ^ p) ^ p) - ι (c ^ p)) * a1_r (p := p)
    rw [a1_add n1 n2, divisorIdeal_single, a1_one, map_pow (aeval _), map_sub, aeval_X, aeval_C, aeval_C, map_neg, neg_mul, ← sub_eq_add_neg, ← mul_one (_ - _ : Rb p), ← ij, mul_add, mul_left_comm, q]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow (a2_m.2 (by rw [map_sub, evalAtPoint_second_coordinate, hc]; simp [ι])) p) (a2_m.2 (by rw [map_sub, evalAtPoint_second_coordinate, y2, AlgHom.commutes]; simp)))) (Ideal.mul_mem_left _ _ hj)
  · rw [map_add Finsupp.degree, Finsupp.degree_single, Finsupp.degree_single]
    norm_cast
    refine (poleOrder_aeval_add_le_iff p2 _ _ _).2 ⟨?_, (add_le_add (add_le_add degree_C_le degree_C_le) le_rfl).trans (by norm_cast; omega)⟩
    rw [degree_eq_natDegree u0, natDegree_pow, natDegree_X_sub_C]
    norm_cast; omega
theorem exists_frobenius_iterate_class_eq_pow_smul (p2 : p ≠ 2) (n : ℕ) (x : QuadraticArtinSchreierPoint p) (s : x.1.1 ≠ 0) : ∃ y : QuadraticArtinSchreierPoint p, y.1 = (x.1.1 ^ p ^ (4 * n), x.1.2 ^ p ^ (4 * n)) ∧ ((Finsupp.single y 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p) = p ^ (2 * n) • ((Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p) := by
  have od := (Fact.out : p.Prime).odd_of_ne_two p2
  obtain ⟨m, hm⟩ := od.add_one.two_dvd
  have e2 : (-1 : PrimeFieldAlgClosure p) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  have st (x : QuadraticArtinSchreierPoint p) (s : x.1.1 ≠ 0) : ∃ y : QuadraticArtinSchreierPoint p, y.1 = ((-1) ^ m * (x.1.1 ^ p) ^ p, (x.1.2 ^ p) ^ p) ∧ ((Finsupp.single y 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p) = -(p • ((Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p)) := by
    refine ⟨⟨(_, _), ?_⟩, rfl, eq_neg_of_add_eq_zero_right ((QuotientAddGroup.eq_zero_iff (p • _ + _)).2 ?_)⟩
    · rw [← sub_pow_char, ← sub_pow_char, x.2, mul_pow, sq, sq, e2]; ring
    · rw [Finsupp.smul_single, nsmul_eq_mul, mul_one]; exact a2_F p2 hm.symm s rfl
  induction n with
  | zero => exact ⟨x, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨y, a, b⟩ := ih
    obtain ⟨z, c, d⟩ := st y (by rw [a]; exact pow_ne_zero _ s)
    obtain ⟨w, e, f⟩ := st z (by rw [c, a]; simp [s])
    refine ⟨w, ?_, by rw [f, d, b, smul_neg, neg_neg, smul_smul, smul_smul]; congr 1; ring⟩
    have : ((-1 : PrimeFieldAlgClosure p) ^ m) ^ p = (-1) ^ m := by rw [pow_right_comm, od.neg_one_pow]
    rw [e, c, a]
    simp only [mul_pow, this, ← mul_assoc, e2, one_mul, ← pow_mul]
    congr 2
theorem a2_pts (p2 : p ≠ 2) {d : ℕ} (d0 : d ≠ 0) (pd : p ∣ d) : (∃ x : QuadraticArtinSchreierPoint p, x.1.1 ≠ 0 ∧ x.1.2 ^ p ^ d ≠ x.1.2) ∧ ∃ T : Finset (QuadraticArtinSchreierPoint p), p ^ d ≤ 2 * (T.card * p) ∧ ∀ x ∈ T, x.1.1 ≠ 0 ∧ (x.1.1 ^ p ^ d, x.1.2 ^ p ^ d) = x.1 := by
  classical
  have hp : p.Prime := Fact.out
  let tr : PrimeFieldAlgClosure p →+ PrimeFieldAlgClosure p := ∑ i ∈ Finset.range d, (iterateFrobenius (PrimeFieldAlgClosure p) p i).toAddMonoidHom
  have te a : tr a = ∑ i ∈ Finset.range d, a ^ p ^ i := by simp [tr, iterateFrobenius_def]
  have tp a : tr (a ^ p) = tr a ^ p := by rw [te, te, sum_pow_char]; exact Finset.sum_congr rfl fun i _ => pow_right_comm _ _ _
  have tl a : tr (a ^ p - a) = a ^ p ^ d - a := by
    rw [te, Finset.sum_congr rfl fun i _ => by rw [sub_pow_char_pow, ← pow_mul, ← pow_succ'], Finset.sum_range_sub fun i => a ^ p ^ i, pow_zero, pow_one]
  have fx {t : PrimeFieldAlgClosure p} (h : t ^ p = t) (i : ℕ) : t ^ p ^ i = t := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, h]
  have tm {t : PrimeFieldAlgClosure p} (h : t ^ p = t) a : tr (t * a) = t * tr a := by rw [te, te, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, fx h]
  have t1 : tr 1 = 0 := by simpa [te] using (CharP.cast_eq_zero_iff (PrimeFieldAlgClosure p) p d).2 pd
  have tf {a : PrimeFieldAlgClosure p} (h : a ^ p ^ d = a) : tr a ^ p = tr a := by rw [← tp, ← sub_eq_zero, ← map_sub, tl, h, sub_self]
  have rt {q : ℕ} (h : 1 < q) (a : PrimeFieldAlgClosure p) : a ∈ (X ^ q - X : (PrimeFieldAlgClosure p)[X]).roots.toFinset ↔ a ^ q = a := by
    rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ h)]; simp [sub_eq_zero]
  have rc {q : ℕ} (h : 1 < q) (k : p ∣ q) : (X ^ q - X : (PrimeFieldAlgClosure p)[X]).roots.toFinset.card = q := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (galois_poly_separable p q k)), IsAlgClosed.card_roots_eq_natDegree, FiniteField.X_pow_card_sub_X_natDegree_eq _ h]
  have q1 := one_lt_pow₀ hp.one_lt d0
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (X ^ p ^ d - X : (PrimeFieldAlgClosure p)[X]).roots.toFinset
  rw [rt q1, ← sub_eq_zero, ← tl] at hc
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ p - c) two_pos
  refine ⟨⟨⟨(a, c), ha.symm⟩, fun z : a = 0 => hc (by simp [← ha, z]), fun z : _ = c => hc (by rw [tl, z, sub_self])⟩, ?_⟩
  have ex (a : PrimeFieldAlgClosure p) : ∃ x : QuadraticArtinSchreierPoint p, x.1.1 = a := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ p - X - C (a ^ 2) : (PrimeFieldAlgClosure p)[X]) (natDegree_pos_iff_degree_pos.1 (by
      rw [natDegree_sub_C, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt]; exact hp.pos)).ne'
    exact ⟨⟨(a, y), by simpa [sub_eq_zero] using hy⟩, rfl⟩
  choose pt hpt using ex
  let Z := (X ^ p ^ d - X : (PrimeFieldAlgClosure p)[X]).roots.toFinset.filter fun a => a ≠ 0 ∧ tr (a ^ 2) = 0
  refine ⟨Z.image pt, ?_, fun x hx => ?_⟩
  · let P : (PrimeFieldAlgClosure p)[X] := ∑ i ∈ Finset.range d, X ^ p ^ i
    have pe a : P.eval a = tr a := by simp [P, te, eval_finsetSum]
    have P0 : P ≠ 0 := fun z => hc (by rw [← pe, z, eval_zero])
    have sb : (X ^ p ^ d - X : (PrimeFieldAlgClosure p)[X]).roots.toFinset ⊆ P.roots.toFinset ∪ Finset.image₂ (· - ·) Z (X ^ p - X : (PrimeFieldAlgClosure p)[X]).roots.toFinset := fun a h => by
      by_cases z : tr a = 0
      · exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots P0).2 ((pe a).trans z)))
      rw [rt q1] at h
      have h2 : (2 : PrimeFieldAlgClosure p) ^ p = 2 := map_ofNat (frobenius (PrimeFieldAlgClosure p) p) 2
      obtain ⟨t, ht, e⟩ : ∃ t : PrimeFieldAlgClosure p, t ^ p = t ∧ tr (a ^ 2) + 2 * t * tr a = 0 := ⟨-tr (a ^ 2) / (2 * tr a), by
        rw [div_pow, mul_pow, (hp.odd_of_ne_two p2).neg_pow, h2, tf h, tf (by rw [pow_right_comm, h])], by have := a2_two p2; field_simp; ring⟩
      have t0 : tr t = 0 := by simpa [t1] using tm ht 1
      refine Finset.mem_union_right _ (Finset.mem_image₂.2 ⟨a + t, Finset.mem_filter.2 ⟨(rt q1 _).2 (by rw [add_pow_char_pow, h, fx ht]), fun k => z (by simpa [t0] using congrArg tr k), ?_⟩, t, (rt hp.one_lt _).2 ht, add_sub_cancel_right _ _⟩)
      rw [show (a + t) ^ 2 = a ^ 2 + t * a + t * a + t * t by ring, map_add, map_add, map_add, tm ht, tm ht, t0]
      linear_combination e
    have l := ((Finset.card_le_card sb).trans (Finset.card_union_le _ _)).trans (add_le_add ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans (natDegree_sum_le_of_forall_le (n := p ^ (d - 1)) _ _ fun i hi => by
      rw [natDegree_X_pow]; exact Nat.pow_le_pow_right hp.pos (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi))))) (Finset.card_image₂_le _ _ _))
    rw [rc q1 (dvd_pow_self p d0), rc hp.one_lt dvd_rfl] at l
    rw [Finset.card_image_of_injective _ fun a b e => by rw [← hpt a, e, hpt]]
    have := pow_sub_one_mul d0 p
    have := Nat.mul_le_mul_left (p ^ (d - 1)) hp.two_le
    omega
  · obtain ⟨a, h, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h, a0, t⟩ := Finset.mem_filter.1 h
    refine ⟨(hpt a).symm ▸ a0, Prod.ext (by rw [hpt]; exact (rt q1 a).1 h) ?_⟩
    rw [← hpt a, ← (pt a).2, tl, sub_eq_zero] at t
    exact t
theorem a2_holds : A2 := by
  intro p _ p2 q hq qp
  have hp : p.Prime := Fact.out
  by_contra! h
  have tf (k : ℕ) (c : DivisorClassGroup₂ p) (e : q ^ k • c = 0) : c = 0 := by
    induction k with
    | zero => simpa using e
    | succ k ih => exact ih (by_contra fun z => h _ z (by rw [smul_smul, ← pow_succ', e]))
  have v0 : 0 < (q ^ (2 * p + 2)).totient := Nat.totient_pos.2 (pow_pos hq.pos _)
  have md := (Nat.ModEq.pow_totient (((Nat.coprime_primes hp hq).2 qp.symm).pow_right (2 * p + 2))).pow (2 * p)
  rw [one_pow, ← pow_mul, mul_left_comm] at md
  generalize (q ^ (2 * p + 2)).totient = f at v0 md
  have R0 : 1 ≤ p ^ (2 * (f * p)) := Nat.one_le_pow _ _ hp.pos
  obtain ⟨M, hM⟩ := (Nat.modEq_iff_dvd' R0).1 md.symm
  have hR : p ^ (2 * (f * p)) = q ^ (2 * p + 2) * M + 1 := by omega
  obtain ⟨⟨x, s, n⟩, T, l, hT⟩ := a2_pts p2 (d := 4 * (f * p)) (by have := hp.pos; positivity) ⟨4 * f, by ring⟩
  have k (x : QuadraticArtinSchreierPoint p) : Finsupp.single x (M : ℤ) ∈ PrincipalDivisors₃ p ↔ M • ((Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, Finsupp.smul_single, nsmul_eq_mul, mul_one]
  have c := a2_cnt p2 M x (fun z => by
    obtain ⟨y, a, b⟩ := exists_frobenius_iterate_class_eq_pow_smul p2 (f * p) x s
    rw [hR, add_smul, mul_smul, (k x).1 z, smul_zero, zero_add, one_smul] at b
    exact n ((congrArg Prod.snd a).symm.trans (a2_inj p2 s b))) T fun x hx => (k x).2 (tf (2 * p + 2) _ (by
    obtain ⟨y, a, b⟩ := exists_frobenius_iterate_class_eq_pow_smul p2 (f * p) x (hT x hx).1
    obtain rfl : y = x := Subtype.ext (a.trans (hT x hx).2)
    rw [hR, add_smul, mul_smul, one_smul] at b
    exact add_eq_right.1 b.symm))
  rw [show 4 * (f * p) = 2 * (f * p) * 2 by ring, pow_mul, hR] at l
  have a := Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right M (Nat.lt_pow_self hq.one_lt (n := 2 * p + 2)).le)) 2
  have b := (a.trans l).trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p c))
  rw [Nat.succ_eq_add_one] at b
  nlinarith [Nat.zero_le (p * M * M), Nat.zero_le (M * M), Nat.zero_le (p * M)]
theorem a2_of : A0 → A2 := fun _ => a2_holds
end ProPGrothendieck.CurvesOverTowers
