import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Filter Polynomial Finset
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
theorem exists_isIntegral_norm_sub_le (A : Subring K) {P : K[X]} (hm : P.Monic) (hd : P.natDegree ≠ 0) {x : K} {δ : ℝ} (h0 : 0 < δ) (h : ‖P.eval x‖ ≤ δ ^ P.natDegree) (c : ℕ → A)
    (hc : ∀ i ∈ range P.natDegree, ‖(c i - P.coeff i) * x ^ i‖ ≤ δ ^ P.natDegree) : ∃ r, IsIntegral A r ∧ ‖x - r‖ ≤ δ := by
  let Q : A[X] := X ^ P.natDegree + ∑ i : Fin P.natDegree, C (c i) * X ^ i.1
  have dl := degree_sum_fin_lt fun i : Fin P.natDegree => c i
  have mQ : Q.Monic := monic_X_pow_add dl
  have dQ : (Q.map A.subtype).natDegree = P.natDegree := by
    rw [mQ.natDegree_map, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  obtain ⟨r, hr, o⟩ := t0_near (mQ.map A.subtype) (dQ ▸ hd) (x := x) h0 (by
    rw [dQ, show (Q.map A.subtype).eval x = P.eval x + ∑ i ∈ range P.natDegree, (c i - P.coeff i) * x ^ i by
      rw [eval_eq_sum_range (p := P), sum_range_succ, hm.coeff_natDegree]
      simp [Q, Polynomial.map_sum, eval_finset_sum, sub_mul, Fin.sum_univ_eq_sum_range fun i => (c i : K) * x ^ i]; ring]
    exact t1_add h (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hc))
  exact ⟨r, ⟨Q, mQ, by rw [eval₂_eq_eval_map]; exact hr⟩, o⟩
theorem t2_cl {π x : K} (h : IsThinOver (algebraicClosure (Subfield.closure {π}) K).toSubfield.topologicalClosure x) : x ∈ NormedConstantSet π := Metric.mem_closure_iff.2 fun ε e0 => by
  obtain ⟨P, hm, hd, hP, hx⟩ := h _ (half_pos e0)
  choose c hc o using fun i => Metric.mem_closure_iff.1 (hP i) ((ε / 2) ^ P.natDegree / (‖x ^ i‖ + 1)) (by positivity)
  obtain ⟨r, hr, o'⟩ := exists_isIntegral_norm_sub_le (algebraicClosure (Subfield.closure {π}) K).toSubfield.toSubring hm hd (half_pos e0) hx (fun i => ⟨c i, hc i⟩) fun i _ => by
    have := o i
    rw [dist_comm, dist_eq_norm, lt_div_iff₀ (by positivity)] at this
    rw [norm_mul]; nlinarith [norm_nonneg (c i - P.coeff i)]
  change IsIntegral (algebraicClosure (Subfield.closure {π}) K) r at hr
  exact ⟨r, (isIntegral_trans r hr).isAlgebraic, by rw [dist_eq_norm]; linarith⟩
omit [IsAlgClosed K] in
theorem t2_one {a b : K} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  rw [show a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) by ring]
  exact t1_lt (by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha hb.le) (t1_lt ha hb)
omit [IsAlgClosed K] in
theorem t2_pow {a : K} (ha : ‖a - 1‖ < 1) (n : ℕ) : ‖a ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact t2_one ih ha
omit [IsAlgClosed K] in
theorem t2_rel {a b : K} (h : dist a b < ‖a‖) : b ≠ 0 ∧ ‖a / b - 1‖ < 1 := by
  rw [dist_eq_norm] at h
  have e := t1_eq h
  have b0 : 0 < ‖b‖ := e ▸ (norm_nonneg _).trans_lt h
  exact ⟨norm_pos_iff.1 b0, by rw [div_sub_one (norm_pos_iff.1 b0), norm_div, div_lt_one b0, e]; exact h⟩
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CompleteSpace K] {π : K} (h0 : π ≠ 0) (h1 : ‖π‖ < 1)
include h0 h1
theorem t2_f1 {c : K} (hc : c ∈ AuxiliarySubfieldHull p {π}) (c0 : c ≠ 0) : ∃ (s : ℕ) (a j : ℤ), ‖(c * j) ^ p ^ s / π ^ a - 1‖ < 1 := by
  have πm : π ∈ Subring.closure {π} := Subring.subset_closure rfl
  obtain ⟨S, hS⟩ := t1_loc _ πm
  obtain ⟨y, ⟨s, hy⟩, hd⟩ := Metric.mem_closure_iff.1 (subset_closure_of_approx_inverse S (by rintro _ rfl; exact (hS _).2 ⟨0, by simpa⟩) (fun y hy y0 => by
    obtain ⟨m, hm⟩ := (hS y).1 hy
    obtain ⟨k, j, o, o'⟩ := t1_inv p h0 h1 hm y0
    exact ⟨_, (hS _).2 ⟨k, o'⟩, o⟩) hc) _ (norm_pos_iff.2 c0)
  obtain ⟨y0, o⟩ := t2_rel hd
  obtain ⟨m, hm⟩ := (hS _).1 hy
  obtain ⟨k, j, o', -⟩ := t1_inv p h0 h1 hm (pow_ne_zero _ y0)
  refine ⟨s, k - m, j, ?_⟩
  convert t2_one (t2_pow o (p ^ s)) (norm_sub_rev (1 : K) _ ▸ o') using 3
  rw [mul_pow, show (j : K) ^ p ^ s = j from map_intCast (iterateFrobenius K p s) j, zpow_sub₀ h0, div_pow, zpow_natCast, zpow_natCast]; field_simp
theorem t2_f2 {c : K} (hc : c ∈ AuxiliarySubfieldHull p {π}) (c0 : c ≠ 0) : (∃ (s : ℕ) (a : ℤ), ‖c ^ p ^ s / π ^ a‖ = 1) ∧ (‖c‖ = 1 → ∃ j : ℤ, ‖j - c‖ < 1) := by
  obtain ⟨s, a, j, o⟩ := t2_f1 h0 h1 hc c0
  have q0 : p ^ s ≠ 0 := pow_ne_zero _ hp.1.ne_zero
  have n1 := (t1_eq (a := (1 : K)) (by rwa [norm_one, norm_sub_rev])).trans norm_one
  obtain ⟨e, nj⟩ := t1_int (K := K) p j (by rintro h; simp [h, zero_pow q0] at n1)
  have n2 : ‖c ^ p ^ s / π ^ a‖ = 1 := by simpa [nj] using n1
  refine ⟨⟨s, a, n2⟩, fun h => ⟨j ^ (p - 2), ?_⟩⟩
  have : a = 0 := (zpow_eq_one_iff_right₀ (norm_nonneg π) h1.ne).1 (by simpa [h] using n2)
  rw [this, zpow_zero, div_one, ← one_pow (M := K) (p ^ s), ← sub_pow_char_pow, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) q0] at o
  have : (j : K) * j ^ (p - 2) = 1 := by rw [← pow_succ', ← e]; congr 1; have := hp.1.two_le; omega
  rw [show ((j ^ (p - 2) : ℤ) : K) - c = -(c * j - 1) * j ^ (p - 2) by push_cast; linear_combination c * this]
  simpa [nj, norm_sub_rev] using o
theorem t2_unit {u : K} (hu : IsIntegral (AuxiliarySubfieldHull p {π}) u) (n1 : ‖u‖ = 1) : ∃ m ≠ 0, ‖u ^ m - 1‖ < 1 := by
  obtain ⟨hC, hπ⟩ := subfieldClosureCondition_and_subset_hull (p := p) ({π} : Set K)
  have hi := minpoly_coeff_mem_of_norm_le_one hC.1 (hπ rfl) h0 h1 hu n1.le
  have hm := (minpoly.monic hu).map (algebraMap _ K)
  have hd : ((minpoly (AuxiliarySubfieldHull p {π}) u).map (algebraMap _ K)).natDegree ≠ 0 := by rw [natDegree_map]; exact (minpoly.natDegree_pos hu).ne'
  have he : ((minpoly (AuxiliarySubfieldHull p {π}) u).map (algebraMap _ K)).eval u = 0 := by rw [eval_map_algebraMap, minpoly.aeval]
  have hE : ∀ m, ((minpoly (AuxiliarySubfieldHull p {π}) u).map (algebraMap _ K)).coeff m ∈ AuxiliarySubfieldHull p {π} := fun m => by rw [coeff_map]; exact Subtype.property _
  generalize (minpoly (AuxiliarySubfieldHull p {π}) u).map (algebraMap _ K) = P at hi hm hd he hE
  choose j hj using fun i => show ∃ j : ℤ, ‖j - P.coeff i‖ < 1 from (show ‖P.coeff i‖ ≤ 1 from hi i).eq_or_lt.elim
    (fun h => (t2_f2 h0 h1 (hE i) (by rintro h'; simp [h'] at h)).2 h) fun h => ⟨0, by simpa⟩
  have tp : Tendsto (fun δ : ℝ => δ ^ P.natDegree) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by simpa using ((continuous_pow P.natDegree).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, ⟨d0, d1⟩, hδ⟩ := ((show ∀ᶠ δ in nhdsWithin (1 : ℝ) (Set.Iio 1), δ ∈ Set.Ioo 0 1 from Ioo_mem_nhdsLT one_pos).and ((eventually_all_finset (range P.natDegree)).2 fun i _ => tp.eventually (le_mem_nhds (hj i)))).exists
  obtain ⟨r, hr, o⟩ := exists_isIntegral_norm_sub_le (ZMod.castHom (dvd_refl p) K).range hm hd (x := u) d0 (by rw [he, norm_zero]; positivity) (fun i => j i) fun i hi => by simpa [n1] using hδ i hi
  obtain ⟨r0, o'⟩ := t2_rel (a := u) (b := r) (by rw [dist_eq_norm, n1]; exact o.trans_lt d1)
  have : Finite (ZMod.castHom (dvd_refl p) K).range := Set.finite_range _
  have := Algebra.finite_adjoin_simple_of_isIntegral hr
  have : Finite (Algebra.adjoin (ZMod.castHom (dvd_refl p) K).range {r}) := Module.finite_of_finite (ZMod.castHom (dvd_refl p) K).range
  obtain ⟨a, b, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => (⟨r, Algebra.self_mem_adjoin_singleton _ r⟩ : Algebra.adjoin (ZMod.castHom (dvd_refl p) K).range {r}) ^ n
  have e' : r ^ a = r ^ b := congrArg Subtype.val e
  clear e
  wlog hab : a < b generalizing a b
  · exact this b a ne.symm e'.symm (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  have : r ^ m = 1 := mul_left_cancel₀ (pow_ne_zero a r0) (by rw [← pow_add, ← e', mul_one])
  exact ⟨m, by omega, by simpa [this, div_pow] using t2_pow o' m⟩
omit h0 h1 hp [CharP K p] [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist K] in
theorem t2_holds : T2 := by
  intro p K _ _ _ _ _ π hp _ h0 h1
  have := Fact.mk hp
  obtain ⟨hC, hπ⟩ := subfieldClosureCondition_and_subset_hull (p := p) ({π} : Set K)
  have e : ((algebraicClosure (Subfield.closure {π}) K).toSubfield.topologicalClosure : Set K) = NormedConstantSet π := congrArg closure (Set.ext fun _ => mem_algebraicClosure_iff)
  have th := fun x h => (e ▸ t2_cl (π := π) (x := x) h :)
  refine ⟨⟨_, e, ⟨isClosed_closure, fun a h => th a (t0_alg (IsAlgebraic.of_pow hp.pos (isAlgebraic_algebraMap (⟨_, h⟩ : Subfield.topologicalClosure _))))⟩, th⟩, fun κ hκ κ0 => ?_, fun l x hl hx => ?_⟩
  · obtain ⟨r, hr, hd⟩ := Metric.mem_closure_iff.1 hκ _ (norm_pos_iff.2 κ0)
    obtain ⟨r0, o⟩ := t2_rel hd
    have hi : IsIntegral (AuxiliarySubfieldHull p {π}) r := (IsAlgebraic.isIntegral hr).map_of_comp_eq (Subfield.inclusion (Subfield.closure_le.2 hπ)) (.id K) rfl
    set P := (minpoly (AuxiliarySubfieldHull p {π}) r).map (algebraMap _ K) with hP
    have n0 : ‖P.coeff 0‖ = ‖r‖ ^ (minpoly (AuxiliarySubfieldHull p {π}) r).natDegree := by
      rw [(IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic ((minpoly.monic hi).map _), norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← normHom_apply, map_multiset_prod,
        Multiset.map_congr rfl (f := normHom) (g := fun _ => ‖r‖) fun s hs => t0_conj hC.1 (hπ rfl) h0 h1 hi (by rw [← eval_map_algebraMap]; exact isRoot_of_mem_roots hs),
        Multiset.map_const', Multiset.prod_replicate, ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hP, natDegree_map]
    obtain ⟨s, a, n1⟩ := (t2_f2 (p := p) (c := P.coeff 0) h0 h1 (by rw [hP, coeff_map]; exact Subtype.property _) (by rw [← norm_pos_iff, n0]; exact pow_pos (norm_pos_iff.2 r0) _)).1
    have d0 := (minpoly.natDegree_pos hi).ne'
    generalize (minpoly (AuxiliarySubfieldHull p {π}) r).natDegree = d at n0 d0
    obtain ⟨m, m0, o'⟩ := t2_unit h0 h1 ((hi.pow (d * p ^ s)).mul (isIntegral_algebraMap (x := (⟨(π ^ a)⁻¹, inv_mem (zpow_mem (hπ rfl) a)⟩ : AuxiliarySubfieldHull p {π})))) (by
      rw [norm_div, norm_pow, n0, ← pow_mul, ← norm_pow, ← norm_div, div_eq_mul_inv] at n1; exact n1)
    refine ⟨d * p ^ s * m, mul_ne_zero (mul_ne_zero d0 (pow_ne_zero _ hp.ne_zero)) m0, a * m, ?_⟩
    convert t2_one (t2_pow o (d * p ^ s * m)) o' using 3
    change _ = _ * (_ * (π ^ a)⁻¹) ^ m
    rw [zpow_mul, zpow_natCast, mul_pow, ← pow_mul, div_pow, inv_pow]; field_simp
  · have := IntermediateField.adjoin.finiteDimensional hl.isIntegral
    refine t0_desc hC.1 (hπ rfl) h0 h1 (IntermediateField.adjoin (AuxiliarySubfieldHull p {π}) {l}) fun δ hδ => (hx δ hδ).imp fun P hP => ⟨hP.1, hP.2.1, fun m => (sInf_le ?_ : AuxiliarySubfieldHull p {l} ≤ _) (hP.2.2.1 m), hP.2.2.2⟩
    refine ⟨IntermediateField.subset_adjoin _ _, t0_closed hC.1 (hπ rfl) h0 h1 _, fun a ha => ?_⟩
    have : PerfectRing (AuxiliarySubfieldHull p {π}) p := .ofSurjective _ _ fun y => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y.1 hp.pos
      exact ⟨⟨z, hC.2 z (hz ▸ y.2)⟩, Subtype.ext hz⟩
    have : PerfectField (AuxiliarySubfieldHull p {π}) := PerfectRing.toPerfectField _ p
    have : PerfectField (IntermediateField.adjoin (AuxiliarySubfieldHull p {π}) {l}) := Algebra.IsAlgebraic.perfectField (AuxiliarySubfieldHull p {π})
    obtain ⟨z, hz⟩ := surjective_frobenius (IntermediateField.adjoin (AuxiliarySubfieldHull p {π}) {l}) p ⟨_, ha⟩
    exact (frobenius_inj K p (congrArg Subtype.val hz) : z.1 = a) ▸ z.2
end ProPGrothendieck.CurveTowers.U.V
