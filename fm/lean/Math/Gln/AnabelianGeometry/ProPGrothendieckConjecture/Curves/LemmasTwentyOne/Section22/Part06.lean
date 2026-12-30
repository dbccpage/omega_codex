import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part15
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Filter Polynomial Finset
variable {p : ℕ} [hp : Fact p.Prime] {K I J : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {π : K} {g : I → J → K} {E : Subfield K}
theorem cs_poly {F : Type} [Field F] (A : Subring F) {z c : F} (h : c ∈ Subring.closure (insert z (A : Set F))) : ∃ G : F[X], (∀ m, G.coeff m ∈ A) ∧ c = G.eval z := by
  have : c ∈ (eval₂RingHom A.subtype z).range := (Subring.closure_le.2 (by
    rintro y (rfl | hy); exacts [⟨X, by simp⟩, ⟨C ⟨y, hy⟩, by simp⟩])) h
  obtain ⟨G, rfl⟩ := this
  exact ⟨G.map A.subtype, fun m => by simp, by simp [eval_map]⟩
theorem cs_sum {T : Type} (s : Finset T) {f : T → K} {c : ℝ} (h0 : 0 ≤ c) (h : ∀ t ∈ s, ‖f t‖ ≤ c) : ‖∑ t ∈ s, f t‖ ≤ c := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 h
omit [IsUltrametricDist K] in
theorem cs_mon {B : ℝ} (B1 : 1 ≤ B) (hB : ∀ i j, ‖g i j‖ ≤ B) (m : I →₀ ℕ) {n : ℕ} (h : ((∑ i ∈ m.support, m i : ℕ) : ℝ) ≤ n) (j : J) : ‖(∏ i ∈ m.support, g i ^ m i) j‖ ≤ B ^ n := by
  refine le_trans ?_ (pow_le_pow_right₀ B1 (Nat.cast_le.1 h))
  rw [Finset.prod_apply, norm_prod, ← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by rw [Pi.pow_apply, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hB i j) _
theorem cs_norm {B : ℝ} (B1 : 1 ≤ B) (hB : ∀ i j, ‖g i j‖ ≤ B) {n : ℕ} {a : J → K} (h : IsPolynomialOfDegreeLE₂ (integralCoefficientSubring K) g n a) (j : J) : ‖a j‖ ≤ B ^ n := by
  obtain ⟨s, c, rfl, hs⟩ := h.eq
  rw [Finset.sum_apply]
  refine cs_sum _ (by positivity) fun m hm => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hs m hm).1).trans (cs_mon B1 hB m (hs m hm).2 j)
theorem cs_clear {F : Type} [Field F] {g : I → J → F} (R : Subring F) {A : Set F} (hA : ∀ c ∈ A, ∃ w ∈ R, w ≠ 0 ∧ w * c ∈ R) {d : ℝ} {T : Type} [Fintype T] {a : T → J → F} (h : ∀ t, IsPolynomialOfDegreeLE₂ A g d (a t)) :
    ∃ w ∈ R, w ≠ 0 ∧ ∀ t, IsPolynomialOfDegreeLE₂ R g d (w • a t) := by
  classical
  choose! w hw using hA
  choose s c e hs using fun t => (h t).eq
  refine ⟨∏ x ∈ univ.sigma s, w (c x.1 x.2), R.prod_mem fun x hx => (hw _ (hs _ _ (mem_sigma.1 hx).2).1).1, prod_ne_zero_iff.2 fun x hx => (hw _ (hs _ _ (mem_sigma.1 hx).2).1).2.1, fun t => ?_⟩
  rw [e t, smul_sum]
  refine isPolynomialOfDegreeLE_sum _ (h t).nonneg fun m hm => ?_
  rw [smul_smul, ← prod_erase_mul _ _ (show (⟨t, m⟩ : Σ _, _) ∈ univ.sigma s by simpa), mul_assoc]
  exact ((isPolynomialOfDegreeLE_monomial m).smul (R.mul_mem (R.prod_mem fun x hx => (hw _ (hs _ _ (mem_sigma.1 (mem_of_mem_erase hx)).2).1).1) (hw _ (hs t m hm).1).2.2)).le (hs t m hm).2
variable [CharP K p]
theorem cs_abs {B : ℝ} (B1 : 1 ≤ B) (hB : ∀ i j, ‖g i j‖ ≤ B) (hE : WeightZeroSubfieldCondition p π g E) {y : K} (h : ∀ ε > (0 : ℝ), ∃ (n : ℕ) (a : J → K), ∃ ν ∈ E, ‖ν‖ < 1 ∧ IsPolynomialOfDegreeLE₂ (E.toSubring ⊓ integralCoefficientSubring K : Subring K) g (ε * p ^ n) a ∧ ∀ j, ‖y ^ p ^ n - ν * a j‖ ≤ ε ^ p ^ n) :
    y ∈ WeightZeroConstants p π g := fun ε h0 => by
  obtain ⟨n, a, ν, hν, ν1, ha, hy⟩ := h (ε / 2) (by positivity)
  obtain ⟨s, c, rfl, hs⟩ := ha.eq
  obtain ⟨N, hN⟩ := exists_nat_ge (ε / 2 * p ^ n)
  have p1 : (1 : ℝ) ≤ p ^ n := one_le_pow₀ (by exact_mod_cast hp.1.one_le)
  have e0 : 0 < min (ε / 2) (ε ^ p ^ n / B ^ N) := lt_min (by positivity) (by positivity)
  obtain ⟨k, hk⟩ := ((eventually_all_finset s).2 fun m hm => t1_ev (hE.2.2 (ν * c m) (E.mul_mem hν (hs m hm).1.1) (by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ν1 (hs m hm).1.2)) e0).exists
  choose! b hb using hk
  refine ⟨n + k, ∑ m ∈ s, b m * (∏ i ∈ m.support, g i ^ m i) ^ p ^ k, isPolynomialOfDegreeLE_sum (A := subringExtension p (.closure {π})) _ (by positivity) fun m hm => ((hb m hm).1.mul (((isPolynomialOfDegreeLE_monomial m).le (hs m hm).2).pow _)).le ?_, fun j => ?_⟩
  · have : (0 : ℝ) < p ^ k := pow_pos (by exact_mod_cast hp.1.pos) _
    have h2 : min (ε / 2) (ε ^ p ^ n / B ^ N) ≤ ε / 2 * p ^ n := (min_le_left _ _).trans (le_mul_of_one_le_right (by positivity) p1)
    push_cast; rw [pow_add]; nlinarith
  · have e : y ^ p ^ (n + k) - (∑ m ∈ s, b m * (∏ i ∈ m.support, g i ^ m i) ^ p ^ k) j = (y ^ p ^ n - ν * (∑ m ∈ s, c m • ∏ i ∈ m.support, g i ^ m i) j) ^ p ^ k +
        ∑ m ∈ s, ((ν * c m) ^ p ^ k - b m j) * (∏ i ∈ m.support, g i ^ m i) j ^ p ^ k := by
      rw [sub_pow_char_pow, pow_add, pow_mul, Finset.sum_apply, Finset.sum_apply, mul_sum, sum_pow_char_pow]
      simp only [sub_mul, sum_sub_distrib, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, mul_pow, mul_assoc]; ring
    rw [e, pow_add, pow_mul]
    refine t1_add ?_ (cs_sum _ (by positivity) fun m hm => ?_)
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((hy j).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)) _
    · rw [norm_mul, norm_pow]
      refine (mul_le_mul ((hb m hm).2 j) (pow_le_pow_left₀ (norm_nonneg _) (cs_mon B1 hB m ((hs m hm).2.trans hN) j) _) (by positivity) (by positivity)).trans ?_
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).1 (min_le_right _ _)) _
variable [CompleteSpace K] [IsAlgClosed K]
omit [CompleteSpace K] [IsUltrametricDist K] [CharP K p] in
theorem cs_nu (hE : SubfieldClosureCondition p E) (hπ : π ∈ E) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) {y : K} (hy : ‖y‖ < 1) : ∃ ν ∈ E, ν ≠ 0 ∧ ‖ν‖ < 1 ∧ ‖ν⁻¹ * y‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) hy
  have q0 : 0 < p ^ n := pow_pos hp.1.pos n
  obtain ⟨ν, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π q0
  have ν0 : ν ≠ 0 := fun h => h0 (by rw [h, zero_pow q0.ne'])
  rw [norm_pow] at hn h1
  refine ⟨ν, ?_, ν0, lt_of_pow_lt_pow_left₀ (p ^ n) zero_le_one (by rwa [one_pow]), ?_⟩
  · clear hn h1 h0 q0
    induction n with
    | zero => simpa using hπ
    | succ n ih => exact ih (hE.2 _ (by rwa [← pow_mul, ← pow_succ]))
  · rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 ν0)]
    exact (lt_of_pow_lt_pow_left₀ (p ^ n) (norm_nonneg _) ((pow_le_pow_of_le_one (norm_nonneg _) hy.le (Nat.lt_pow_self hp.1.one_lt).le).trans_lt hn)).le
omit hp [CharP K p]
variable (hc : IsClosed (E : Set K)) (hπ : π ∈ E) (h0 : π ≠ 0) (h1 : ‖π‖ < 1)
include hc hπ h0 h1
theorem exists_integral_expansion_norm_sub_le {z : K} (h : IsThinOver E z) (hz : ‖z‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ d in atTop, ∀ c ∈ Subring.closure (insert z ((E.toSubring ⊓ integralCoefficientSubring K : Subring K) : Set K)),
    ∃ b : ℕ → K, (∀ i, b i ∈ E.toSubring ⊓ integralCoefficientSubring K) ∧ ‖c - ∑ i ∈ range d, b i * z ^ i‖ ≤ δ ^ d := by
  have pm : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨r, hr, hb, hn⟩ := t0_min' hc hπ h0 h1 h (pow_pos pm 2)
  have pos := minpoly.natDegree_pos hr
  set e := (minpoly E r).natDegree with he
  refine eventually_atTop.2 ⟨2 * e, fun d hd c hcm => ?_⟩
  obtain ⟨G, hG, rfl⟩ := cs_poly _ hcm
  have mP := ((minpoly.monic hr).map (algebraMap E K)).pow (d / e)
  have dP : (((minpoly E r).map (algebraMap E K)) ^ (d / e)).natDegree = d / e * e := by rw [natDegree_pow, natDegree_map]
  have a1 := Nat.div_mul_le_self d e
  have a2 := Nat.lt_div_mul_add (a := d) pos
  have cP : ∀ m, (((minpoly E r).map (algebraMap E K)) ^ (d / e)).coeff m ∈ E.toSubring ⊓ integralCoefficientSubring K :=
    (t0_lift _).2 (pow_mem ((t0_lift (E.toSubring ⊓ integralCoefficientSubring K)).1 fun m => ⟨by rw [coeff_map]; exact Subtype.property _, minpoly_coeff_mem_of_norm_le_one hc hπ h0 h1 hr (hn ▸ hz) m⟩) _)
  have eP : ‖(((minpoly E r).map (algebraMap E K)) ^ (d / e)).eval z‖ ≤ δ ^ d := by
    rw [eval_pow, norm_pow, eval_map_algebraMap]
    refine (pow_le_pow_left₀ (norm_nonneg _) hb _).trans ?_
    rw [← pow_mul, ← pow_mul, mul_comm e]
    exact (pow_le_pow_of_le_one pm.le (min_le_right _ _) (by omega)).trans (pow_le_pow_left₀ pm.le (min_le_left _ _) _)
  generalize ((minpoly E r).map (algebraMap E K)) ^ (d / e) = P at mP dP cP eP
  obtain ⟨o1, o2⟩ := t0_div _ mP cP hG
  refine ⟨(G %ₘ P).coeff, o2, ?_⟩
  rw [← eval_eq_sum_range' ((natDegree_modByMonic_lt G mP (by rintro rfl; simp only [natDegree_one] at dP; omega)).trans_le (by omega)), ← eval_sub, modByMonic_eq_sub_mul_div, sub_sub_cancel, eval_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (t0_eval (integralCoefficientSubring K) (fun m => (o1 m).2) hz)).trans eP
theorem cs_inv {y : K} (h : IsThinOver E y) (y0 : y ≠ 0) : ∃ H ∈ Subring.closure (insert y (E.toSubring : Set K)), ‖1 - y * H‖ < 1 := by
  have py := norm_pos_iff.2 y0
  obtain ⟨r, hr, hb, hn⟩ := t0_min' hc hπ h0 h1 h (half_pos py)
  set P := (minpoly E r).map (algebraMap E K) with hP
  have cP : ∀ m, P.coeff m ∈ E := fun m => by rw [hP, coeff_map]; exact Subtype.property _
  have n0 : ‖P.coeff 0‖ = ‖y‖ ^ (minpoly E r).natDegree := by
    rw [(IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic ((minpoly.monic hr).map _), norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← normHom_apply, map_multiset_prod,
      Multiset.map_congr rfl (g := fun _ => ‖y‖) fun s hs => by rw [← hn]; exact t0_conj hc hπ h0 h1 hr (by rw [← eval_map_algebraMap]; exact isRoot_of_mem_roots hs)]
    rw [Multiset.map_const', Multiset.prod_replicate, ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hP, natDegree_map]
  have c0 : P.coeff 0 ≠ 0 := by rw [← norm_pos_iff, n0]; positivity
  refine ⟨-(P.divX.eval y * (P.coeff 0)⁻¹), neg_mem (mul_mem (t0_eval _ (fun m => Subring.subset_closure (Set.mem_insert_of_mem _ (by rw [coeff_divX]; exact cP _))) (Subring.subset_closure (Set.mem_insert _ _))) (Subring.subset_closure (Set.mem_insert_of_mem _ (E.inv_mem (cP 0))))), ?_⟩
  have e := congrArg (eval y) (divX_mul_X_add P)
  rw [eval_add, eval_mul, eval_X, eval_C] at e
  rw [show 1 - y * -(P.divX.eval y * (P.coeff 0)⁻¹) = P.eval y / P.coeff 0 by rw [← e]; field_simp; ring, norm_div, n0, div_lt_one (by positivity), hP, eval_map_algebraMap]
  exact hb.trans_lt (pow_lt_pow_left₀ (half_lt_self py) (by positivity) (minpoly.natDegree_pos hr).ne')
theorem cs_th {x y : K} (h : IsThinOver E x) (hy : y ∈ Subring.closure (insert x (E.toSubring : Set K))) : IsThinOver E y := by
  obtain ⟨G, hG, rfl⟩ := cs_poly _ hy
  exact t0_poly hc hπ h0 h1 h G hG
omit hc hπ h0 h1 [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
theorem th_holds : ThinnessLemma := by
  intro p K _ _ _ _ _ π hp _ h0 h1 I J g _ E x hE hx hμ
  have := Fact.mk hp
  obtain ⟨hC, hπ, hm⟩ := hE
  have hc := hC.1
  refine t1_am (Subring.closure (insert x (E.toSubring : Set K))) Subring.subset_closure (Set.mem_insert_of_mem _ hπ) (fun y hy y0 => ?_) fun y hy y1 => ?_
  · obtain ⟨H, hH, o⟩ := cs_inv hc hπ h0 h1 (cs_th hc hπ h0 h1 hx hy) y0
    exact ⟨H, (Subring.closure_le.2 (Set.insert_subset hy fun a ha => Subring.subset_closure (Set.mem_insert_of_mem _ ha))) hH, o⟩
  obtain ⟨ν, hν, ν0, ν1, z1⟩ := cs_nu hC hπ h0 h1 y1
  have hz : ν⁻¹ * y ∈ Subring.closure (insert x (E.toSubring : Set K)) := mul_mem (Subring.subset_closure (Set.mem_insert_of_mem _ (E.inv_mem hν))) hy
  obtain ⟨S, hS⟩ := t1_loc (approximationSubring p π g) (hm π hπ h1)
  obtain ⟨C, hCz⟩ := (hS _).1 ((Subring.closure_le (t := S)).2 (by
    rintro a ha; obtain ⟨n, hn⟩ := (t0_small h1 a).exists
    refine (hS a).2 ⟨n, ?_⟩
    rcases ha with rfl | ha; exacts [hμ _ (E.pow_mem hπ n) hn, hm _ (E.mul_mem (E.pow_mem hπ n) ha) hn]) hz)
  have ey : y = ν * (ν⁻¹ * y) := by field_simp
  generalize ν⁻¹ * y = z at z1 hz hCz ey
  subst ey
  have pC : 0 < ‖π ^ C‖ := norm_pos_iff.2 (pow_ne_zero _ h0)
  obtain ⟨m, hmν⟩ := exists_pow_lt_of_lt_one pC ν1
  have hm' : ‖ν ^ p ^ m / π ^ C‖ < 1 := by
    rw [norm_div, div_lt_one pC, norm_pow]; exact (pow_le_pow_of_le_one (norm_nonneg _) ν1.le (Nat.lt_pow_self hp.one_lt).le).trans_lt hmν
  refine t1_roots m (t1_closed.closure_subset (Metric.mem_closure_iff.2 fun ε e0 => ?_))
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually (exists_integral_expansion_norm_sub_le hc hπ h0 h1 (cs_th hc hπ h0 h1 hx hz) z1 (half_pos e0))).exists
  obtain ⟨b, hb, o⟩ := hj ((z ^ p ^ m) ^ p ^ j) (pow_mem (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) _) _)
  have q0 : 0 < p ^ j := pow_pos hp.pos j
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((ν ^ p ^ m) ^ p ^ j * ∑ i ∈ range (p ^ j), b i * z ^ i) q0
  refine ⟨r, t1_roots j ?_, ?_⟩
  · rw [hr, mul_sum]
    refine (approximationSubring p π g).sum_mem fun i hi => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (mem_range.1 hi).le
    have : (ν ^ p ^ m / π ^ C) ^ p ^ j * (b i * (π ^ C) ^ k) ∈ approximationSubring p π g := hm _ (mul_mem (pow_mem (div_mem (pow_mem hν _) (pow_mem hπ _)) _) (mul_mem (hb i).1 (pow_mem (pow_mem hπ _) _))) (by
      rw [norm_mul, norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) hm' q0.ne') ((integralCoefficientSubring K).mul_mem (hb i).2 (pow_mem (pow_mem (show π ∈ integralCoefficientSubring K from h1.le) _) _)))
    convert mul_mem this (pow_mem hCz i) using 1
    rw [div_pow, mul_pow]; generalize (ν ^ p ^ m) ^ p ^ j = u; rw [hk, pow_add]; field_simp
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (le_of_pow_le_pow_left₀ q0.ne' (half_pos e0).le ?_) (half_lt_self e0)
    rw [← norm_pow, sub_pow_char_pow, hr, mul_pow, mul_pow, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_mem (pow_mem (show ν ∈ integralCoefficientSubring K from ν1.le) _) _)).trans o
end ProPGrothendieck.CurveTowers.U.V
end

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Filter Polynomial Finset
theorem cs_key {K I J : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {g : I → J → K} {O : Subring K} (hO : O ≤ integralCoefficientSubring K) {B δ : ℝ} (B1 : 1 ≤ B) (hB : ∀ i j, ‖g i j‖ ≤ B) (hδ : 0 < δ) {z : K} {q D D' : ℕ} {R : Set K}
    (hR : ∀ c ∈ R, ∃ b : ℕ → K, (∀ i, b i ∈ O) ∧ ‖c - ∑ i ∈ range q, b i * z ^ i‖ ≤ δ ^ q) {S a : J → K} (h1 : IsPolynomialOfDegreeLE₂ O g D S) (h2 : IsPolynomialOfDegreeLE₂ O g D (z • S)) (ha : IsPolynomialOfDegreeLE₂ R g D' a) :
    ∃ a', IsPolynomialOfDegreeLE₂ O g (D' + q * D) a' ∧ ∀ j, ‖(a * S ^ q) j - a' j‖ ≤ δ ^ q * (B ^ D' * (B ^ D) ^ q) := by
  obtain ⟨s, c, rfl, hs⟩ := ha.eq
  choose! b hb using hR
  refine ⟨∑ m ∈ s, (∑ i ∈ range q, b (c m) i * z ^ i) • ((∏ i ∈ m.support, g i ^ m i) * S ^ q), isPolynomialOfDegreeLE_sum _ (by positivity) fun m hm => ?_, fun j => ?_⟩
  · rw [← mul_smul_comm, sum_smul]
    refine ((isPolynomialOfDegreeLE_monomial m).le (hs m hm).2).mul (isPolynomialOfDegreeLE_sum _ (by positivity) fun i hi => ?_)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mem_range.1 hi).le
    rw [mul_smul, pow_add, ← smul_mul_assoc, ← _root_.smul_pow]
    exact (((h2.pow i).mul (h1.pow k)).smul ((hb _ (hs m hm).1).1 i)).le (le_of_eq (by push_cast; ring))
  · rw [sum_mul, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
    refine cs_sum _ (by positivity) fun m hm => ?_
    rw [smul_mul_assoc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_mul, norm_mul, Pi.mul_apply, norm_mul, Pi.pow_apply, norm_pow]
    exact mul_le_mul (hb _ (hs m hm).1).2 (mul_le_mul (cs_mon B1 hB m (hs m hm).2 j) (pow_le_pow_left₀ (norm_nonneg _) (cs_norm B1 hB (h1.mono hO le_rfl) j) _) (by positivity) (by positivity)) (by positivity) (by positivity)
theorem cs_holds : NormedConstantLemma := by
  intro p K _ _ _ _ _ π hp _ h0 h1 I J g ⟨B₀, hB₀⟩ E x n D S r hE hx hS hsum μ hμ y1
  have := Fact.mk hp
  have B1 : 1 ≤ max B₀ 1 := le_max_right _ _
  have hB : ∀ i j, ‖g i j‖ ≤ max B₀ 1 := fun i j => (hB₀ i j).trans (le_max_left _ _)
  generalize max B₀ 1 = B at B1 hB
  have hc := hE.1.1
  have hπ := hE.2.1
  by_cases μ0 : μ = 0
  · rw [μ0, zero_mul]; exact t1_base (zero_mem _)
  obtain ⟨ν, hν, ν0, ν1, z1⟩ := cs_nu hE.1 hπ h0 h1 y1
  have hκ : ν⁻¹ * μ ∈ E := mul_mem (inv_mem hν) hμ
  have hz : IsThinOver E (ν⁻¹ * (μ * x)) := mul_assoc ν⁻¹ μ x ▸ t0_smul hx hκ
  have hS2 : ∀ u, IsPolynomialOfDegreeLE₂ E g D ((ν⁻¹ * (μ * x)) • S u) := fun u => by rw [← mul_assoc, mul_smul]; exact IsPolynomialOfDegreeLE₂.smul (A := E.toSubring) (hS u).2.1 hκ
  have ex : x = (ν * μ⁻¹) * (ν⁻¹ * (μ * x)) := by field_simp
  have ey : μ * x = ν * (ν⁻¹ * (μ * x)) := by field_simp
  generalize ν⁻¹ * (μ * x) = z at z1 hz hS2 ex ey
  rw [ey]
  set O : Subring K := E.toSubring ⊓ integralCoefficientSubring K with hO
  set R := Subring.closure (insert z (O : Set K)) with hR
  set R' := Subring.closure (insert z (E.toSubring : Set K)) with hR'
  have πO : π ∈ O := ⟨hπ, h1.le⟩
  have OR : ∀ a ∈ O, a ∈ R := fun a ha => Subring.subset_closure (Set.mem_insert_of_mem _ ha)
  have zR : z ∈ R := Subring.subset_closure (Set.mem_insert _ _)
  have ER : ∀ a ∈ E, a ∈ R' := fun a ha => Subring.subset_closure (Set.mem_insert_of_mem _ ha)
  have RR : R ≤ R' := Subring.closure_mono (Set.insert_subset_insert fun a ha => ha.1)
  have R1 : R ≤ integralCoefficientSubring K := Subring.closure_le.2 (Set.insert_subset z1 fun a ha => ha.2)
  have EO : ∀ a ∈ E, ∃ m : ℕ, π ^ m * a ∈ O := fun a ha => (t0_small h1 a).exists.imp fun m hm => ⟨E.mul_mem (E.pow_mem hπ m) ha, hm.le⟩
  obtain ⟨L, hL⟩ := t1_loc R (OR π πO)
  have RL : ∀ a ∈ R', ∃ m : ℕ, π ^ m * a ∈ R := fun a ha => (hL a).1 ((Subring.closure_le (t := L)).2 (Set.insert_subset ((hL z).2 ⟨0, by simpa⟩) fun b hb => (hL b).2 ((EO b hb).imp fun m => OR _)) ha)
  have R2 : ∀ a ∈ R', ∀ b ∈ R', ∃ m : ℕ, π ^ m * a ∈ R ∧ π ^ m * b ∈ R := fun a ha b hb => by
    obtain ⟨m, hm⟩ := RL a ha; obtain ⟨k, hk⟩ := RL b hb
    exact ⟨k + m, by rw [pow_add, mul_assoc]; exact mul_mem (pow_mem (OR π πO) _) hm, by rw [add_comm, pow_add, mul_assoc]; exact mul_mem (pow_mem (OR π πO) _) hk⟩
  obtain ⟨w₁, w1O, w10, hw₁⟩ := cs_clear O (A := E) (fun c hc => (EO c hc).elim fun m hm => ⟨π ^ m, pow_mem πO m, pow_ne_zero _ h0, hm⟩) (a := Sum.elim S fun u => z • S u) (g := g) (d := D) (by rintro (u | u); exacts [(hS u).1, hS2 u])
  obtain ⟨w₂, w2R, w20, hw₂⟩ := cs_clear R (fun c hc => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hc
    have le : Subring.closure (insert x (E : Set K)) ≤ R' := Subring.closure_le.2 (Set.insert_subset (ex ▸ mul_mem (ER _ (mul_mem hν (inv_mem hμ))) (RR zR)) ER)
    by_cases b0 : b = 0
    · exact ⟨1, one_mem _, one_ne_zero, by simp [b0]⟩
    obtain ⟨m, h2, h3⟩ := R2 a (le ha) b (le hb)
    exact ⟨π ^ m * b, h3, mul_ne_zero (pow_ne_zero _ h0) b0, by rwa [mul_assoc, mul_div_cancel₀ _ b0]⟩) fun u => (hS u).2.2
  have wR : w₂ * w₁ ∈ R := mul_mem w2R (OR _ w1O)
  have hsum' : ∀ j, ∑ u, (w₂ • r u) j * (w₁ • S u) j = w₂ * w₁ := fun j => by
    have := congrFun hsum j
    rw [Finset.sum_apply, Pi.one_apply] at this
    rw [← mul_one (w₂ * w₁), ← this, mul_sum]; exact sum_congr rfl fun u _ => by simp; ring
  have w0 := mul_ne_zero w20 w10
  generalize w₂ * w₁ = w at wR hsum' w0
  obtain ⟨H, hH, t1⟩ := cs_inv hc hπ h0 h1 (cs_th hc hπ h0 h1 hz (RR wR)) w0
  have HR : H ∈ R' := (Subring.closure_le.2 (Set.insert_subset (RR wR) ER)) hH
  have tR : 1 - w * H ∈ R' := sub_mem (one_mem _) (mul_mem (RR wR) HR)
  have et : w * H = 1 - (1 - w * H) := by ring
  generalize 1 - w * H = t at t1 tR et
  obtain ⟨C, hσ1, hσ2⟩ := R2 H HR t tR
  have σO := pow_mem πO C
  have σ0 := pow_ne_zero C h0
  generalize π ^ C = σ at hσ1 hσ2 σO σ0
  refine cs_abs B1 hB hE fun ε e0 => ?_
  have pσ : 0 < ‖σ ^ 2‖ := norm_pos_iff.2 (pow_ne_zero _ σ0)
  have tp := tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  obtain ⟨m, hm1, hm2⟩ := ((tp.eventually ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ν) ν1).eventually (gt_mem_nhds pσ))).and
    ((tendsto_natCast_atTop_atTop.comp tp).eventually_ge_atTop (2 * D / ε : ℝ))).exists
  have hδ : 0 < ε ^ p ^ m / (B ^ D * B ^ D) := by positivity
  have δe : ε ^ p ^ m / (B ^ D * B ^ D) * (B ^ D * B ^ D) = ε ^ p ^ m := by field_simp
  generalize ε ^ p ^ m / (B ^ D * B ^ D) = δ at hδ δe
  obtain ⟨j, r1, r2⟩ := (tp.eventually ((exists_integral_expansion_norm_sub_le hc hπ h0 h1 hz z1 hδ).and (exists_integral_expansion_norm_sub_le hc hπ h0 h1 (cs_th hc hπ h0 h1 hz tR) t1.le hδ))).exists
  have q0 : 0 < p ^ j := pow_pos hp.pos j
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ t1
  obtain ⟨b, hb, o⟩ := r2 (∑ i ∈ range M, (t ^ p ^ j) ^ i) (Subring.sum_mem _ fun i _ => pow_mem (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) _) _)
  have cR : σ ^ p ^ j * ∑ i ∈ range (p ^ j), b i * t ^ i ∈ R := by
    rw [mul_sum]; refine R.sum_mem fun i hi => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (mem_range.1 hi).le
    convert mul_mem (OR _ (mul_mem (hb i) (pow_mem σO k))) (pow_mem hσ2 i) using 1
    rw [hk]; ring
  have o2 : ‖1 - (∑ i ∈ range (p ^ j), b i * t ^ i) * (w * H) ^ p ^ j‖ ≤ δ ^ p ^ j := by
    rw [et, sub_pow_char_pow, one_pow, show 1 - (∑ i ∈ range (p ^ j), b i * t ^ i) * (1 - t ^ p ^ j) = (t ^ p ^ j) ^ M + (∑ i ∈ range M, (t ^ p ^ j) ^ i - ∑ i ∈ range (p ^ j), b i * t ^ i) * (1 - t ^ p ^ j) by
      rw [sub_mul, geom_sum_mul_neg]; ring]
    refine t1_add ?_ ?_
    · rw [← pow_mul, mul_comm, pow_mul, norm_pow, norm_pow]; exact pow_le_pow_left₀ (by positivity) hM.le _
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (sub_mem (one_mem (integralCoefficientSubring K)) (pow_mem (show t ∈ integralCoefficientSubring K from t1.le) _))).trans o
  generalize ∑ i ∈ range (p ^ j), b i * t ^ i = c at cR o2
  have ηR := mul_mem (pow_mem (pow_mem zR (p ^ m)) (p ^ j)) (mul_mem cR (pow_mem hσ1 (p ^ j)))
  choose a ha using fun u => cs_key (D' := p ^ j * D) inf_le_right B1 hB hδ r1 (hw₁ (.inl u)) (by rw [smul_comm]; exact hw₁ (.inr u)) ((((hw₂ u).pow (p ^ j)).smul ηR).le (by push_cast; rfl))
  have ν' : ‖(ν ^ p ^ m / σ ^ 2) ^ p ^ j‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (by rwa [norm_div, div_lt_one pσ, norm_pow]) q0.ne'
  have BB : 1 ≤ B ^ D * B ^ D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ B1) (one_le_pow₀ B1)
  refine ⟨m + j, ∑ u, a u, (ν ^ p ^ m / σ ^ 2) ^ p ^ j, pow_mem (div_mem (pow_mem hν _) (pow_mem σO.1 _)) _, ν', isPolynomialOfDegreeLE_sum _ (by positivity) fun u _ => (ha u).1.le ?_, fun i => ?_⟩
  · simp only [Function.comp, div_le_iff₀ e0] at hm2
    have : (0 : ℝ) < p ^ j := by exact_mod_cast q0
    push_cast at hm2 ⊢; rw [pow_add]; nlinarith
  · have e : (ν * z) ^ p ^ (m + j) - (ν ^ p ^ m / σ ^ 2) ^ p ^ j * (∑ u, a u) i = (ν ^ p ^ m / σ ^ 2) ^ p ^ j * (((z ^ p ^ m) ^ p ^ j * (σ ^ 2) ^ p ^ j) * (1 - c * (w * H) ^ p ^ j) +
        ∑ u, ((((z ^ p ^ m) ^ p ^ j * (σ ^ p ^ j * c * (σ * H) ^ p ^ j)) • (w₂ • r u) ^ p ^ j * (w₁ • S u) ^ p ^ j) i - a u i)) := by
      have e2 : ∑ u, (((z ^ p ^ m) ^ p ^ j * (σ ^ p ^ j * c * (σ * H) ^ p ^ j)) • (w₂ • r u) ^ p ^ j * (w₁ • S u) ^ p ^ j) i = (z ^ p ^ m) ^ p ^ j * (σ ^ p ^ j * c * (σ * H) ^ p ^ j) * w ^ p ^ j := by
        rw [← hsum' i, sum_pow_char_pow, mul_sum]; exact sum_congr rfl fun u _ => by rw [smul_mul_assoc, ← mul_pow]; rfl
      rw [sum_sub_distrib, e2, Finset.sum_apply, pow_add, pow_mul, div_pow]
      simp only [mul_pow, sq]; field_simp; ring
    rw [e, norm_mul, pow_add, pow_mul ε, ← δe]
    refine (mul_le_of_le_one_left (norm_nonneg _) ν'.le).trans (t1_add ?_ (cs_sum _ (by positivity) fun u _ => ((ha u).2 i).trans (le_of_eq (by ring))))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (R1 (mul_mem (pow_mem (pow_mem zR _) _) (pow_mem (pow_mem (OR _ σO) _) _)))).trans (o2.trans (pow_le_pow_left₀ hδ.le (le_mul_of_one_le_right hδ.le BB) _))
end ProPGrothendieck.CurveTowers.U.V
