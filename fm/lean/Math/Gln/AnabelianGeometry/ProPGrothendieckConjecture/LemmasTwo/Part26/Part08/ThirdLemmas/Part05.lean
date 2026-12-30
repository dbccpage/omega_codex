import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open scoped IntermediateField.algebraAdjoinAdjoin
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w G : AbsoluteValue F ℝ} {u y : F} {c : Qb p}
def coeffNormSum₂ (q : (Qb p)[X]) : ℝ := ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖
def rtE (y u : F) (Φ : (Qb p)[X][X]) : F := eval₂ (aeval y : (Qb p)[X] →ₐ[Qb p] F).toRingHom u Φ
theorem coeffNormSum_nonneg (q : (Qb p)[X]) : 0 ≤ coeffNormSum₂ q := Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem norm_eval_le_coeffNormSum (q : (Qb p)[X]) (c1 : ‖c‖ ≤ 1) : ‖q.eval c‖ ≤ coeffNormSum₂ q := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) c1)
theorem val_pow_sub_algebraMap_pow_le (h : NormalizedValueCondition p w) (ly : w y ≤ 1) (c1 : ‖c‖ ≤ 1) (k : ℕ) : w (y ^ k - algebraMap _ F c ^ k) ≤ w (y - algebraMap _ F c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : y ^ (k + 1) - algebraMap _ F c ^ (k + 1) = y ^ k * (y - algebraMap _ F c) + (y ^ k - algebraMap _ F c ^ k) * algebraMap _ F c := by ring
    rw [e]
    refine (h.1 _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      exact mul_le_of_le_one_left (w.nonneg _) (pow_le_one₀ (w.nonneg _) ly)
    · rw [map_mul, h.2]
      exact (mul_le_of_le_one_right (w.nonneg _) c1).trans ih
theorem val_aeval_sub_eval_le_coeffNormSum_mul (h : NormalizedValueCondition p w) (ly : w y ≤ 1) (c1 : ‖c‖ ≤ 1) (q : (Qb p)[X]) : w (aeval y q - algebraMap _ F (q.eval c)) ≤ coeffNormSum₂ q * w (y - algebraMap _ F c) := by
  rw [aeval_eq_sum_range, eval_eq_sum_range, map_sum, ← Finset.sum_sub_distrib, coeffNormSum₂, Finset.sum_mul]
  refine (w.sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Algebra.smul_def, map_mul, map_pow, ← mul_sub, map_mul, h.2]
  exact mul_le_mul_of_nonneg_left (val_pow_sub_algebraMap_pow_le h ly c1 k) (norm_nonneg _)
theorem val_sub_aeval_map_le_sum_coeffNormSum_mul (h : NormalizedValueCondition p w) (lu : w u ≤ 1) (ly : w y ≤ 1) (c1 : ‖c‖ ≤ 1) (Φ : (Qb p)[X][X]) :
    w (rtE y u Φ - aeval u (Φ.map (evalRingHom c))) ≤ (∑ i ∈ Finset.range (Φ.natDegree + 1), coeffNormSum₂ (Φ.coeff i)) * w (y - algebraMap _ F c) := by
  rw [rtE, eval₂_eq_sum_range, aeval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (w.sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [coeff_map, coe_evalRingHom, Algebra.smul_def, ← sub_mul, map_mul, map_pow]
  exact (mul_le_of_le_one_right (w.nonneg _) (pow_le_one₀ (w.nonneg _) lu)).trans (val_aeval_sub_eval_le_coeffNormSum_mul h ly c1 _)
theorem norm_coeff_le_val_aeval (g : LiesOverDiscBoundary p G u) (cf : ∀ P : (Qb p)[X], G (aeval u P) < 1 → ∀ i, ‖P.coeff i‖ < 1) (P : (Qb p)[X]) (i : ℕ) : ‖P.coeff i‖ ≤ G (aeval u P) := by
  by_contra o
  rw [not_le] at o
  have l0 : P.coeff i ≠ 0 := fun z => by
    rw [z, norm_zero] at o
    exact (G.nonneg _).not_gt o
  have := cf (C (P.coeff i)⁻¹ * P) (by
    rw [map_mul, aeval_C, map_mul, g.1.2, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 l0), mul_one]
    exact o) i
  rw [coeff_C_mul, inv_mul_cancel₀ l0, norm_one] at this
  exact this.false
theorem le_one_of_liesOverDiscRadiusGe {r : ℝ} (h : LiesOverDiscRadiusGe p w u r) : r ≤ 1 := by
  have := h.2.2.2 0
  rw [map_zero, sub_zero] at this
  exact this.trans h.2.1
theorem gs_aeval_mul_pow_le_abs_aeval (g : LiesOverDiscBoundary p G u) {r : ℝ} (h : LiesOverDiscRadiusGe p w u r) (P : (Qb p)[X]) : G (aeval u P) * r ^ P.natDegree ≤ w (aeval u P) := by
  have key : ∀ s : Multiset (Qb p), G (s.map fun z => u - algebraMap _ F z).prod * r ^ s.card ≤ w (s.map fun z => u - algebraMap _ F z).prod := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, pow_succ', mul_mul_mul_comm]
      refine mul_le_mul ?_ ih (mul_nonneg (G.nonneg _) (pow_nonneg h.2.2.1.le _)) (w.nonneg _)
      rw [g.2]
      rcases le_or_gt ‖z‖ 1 with l | l
      · rw [max_eq_left l, one_mul]
        exact h.2.2.2 z
      · rw [max_eq_right l.le, abs_sub_eq_norm_of_lt h.1 (h.2.1.trans_lt l)]
        exact mul_le_of_le_one_right (norm_nonneg _) (le_one_of_liesOverDiscRadiusGe h)
  have e : aeval u P = algebraMap _ F P.leadingCoeff * (P.roots.map fun z => u - algebraMap _ F z).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    rw [map_mul, aeval_C, aeval_prod_X_sub_C_multiset]
  rw [e, map_mul, map_mul, g.1.2, h.1.2, (IsAlgClosed.splits P).natDegree_eq_card_roots, mul_assoc]
  exact mul_le_mul_of_nonneg_left (key _) (norm_nonneg _)
theorem exists_relation_coeff_span_one (ty : Transcendental (Qb p) y) (au : IsAlgebraic (Qb p)⟮y⟯ u) : ∃ (Φ : (Qb p)[X][X]) (a : ℕ →₀ (Qb p)[X]), rtE y u Φ = 0 ∧ (a.sum fun i q => q * Φ.coeff i) = 1 := by
  obtain ⟨f, f0, hf⟩ := (IsFractionRing.isAlgebraic_iff (Algebra.adjoin (Qb p) {y}) (Qb p)⟮y⟯ F).2 au
  let e := Polynomial.algEquivOfTranscendental (Qb p) y ty
  have key : ∀ b, aeval y (e.symm b) = (b : F) := fun b => by
    have := congrArg Subtype.val (e.apply_symm_apply b)
    rwa [Polynomial.algEquivOfTranscendental_apply, ← Subalgebra.aeval_coe] at this
  have z0 : f.map (e.symm : _ →+* (Qb p)[X]) ≠ 0 := (Polynomial.map_ne_zero_iff e.symm.injective).2 f0
  have E0 : rtE y u (f.map (e.symm : _ →+* (Qb p)[X])) = 0 := by
    rw [rtE, eval₂_map, ← hf, aeval_def]
    congr 1
    exact RingHom.ext key
  generalize f.map (e.symm : _ →+* (Qb p)[X]) = Φ₀ at z0 E0
  have dv : ∀ i, Submodule.IsPrincipal.generator (Ideal.span (Set.range Φ₀.coeff)) ∣ Φ₀.coeff i := fun i =>
    (Submodule.IsPrincipal.mem_iff_generator_dvd _).1 (Ideal.subset_span ⟨i, rfl⟩)
  have gm := Submodule.IsPrincipal.generator_mem (Ideal.span (Set.range Φ₀.coeff))
  generalize Submodule.IsPrincipal.generator (Ideal.span (Set.range Φ₀.coeff)) = g at dv gm
  obtain ⟨Φ, hΦ⟩ := (C_dvd_iff_dvd_coeff g Φ₀).2 dv
  have g0 : g ≠ 0 := fun o => z0 (by rw [hΦ, o, C_0, zero_mul])
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 gm
  refine ⟨Φ, a, ?_, mul_left_cancel₀ g0 ?_⟩
  · rw [hΦ, rtE, eval₂_mul, eval₂_C] at E0
    exact (mul_eq_zero.1 E0).resolve_left fun o => g0 (transcendental_iff.1 ty g o)
  · rw [mul_one, Finsupp.mul_sum]
    refine Eq.trans (Finsupp.sum_congr fun i _ => ?_) ha
    rw [hΦ, coeff_C_mul, smul_eq_mul]
    ring
theorem exists_pos_le_norm_eval_coeff (Φ : (Qb p)[X][X]) (a : ℕ →₀ (Qb p)[X]) (ha : (a.sum fun i q => q * Φ.coeff i) = 1) : ∃ μ > (0 : ℝ), ∀ c : Qb p, ‖c‖ ≤ 1 → ∃ i, μ ≤ ‖(Φ.coeff i).eval c‖ := by
  have S0 : 0 ≤ ∑ i ∈ a.support, coeffNormSum₂ (a i) := Finset.sum_nonneg fun _ _ => coeffNormSum_nonneg _
  refine ⟨(1 + ∑ i ∈ a.support, coeffNormSum₂ (a i))⁻¹, inv_pos.2 (by positivity), fun c c1 => ?_⟩
  by_contra o
  push Not at o
  have e := congrArg (eval c) ha
  rw [Finsupp.sum, eval_finsetSum, eval_one] at e
  have b : (1 : ℝ) ≤ ∑ i ∈ a.support, coeffNormSum₂ (a i) * (1 + ∑ i ∈ a.support, coeffNormSum₂ (a i))⁻¹ := by
    calc (1 : ℝ) = ‖(1 : Qb p)‖ := norm_one.symm
      _ = ‖∑ i ∈ a.support, eval c (a i * Φ.coeff i)‖ := by rw [e]
      _ ≤ ∑ i ∈ a.support, ‖eval c (a i * Φ.coeff i)‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [eval_mul, norm_mul]
        exact mul_le_mul (norm_eval_le_coeffNormSum _ c1) (o i).le (norm_nonneg _) (coeffNormSum_nonneg _)
  rw [← Finset.sum_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at b
  linarith
theorem radiiStatement_of_first_hypothesis (h1 : H1) : RadiiStatement := by
  intro p _ F _ _ u L t al uL fg y hy ty _
  have hm := (h1 p F u L t al uL fg).1
  obtain ⟨G, g, cf⟩ := exists_gs_norm_coeff_lt_one t al
  obtain ⟨Φ, a, E0, ha⟩ := exists_relation_coeff_span_one ty ((ProTwoSectionsEllipticCurve.isAlgebraic_adjoin_of_transcendental₃ t al ty).isAlgebraic u)
  obtain ⟨μ, μ0, hμ⟩ := exists_pos_le_norm_eval_coeff Φ a ha
  have C0 : 0 ≤ ∑ i ∈ Finset.range (Φ.natDegree + 1), coeffNormSum₂ (Φ.coeff i) := Finset.sum_nonneg fun _ _ => coeffNormSum_nonneg _
  generalize hC : ∑ i ∈ Finset.range (Φ.natDegree + 1), coeffNormSum₂ (Φ.coeff i) = K at C0
  refine ⟨Φ.natDegree, min 1 (μ / (1 + K)), lt_min one_pos (div_pos μ0 (by positivity)), fun w r iv => ?_⟩
  have r1 := le_one_of_liesOverDiscRadiusGe iv
  have r0 := iv.2.2.1
  have ly := hm w iv.1 iv.2.1 y hy
  refine ⟨iv.1, ly, mul_pos (lt_min one_pos (div_pos μ0 (by positivity))) (pow_pos r0 _), fun c => ?_⟩
  rcases le_or_gt ‖c‖ 1 with c1 | c1
  · obtain ⟨i, hi⟩ := hμ c c1
    have b1 := val_sub_aeval_map_le_sum_coeffNormSum_mul iv.1 iv.2.1 ly c1 Φ
    rw [E0, zero_sub, w.map_neg, hC] at b1
    have b2 := gs_aeval_mul_pow_le_abs_aeval g iv (Φ.map (evalRingHom c))
    have b3 := norm_coeff_le_val_aeval g cf (Φ.map (evalRingHom c)) i
    rw [coeff_map, coe_evalRingHom] at b3
    have b4 : r ^ Φ.natDegree ≤ r ^ (Φ.map (evalRingHom c)).natDegree := pow_le_pow_of_le_one r0.le r1 natDegree_map_le
    have b5 : μ * r ^ Φ.natDegree ≤ (1 + K) * w (y - algebraMap _ F c) :=
      calc μ * r ^ Φ.natDegree ≤ G (aeval u (Φ.map (evalRingHom c))) * r ^ (Φ.map (evalRingHom c)).natDegree :=
            mul_le_mul (hi.trans b3) b4 (pow_nonneg r0.le _) (G.nonneg _)
        _ ≤ K * w (y - algebraMap _ F c) := b2.trans b1
        _ ≤ (1 + K) * w (y - algebraMap _ F c) := mul_le_mul_of_nonneg_right (by linarith) (w.nonneg _)
    calc min 1 (μ / (1 + K)) * r ^ Φ.natDegree ≤ μ / (1 + K) * r ^ Φ.natDegree := mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg r0.le _)
      _ = μ * r ^ Φ.natDegree / (1 + K) := by ring
      _ ≤ w (y - algebraMap _ F c) := by
        rw [div_le_iff₀' (by positivity)]
        exact b5
  · rw [abs_sub_eq_norm_of_lt iv.1 (ly.trans_lt c1)]
    calc min 1 (μ / (1 + K)) * r ^ Φ.natDegree ≤ 1 * 1 := mul_le_mul (min_le_left _ _) (pow_le_one₀ r0.le r1) (pow_nonneg r0.le _) zero_le_one
      _ ≤ ‖c‖ := by rw [one_mul]; exact c1.le
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
