import Gln.GaussianModel.FiniteCovers.Converse.Tubes.QuotientFlags
import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Defs

noncomputable section
namespace FiniteCoverTheory.Converse.Tubes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set

def stairs (h : ℝ) (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ .range n, if (k + 1 : ℕ) * h ≤ x then h else 0

theorem stairs_mem {h x : ℝ} (p : 0 ≤ h) (q : 0 ≤ x) (n : ℕ) :
    (n * h ≤ x → stairs h n x = n * h) ∧ stairs h n x ∈ Icc 0 x ∧ min x (n * h) ≤ stairs h n x + h := by
  induction n with
  | zero => simp [stairs, p, q]
  | succ n ih => rw [stairs, Finset.sum_range_succ, ← stairs, Nat.cast_succ, add_one_mul]; grind

theorem pair_mem {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : GaussianFoundations.Flag α} {R h : ℝ} {n : ℕ} (one : rk (⊤ : α) = 1)
    (a : y.LawSupportedIn (Icc (-R) R)) (b : z.LawSupportedIn (Icc (-R) R)) (p : 0 ≤ h) (e : n * h = 2 * R) :
    |pair y z + R * (y.mean + z.mean + R) - ∑ k ∈ .range n, ∑ l ∈ .range n, h ^ 2 * rk (y ((k + 1 : ℕ) * h - R) ⊓ z ((l + 1 : ℕ) * h - R))| ≤
      4 * R * h := by
  let U (k l : ℕ) : Set (ℝ × ℝ) := {q | (k + 1 : ℕ) * h - R ≤ q.1 ∧ (l + 1 : ℕ) * h - R ≤ q.2}
  have m (k l) : MeasurableSet (U k l) := (measurable_fst measurableSet_Ici).inter (measurable_snd measurableSet_Ici)
  have i (k l) : Integrable ((U k l).indicator fun _ => h ^ 2) (joint y z) := (integrable_const _).indicator (m k l)
  have j (k) := integrable_finsetSum (.range n) fun l _ => i k l
  have := norm_integral_le_of_norm_le_const (μ := joint y z) (C := 4 * R * h)
    (f := fun q => (q.1 + R) * (q.2 + R) - ∑ k ∈ .range n, ∑ l ∈ .range n, (U k l).indicator (fun _ => h ^ 2) q) (by
      filter_upwards [ae_fst y z a, ae_snd y z b] with q a b
      obtain ⟨-, s, s'⟩ := stairs_mem (x := q.1 + R) p (by linarith [a.1]) n
      obtain ⟨-, t, t'⟩ := stairs_mem (x := q.2 + R) p (by linarith [b.1]) n
      rw [min_eq_left (by linarith [a.2, b.2])] at s' t'
      rw [show ∑ k ∈ .range n, ∑ l ∈ .range n, (U k l).indicator (fun _ => h ^ 2) q = stairs h n (q.1 + R) * stairs h n (q.2 + R) by
        simp only [stairs, Finset.sum_mul_sum, ite_zero_mul_ite_zero, indicator_apply, U, mem_ofPred, sub_le_iff_le_add, sq]]
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [s.1, s.2, t.1, t.2, a.1, a.2, b.1, b.2])
  have I : Integrable (fun q : ℝ × ℝ => (q.1 + R) * (q.2 + R)) (joint y z) :=
    ((memLp_fst y z).add (memLp_const R)).integrable_mul ((memLp_snd y z).add (memLp_const R))
  rw [integral_sub I (integrable_finsetSum _ fun k _ => j k), integral_finsetSum _ fun k _ => j k,
    integral_quad y z 0 1 0 R R (R ^ 2)] at this
  simp only [integral_finsetSum _ fun l _ => i _ l, integral_indicator_const _ (m _ _)] at this
  simp only [U, joint_and, joint_univ, one, mul_one, smul_eq_mul, mul_comm _ (h ^ 2)] at this
  exact le_of_eq_of_le (congrArg abs (by ring)) this

variable {L : Lin} [World L] [Sheaves L] [Places L] {y z : L.SubspaceFlag} {R H ε : ℝ}

theorem cost_pair_redMap_sub_bound (r : 0 < R) (e : 0 < ε) (a : y.LawSupportedIn (Icc (-R) R)) (b : z.LawSupportedIn (Icc (-R) R)) (cheap : ∀ t, Bdl (y t) ∧ ht (y t) ≤ H)
    (c : z.In (Neutral ·)) : HasTotalLengthLeCost (4 * R ^ 2 * H) fun v a => pair (y.map (redMap v a)) (z.map (redMap v a)) - pair y z - ε := by
  obtain ⟨n, l⟩ := exists_nat_gt (16 * R ^ 2 / ε)
  have p : (0 : ℝ) < n := lt_trans (by positivity) l
  have one (s t) := ((cost_lengthBound_inf (cheap s).1 (c t).1).le (K := H) (by
    linarith [(cheap s).2, (c t).2, ht_nonneg (Bdl.inf (cheap s).1 (c t).1), ht_nonneg (Bdl.sup (cheap s).1 (c t).1)])).const_mul (sq_nonneg (2 * R / n))
  refine (HasTotalLengthLeCost.sum (s := .range n) fun k _ => HasTotalLengthLeCost.sum (s := .range n) fun l _ =>
    one ((k + 1 : ℕ) * (2 * R / n) - R) ((l + 1 : ℕ) * (2 * R / n) - R)).mono (le_of_eq (by simp; field)) fun v _ d _ => ?_
  have A := abs_le.1 (pair_mem (n := n) (h := 2 * R / n) (by simp) a b (by positivity) (by field))
  have B := abs_le.1 (pair_mem (n := n) (h := 2 * R / n) (by simp) (a.map (redMap v d)) (b.map (redMap v d)) (by positivity) (by field))
  have : 8 * R * (2 * R / n) ≤ ε := by rw [div_lt_iff₀ e] at l; rw [← mul_div_assoc, div_le_iff₀ p]; linarith
  simp only [(isSpec_redMap v d).mean, map_apply, redMap_apply] at B
  simp only [mul_sub, Finset.sum_sub_distrib]; linarith

theorem cost_norm_sq_add_redMap_bound (B : ℝ) (e : 0 < ε) : ∃ C > 0, ∀ {y z : L.SubspaceFlag} {R H : ℝ}, 1 ≤ R → y.LawSupportedIn (Icc (-R) R) → (∀ t, Bdl (y t) ∧ ht (y t) ≤ H) →
    z.In (Neutral ·) → z.MomentLE B → ‖y + z‖ ≤ ε → HasTotalLengthLeCost (C * R ^ 2 * H) fun v a => ‖y.map (redMap v a) + z.map (redMap v a)‖ ^ 2 - 14 * ε ^ 2 := by
  obtain ⟨b, one, l⟩ : ∃ b ≥ 1, B ≤ (b * ε) ^ 2 := ⟨1 + √B / ε, by simp; positivity, (Real.sqrt_le_left (by positivity)).1 (by field_simp; linarith)⟩
  refine ⟨16 * b ^ 2, by positivity, fun {y z R H} r a cheap c m small => ?_⟩
  have near := d2_cut_le m (by linarith) e.le l
  refine ((cost_pair_redMap_sub_bound (R := R * b) (by positivity) (pow_pos e 2) (a.mono (Icc_subset_Icc (by nlinarith) (by nlinarith)))
    ((lawSupportedIn_cut (b := b) (by linarith) z).mono (Icc_subset_Icc (by nlinarith) (by nlinarith))) cheap
    (c.comp (isLat_class _) _)).const_mul zero_le_four).mono (le_of_eq (by ring)) fun v _ d _ => ?_
  have s := isSpec_redMap v d
  have A := le_of_abs_le ((abs_norm_sub_le _ _).trans ((d2_add_le (cut b z) z y).trans near))
  have B := neg_le_of_abs_le ((abs_norm_sub_le _ _).trans ((d2_add_le _ _ (y.map (redMap v d))).trans ((s.d2_le _ _).trans near)))
  simp only [add_comm _ y, add_comm _ (y.map _)] at A B
  have C := Flag.norm_add_sq (y.map (redMap v d)) ((cut b z).map (redMap v d))
  rw [s.norm, s.norm] at C
  linarith [Flag.norm_add_sq y (cut b z), pow_le_pow_left₀ (Flag.norm_nonneg _) (show ‖y + cut b z‖ ≤ 2 * ε by linarith) 2,
    pow_le_pow_left₀ (Flag.norm_nonneg _) (neg_le_sub_iff_le_add.1 B) 2, sq_nonneg (‖y.map (redMap v d) + (cut b z).map (redMap v d)‖ - ε)]

end FiniteCoverTheory.Converse.Tubes
