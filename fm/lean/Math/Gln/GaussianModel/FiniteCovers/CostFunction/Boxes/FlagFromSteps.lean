import Gln.GaussianModel.FiniteCovers.CostFunction.FourthMoments

noncomputable section
namespace FiniteCoverTheory.Cost
open GaussianFoundations GaussianFoundations.Flag MeasureTheory ProbabilityTheory Set

variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : GaussianFoundations.Flag α} {b η S : ℝ} {φ : ℝ → ℝ}

def Diffuse (y : GaussianFoundations.Flag α) : Prop := ∀ s t, s ≤ t → rk (y s) - rk (y t) ≤ t - s

theorem diffuse_of_gaussian {v : NNReal} (h : y.law = gaussianReal 0 v) (l : 1 / 4 ≤ (v : ℝ)) : Diffuse y := fun s t k => by
  rw [← law_Ici, ← law_Ici, ← measureReal_sdiff (Ici_subset_Ici.2 k) measurableSet_Ici, Ici_sdiff_Ici, h]
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 k) ?_
  rw [gaussianReal_apply _ (by rintro rfl; norm_num at l), ← Real.volume_Ico, ← setLIntegral_one]
  refine lintegral_mono fun x => ENNReal.ofReal_le_one.2 ((mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_))).trans ?_)
  · nlinarith [Real.two_le_pi]
  · exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))

theorem Diffuse.excess_le_of_diffuse_of_dist_le (h : Diffuse y) (p : 0 ≤ η) (d : dist y z ≤ η ^ 2) (t : ℝ) : exc (y t) (z t) ≤ 2 * η ∧ exc (z t) (y t) ≤ 2 * η := by
  rcases p.eq_or_lt with rfl | p
  · simp [show y = z by simpa using d]
  have key (a c : ℝ) (l : ∀ s ∈ Icc a (a + η), c - η ≤ dist (y s) (z s)) : c ≤ 2 * η := by
    have i := integrates_dist y z
    have := (setIntegral_ge_of_const_le_real measurableSet_Icc (by simp) l i.1.integrableOn).trans
      (setIntegral_le_integral i.1 (.of_forall fun _ => dist_nonneg))
    rw [i.2, Real.volume_real_Icc_of_le (by linarith)] at this
    nlinarith
  refine ⟨key t _ fun s m => ?_, key (t - η) _ fun s m => ?_⟩
  · linarith [excess_triangle₄ (y t) (y s) (z t), excess_of_ge₂ (y.antitone m.1), h _ _ m.1, m.2, excess_mono₃ (le_refl (y s)) (z.antitone m.1), excess_le_dist₂ (y s) (z s)]
  · have l : s ≤ t := by simpa using m.2
    linarith [excess_triangle₄ (z t) (y s) (y t), excess_of_ge₂ (y.antitone l), h _ _ l, m.1, excess_mono₃ (z.antitone l) (le_refl (y s)), excess_le_dist₂ (z s) (y s),
      dist_comm (y s) (z s)]

structure Rounds (b : ℝ) (φ : ℝ → ℝ) : Prop where
  score : Score φ
  le (x) : b ^ 2 * (φ x - x) ^ 2 ≤ 1 + x ^ 4

theorem Rounds.d2_le (h : Rounds b φ) (p : 0 < b) (one : rk (⊤ : α) = 1) (s : Size S y) : d2 (y.comp φ h.score) y ≤ (1 + S ^ 2) / b := by
  rw [le_div_iff₀' p]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, d2_comp_sq, ← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun x => by dsimp; positivity) ((integrable_const 1).fun_add s.integral_le.1) (.of_forall h.le)).trans ?_
  rw [integral_add (integrable_const 1) s.integral_le.1, integral_const, law_univ, one, one_smul]
  nlinarith [s.integral_le.2]

variable [CompleteSpace α] {A : ℝ → GaussianFoundations.Flag α}

def stairs (b : ℝ) (A : ℝ → GaussianFoundations.Flag α) : ℕ → GaussianFoundations.Flag α
  | 0 => const b
  | k + 1 => stairs b A k + b⁻¹ • A (b - k / b)

theorem exists_rounds {b : ℕ} (p : 0 < b) (h : ∀ t, d2 (A t) ((ind (y t)).shift (-1)) ≤ η) :
    ∃ φ, ∃ r : Rounds b φ, d2 (stairs b A (2 * b ^ 2)) (y.comp φ r.score) ≤ 2 * b * η := by
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast p
  have i0 : 0 < (b : ℝ)⁻¹ := by positivity
  have key (k : ℕ) : ∃ φ s, d2 (stairs b A k) (y.comp φ s) ≤ k / b * η ∧ (∀ x < b - (k / b : ℝ), φ x = b - k / b) ∧
      ∀ x ≥ b - (k / b : ℝ), |φ x - min x b| ≤ (b : ℝ)⁻¹ := by
    induction k with
    | zero => exact ⟨_, .const b, by simp [stairs], by simp, by simp +contextual⟩
    | succ k ih =>
      obtain ⟨φ, s, d, lo, hi⟩ := ih
      obtain ⟨s', e⟩ := ind_step y (b - k / b)
      have s' := (Score.mul i0.le).comp ((Score.add (-1)).comp s')
      have k0 : 0 ≤ (k / b : ℝ) := by positivity
      simp only [Nat.cast_succ, add_div, one_div]
      refine ⟨_, s.sum s', ?_, fun x l => ?_, fun x l => ?_⟩
      · rw [← comp_add_comp y s s' _ fun _ => rfl, add_mul]
        refine (d2_add_add_le ..).trans (add_le_add d ?_)
        convert mul_le_mul_of_nonneg_left (h (b - k / b)) i0.le using 1
        rw [← GaussianFoundations.Flag.d2_smul _ _ i0.le, e, shift, GaussianFoundations.Flag.comp_comp, GaussianFoundations.Flag.smul_eq (y.comp _ _) i0.le, GaussianFoundations.Flag.comp_comp]
      · rw [lo x (by linarith), ite_eq_right (by linarith)]; ring
      · split_ifs with c
        · simpa using hi x c
        · rw [lo x (not_le.1 c), min_eq_left (by linarith), abs_le]; constructor <;> linarith
  obtain ⟨φ, s, d, lo, hi⟩ := key (2 * b ^ 2)
  rw [show ((2 * b ^ 2 : ℕ) / b : ℝ) = 2 * b by push_cast; field_simp] at d lo hi
  refine ⟨φ, ⟨s, fun x => ?_⟩, d⟩
  have far (l : (b : ℝ) ^ 2 ≤ x ^ 2) (k : (φ x - x) ^ 2 ≤ x ^ 2) : (b : ℝ) ^ 2 * (φ x - x) ^ 2 ≤ 1 + x ^ 4 := by
    linarith [mul_le_mul l k (sq_nonneg _) (sq_nonneg _)]
  rcases lt_or_ge x (b - 2 * b) with l | l
  · exact far (by nlinarith) (by rw [lo x l]; nlinarith)
  have := hi x l
  rcases le_total x b with u | u
  · rw [min_eq_left u, ← one_div, le_div_iff₀' (by positivity)] at this
    have := pow_le_one₀ (n := 2) (by positivity) this
    rw [mul_pow, sq_abs] at this
    exact le_add_of_le_of_nonneg this (by positivity)
  · rw [min_eq_right u, abs_le] at this
    have i1 := inv_le_one_of_one_le₀ b1
    exact far (by gcongr) (sq_le_sq' (by linarith) (by linarith))

end FiniteCoverTheory.Cost
