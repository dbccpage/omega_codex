import Gln.GaussianModel.AllRanks.Chain.AdelicBalls
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

noncomputable section

namespace Grand

open MeasureTheory Filter Topology 𝔸 Matrix Real

@[ext] structure BallForms (n j : ℕ) where
  g : Matrix (Fin n) (Fin j) ℝ
  q : Matrix (Fin j) (Fin j) ℝ
  q' : Matrix (Fin n) (Fin n) ℝ
  rank_le : j ≤ n
  q_nonneg : q.PosSemidef
  q'_nonneg : q'.PosSemidef
  posDef : (q + gᵀ * g).PosDef

variable {n j : ℕ}

namespace BallForms

def gauss (q' : Matrix (Fin n) (Fin n) ℝ) : Measure (Euc (Fin n)) := ProbabilityTheory.multivariateGaussian 0 ((2 * π)⁻¹ • q')

instance (q' : Matrix (Fin n) (Fin n) ℝ) : ProbabilityTheory.IsGaussian (gauss q') := by unfold gauss; infer_instance

theorem charFun_gauss' {q' : Matrix (Fin n) (Fin n) ℝ} (h : q'.PosSemidef) (ξ : Euc (Fin n)) :
    charFun (gauss q') ξ = exp (-(ξ ⬝ᵥ q' *ᵥ ξ) / (4 * π)) := by
  rw [gauss, ProbabilityTheory.charFun_multivariateGaussian (h.smul (by positivity)), Complex.ofReal_exp]
  congr 1; simp [smul_mulVec]; ring

theorem charFun_gauss {q' : Matrix (Fin n) (Fin n) ℝ} (h : q'.PosSemidef) (ξ : Euc (Fin n)) :
    charFun (gauss q') ((2 * π) • ξ) = exp (-π * (ξ ⬝ᵥ q' *ᵥ ξ)) := by
  rw [charFun_gauss' h]; congr 2; simp [mulVec_smul]; field_simp; ring

@[simp] theorem gauss_zero : gauss (0 : Matrix (Fin n) (Fin n) ℝ) = .dirac 0 := Measure.ext_of_charFun <| funext fun ξ => by simp [charFun_gauss' .zero]

theorem gauss_one : gauss (1 : Matrix (Fin n) (Fin n) ℝ) = volume.withDensity fun v => .ofReal (exp (-π * ‖v‖ ^ 2)) := by
  have i : Integrable fun v : Euc (Fin n) => exp (-π * ‖v‖ ^ 2) :=
    .of_integral_ne_zero (by rw [GaussianFourier.integral_rexp_neg_mul_sq_norm pi_pos]; positivity)
  have := isFiniteMeasure_withDensity_ofReal i.2
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_gauss' .one, charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  convert (GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := π) pi_pos .I ξ).symm using 1
  · have : ξ ⬝ᵥ ξ = ‖ξ‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    simp [this]
  · congr with v; simp [Complex.exp_add, (exp_pos _).le, real_inner_comm, mul_comm Complex.I]

theorem map_gauss {q' : Matrix (Fin j) (Fin j) ℝ} (h : q'.PosSemidef) (A : Matrix (Fin n) (Fin j) ℝ) :
    (gauss q').map (toEuclideanLin A) = gauss (A * q' * Aᵀ) := by
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  have : charFun ((gauss q').map (toEuclideanLin A)) ξ = charFun (gauss q') (WithLp.toLp 2 (Aᵀ *ᵥ ξ)) := by
    rw [charFun_apply, charFun_apply, integral_map (toEuclideanLin A).continuous_of_finiteDimensional.aemeasurable (by fun_prop)]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_mulVec, mulVec_transpose]
  rw [this, charFun_gauss' h, charFun_gauss' (by simpa using h.mul_mul_conjTranspose_same A), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ A]
  simp only [mulVec_transpose]

theorem map_smul_gauss {q' : Matrix (Fin n) (Fin n) ℝ} (h : q'.PosSemidef) (a : ℝ) : (gauss q').map (a • ·) = gauss (a ^ 2 • q') := by
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_map_smul, charFun_gauss' h, charFun_gauss' (h.smul (sq_nonneg a))]
  simp [mulVec_smul, smul_mulVec, sq, mul_assoc]

theorem form_add_gram (q : Matrix (Fin j) (Fin j) ℝ) (g : Matrix (Fin n) (Fin j) ℝ) (t) :
    t ⬝ᵥ (q + gᵀ * g) *ᵥ t = t ⬝ᵥ q *ᵥ t + ‖WithLp.toLp 2 (g *ᵥ t)‖ ^ 2 := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec t gᵀ, vecMul_transpose, EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct, sq]

theorem posDef_add_gram_iff {q : Matrix (Fin j) (Fin j) ℝ} (h : q.PosSemidef) {g : Matrix (Fin n) (Fin j) ℝ} :
    (q + gᵀ * g).PosDef ↔ ∀ t, t ⬝ᵥ q *ᵥ t = 0 → g *ᵥ t = 0 → t = 0 := by
  rw [posDef_iff_dotProduct_mulVec, and_iff_right (h.1.add (by simpa using isHermitian_conjTranspose_mul_self g))]
  refine forall_congr' fun t => ?_
  have p : 0 ≤ t ⬝ᵥ q *ᵥ t := h.dotProduct_mulVec_nonneg t
  rw [star_trivial, form_add_gram, (add_nonneg p (sq_nonneg _)).lt_iff_ne', not_imp_not, add_eq_zero_iff_of_nonneg p (sq_nonneg _)]; simp

theorem eq_of_form_eq {A B : Matrix (Fin j) (Fin j) ℝ} (a : A.IsHermitian) (b : B.IsHermitian)
    (h : ∀ t : Fin j → ℤ, (fun i => (t i : ℝ)) ⬝ᵥ A *ᵥ (fun i => t i) = (fun i => (t i : ℝ)) ⬝ᵥ B *ᵥ fun i => t i) : A = B := by
  have key (i k) : A i i + A k k + 2 * A i k = B i i + B k k + 2 * B i k := by
    have e : (fun l => ((Pi.single i 1 + Pi.single k 1 : Fin j → ℤ) l : ℝ)) = Pi.single i 1 + Pi.single k 1 := by ext; simp [Pi.single_apply]
    have := h (Pi.single i 1 + Pi.single k 1)
    rw [e] at this
    have a := a.apply i k; have b := b.apply i k
    simp [mulVec_add] at this a b; linarith
  ext i k; linarith [key i k, key i i, key k k]

variable (F : BallForms n j)

def pos : (Fin j → ℝ) →ₗ[ℝ] Euc (Fin n) := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ F.g.mulVecLin

theorem pos_apply (t) : F.pos t = WithLp.toLp 2 (F.g *ᵥ t) := rfl

def quad (t : Fin j → ℝ) : ℝ := t ⬝ᵥ F.q *ᵥ t

def m (t : Fin j → ℝ) (f : Euc (Fin n) → ℝ) : ℝ := exp (-π * F.quad t) * ∫ v, f (F.pos t + v) ∂gauss F.q'

theorem zero_le_quad (t) : 0 ≤ F.quad t := F.q_nonneg.dotProduct_mulVec_nonneg t

theorem eq_zero_of_quad {t} (a : F.quad t = 0) (b : F.g *ᵥ t = 0) : t = 0 := (posDef_add_gram_iff F.q_nonneg).1 F.posDef t a b

def flow (a : ℝ) : BallForms n j := ⟨F.g, exp (-2 * a) • F.q, exp (2 * a) • F.q', F.rank_le, F.q_nonneg.smul (exp_pos _).le, F.q'_nonneg.smul (exp_pos _).le,
  (posDef_add_gram_iff (F.q_nonneg.smul (exp_pos _).le)).2 fun t h => F.eq_zero_of_quad (by simpa [smul_mulVec, quad] using h)⟩

def act (h : GL (Fin n) ℝ) : BallForms n j := ⟨h.1 * F.g, F.q, h.1 * F.q' * h.1ᵀ, F.rank_le, F.q_nonneg, by simpa using F.q'_nonneg.mul_mul_conjTranspose_same h.1,
  (posDef_add_gram_iff F.q_nonneg).2 fun t a b => F.eq_zero_of_quad a (mulVec_injective_of_isUnit h.isUnit (by simpa using b))⟩

def block : Matrix (Fin j ⊕ Fin n) (Fin j ⊕ Fin n) ℝ := fromBlocks F.q F.gᵀ (-F.g) F.q'

theorem exists_sq_le : ∃ C > 0, ∀ t, ‖t‖ ^ 2 ≤ C * (F.quad t + ‖F.pos t‖ ^ 2) := by
  let f (t : Fin j → ℝ) := t ⬝ᵥ (F.q + F.gᵀ * F.g) *ᵥ t
  obtain ⟨c, p, h⟩ := (isCompact_sphere (0 : Fin j → ℝ) 1).exists_forall_le' (f := f) (a := 0) (by fun_prop)
    fun t m => F.posDef.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨t, m⟩)
  refine ⟨c⁻¹, inv_pos.2 p, fun t => ?_⟩
  obtain rfl | z := eq_or_ne t 0
  · simp [quad]
  have := h (‖t‖⁻¹ • t) (by simp [norm_smul, z])
  simp only [f, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, le_inv_mul_iff₀ (norm_pos_iff.2 z)] at this
  rw [form_add_gram] at this
  rw [le_inv_mul_iff₀ p]; exact this.trans_eq' (by ring)

theorem exists_weight_le {β : ℝ} (h : 0 < β) (k : ℕ) :
    ∃ C > 0, ∀ t w, exp (-β * F.quad t) * (1 + ‖t‖) ^ k ≤ C * ((1 + ‖F.pos t + w‖) * (1 + ‖w‖)) ^ (2 * k) := by
  obtain ⟨C, c, b⟩ := F.exists_sq_le
  set γ := β / (k + 1)
  have g : 0 < γ := by positivity
  refine ⟨((2 + C) * (1 + γ⁻¹)) ^ k, by positivity, fun t w => ?_⟩
  have q := F.zero_le_quad t
  have A : 1 + ‖t‖ ≤ (2 + C) * ((1 + F.quad t) * (1 + ‖F.pos t‖) ^ 2) := calc
    _ ≤ (2 + C) * (1 + F.quad t + ‖F.pos t‖ ^ 2) := by nlinarith [b t, sq_nonneg (‖t‖ - 1), norm_nonneg t, sq_nonneg ‖F.pos t‖]
    _ ≤ _ := by gcongr; nlinarith [norm_nonneg (F.pos t), mul_nonneg q (norm_nonneg (F.pos t)), mul_nonneg q (sq_nonneg ‖F.pos t‖)]
  have B : 1 + F.quad t ≤ (1 + γ⁻¹) * exp (γ * F.quad t) := by
    grw [← add_one_le_exp]; nlinarith [inv_mul_cancel_left₀ g.ne' (F.quad t), inv_pos.2 g, mul_nonneg g.le q]
  have D : 1 + ‖F.pos t‖ ≤ (1 + ‖F.pos t + w‖) * (1 + ‖w‖) := by
    nlinarith [norm_le_add_norm_add (F.pos t) w, mul_nonneg (norm_nonneg (F.pos t + w)) (norm_nonneg w)]
  have E : exp (-β * F.quad t) ≤ exp (-(γ * F.quad t)) ^ k := by
    rw [← exp_nat_mul, exp_le_exp, show β = γ * (k + 1) from (div_mul_cancel₀ _ (by positivity)).symm]; nlinarith [mul_nonneg g.le q]
  grw [E, A, B, D]
  rw [pow_mul, ← mul_pow, ← mul_pow, exp_neg]; apply le_of_eq; congr 1; field_simp

theorem integrable_moment (q' : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Integrable (fun v => (1 + ‖v‖) ^ k) (gauss q') := by
  have := ((memLp_const (1 : ℝ)).add (ProbabilityTheory.IsGaussian.memLp_id (gauss q') k (by simp)).norm).integrable_norm_pow'
  exact this.congr (.of_forall fun v => by simp [abs_of_nonneg (by positivity : 0 ≤ 1 + ‖v‖)])

end BallForms

end Grand
