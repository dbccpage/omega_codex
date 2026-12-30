import Gln.GaussianModel.AllRanks.Chain.SmoothedBall
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Poisson

noncomputable section

namespace Grand.Chain.SmoothedBallAction

open MeasureTheory Filter Topology Set Real BallForms
open Matrix hiding vec
open GaussianFoundations.HeckeCharacters₂ (ec additiveCharacter_add₂ pt hat)
open scoped FourierTransform SchwartzMap

variable {n : ℕ} {F F' : BallForms n n} {S P : Matrix (Fin n) (Fin n) ℝ} {f : Euc (Fin n) → ℂ}

def kernel (F : BallForms n n) (t : Fin n → ℝ) (f : Euc (Fin n) → ℂ) : ℂ := exp (-π * F.quad t) * ∫ v, f (F.pos t + v) ∂gauss F.q'

theorem fourierChar_coe_eq_ec (x) : (𝐞 x : ℂ) = ec x := rfl

theorem integral_ec_gauss (h : S.PosSemidef) (x : Fin n → ℝ) : ∫ v, ec (x ⬝ᵥ v) ∂gauss S = exp (-π * (x ⬝ᵥ S *ᵥ x)) := by
  rw [← charFun_gauss h (WithLp.toLp 2 x), charFun_apply]; simp [ec, EuclideanSpace.inner_eq_star_dotProduct]

theorem integral_toLp (f : Euc (Fin n) → ℂ) : ∫ v, f v = ∫ x : Fin n → ℝ, f (WithLp.toLp 2 x) :=
  ((PiLp.volume_preserving_toLp (Fin n)).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding f).symm

open MatrixOrder in
theorem integral_gauss (h : S.PosSemidef) (e : S * P = 1) (c : Continuous f) :
    ∫ v, f v ∂gauss S = √P.det * ∫ x : Fin n → ℝ, exp (-π * (x ⬝ᵥ P *ᵥ x)) * f (WithLp.toLp 2 x) := by
  obtain ⟨A, rfl : S = A * Aᵀ⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 h.nonneg
  have o : Aᵀ * P * A = 1 := mul_eq_one_comm.1 ((Matrix.mul_assoc A Aᵀ P).symm.trans e)
  have d : A.det ^ 2 * P.det = 1 := by simpa [sq] using congrArg det e
  have z : A.det ≠ 0 := fun z => by simp [z] at d
  have := integral_map (μ := volume) (toLin' A).continuous_of_finiteDimensional.aemeasurable
    (f := fun x : Fin n → ℝ => exp (-π * (x ⬝ᵥ P *ᵥ x)) * f (WithLp.toLp 2 x)) (Continuous.aestronglyMeasurable (by fun_prop))
  rw [map_matrix_volume_pi_eq_smul_volume_pi z, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at this
  rw [eq_inv_of_mul_eq_one_right d, ← inv_pow, sqrt_sq_eq_abs, ← Complex.real_smul, this, show A * Aᵀ = A * 1 * Aᵀ by simp, ← map_gauss .one,
    integral_map (LinearMap.continuous_of_finiteDimensional _).aemeasurable c.aestronglyMeasurable, gauss_one,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), integral_toLp]
  congr with x
  rw [toLin'_apply, ENNReal.toReal_ofReal (exp_pos _).le, show A *ᵥ x ⬝ᵥ P *ᵥ A *ᵥ x = x ⬝ᵥ (Aᵀ * P * A) *ᵥ x by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose], o, one_mulVec, EuclideanSpace.real_norm_sq_eq]
  simp only [sq]; rfl

theorem kernel_fourier (F : BallForms n n) (t) (h : 𝓢(Euc (Fin n), ℂ)) :
    kernel F t (𝓕 h : 𝓢(_, ℂ)) = ∫ ξ : Euc (Fin n), exp (-π * F.quad t) * (exp (-π * (ξ ⬝ᵥ F.q' *ᵥ ξ)) * (ec (-(ξ ⬝ᵥ F.g *ᵥ t)) * h ξ)) := by
  have e (u) : (𝓕 h : 𝓢(_, ℂ)) u = ∫ ξ : Euc (Fin n), ec (-(ξ ⬝ᵥ u)) * h ξ := by
    simp only [SchwartzMap.fourier_coe, fourier_eq, Circle.smul_def, fourierChar_coe_eq_ec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, smul_eq_mul]
  simp only [kernel, e]
  rw [integral_const_mul, integral_integral_swap]
  · congr 2 with ξ
    have := integral_ec_gauss F.q'_nonneg (-ξ)
    simp only [WithLp.ofLp_neg, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg] at this
    rw [← this, ← integral_mul_const]; simp only [pos_apply, WithLp.ofLp_add, dotProduct_add, neg_add_rev, additiveCharacter_add₂, mul_assoc]
  exact (h.integrable.comp_snd _).bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (by simp)

theorem norm_weight_le (h : S.PosSemidef) (x) : ‖(exp (-π * (x ⬝ᵥ S *ᵥ x)) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_mul, neg_nonpos]; exact mul_nonneg pi_pos.le (h.dotProduct_mulVec_nonneg x)

theorem tendsto_kernel {G : ℕ → BallForms n n} (l : Tendsto (fun i => (G i).block) atTop (𝓝 F.block)) (t) (h : 𝓢(Euc (Fin n), ℂ)) :
    Tendsto (fun i => kernel (G i) t h) atTop (𝓝 (kernel F t h)) := by
  obtain ⟨h, rfl⟩ : ∃ k : 𝓢(Euc (Fin n), ℂ), 𝓕 k = h := ⟨𝓕⁻ h, by simp⟩
  simp only [kernel_fourier]
  refine tendsto_integral_of_dominated_convergence _ (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) h.integrable.norm (fun i => .of_forall fun ξ => ?_) (.of_forall fun ξ => ?_)
  · grw [norm_mul, norm_mul, quad, norm_weight_le (G i).q_nonneg, norm_weight_le (G i).q'_nonneg]; simp
  have c : Continuous fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ => (exp (-π * (t ⬝ᵥ M.submatrix .inl .inl *ᵥ t)) : ℂ) *
    (exp (-π * (ξ ⬝ᵥ M.submatrix .inr .inr *ᵥ ξ)) * (ec (-(ξ ⬝ᵥ (M.submatrix .inl .inr)ᵀ *ᵥ t)) * h ξ)) := by fun_prop
  have e (F : BallForms n n) : F.block.submatrix .inl .inl = F.q ∧ F.block.submatrix .inr .inr = F.q' ∧ (F.block.submatrix .inl .inr)ᵀ = F.g := ⟨rfl, rfl, rfl⟩
  simpa only [Function.comp_def, e, quad] using (c.tendsto _).comp l

theorem kernel_decay (F : BallForms n n) (h : 𝓢(Euc (Fin n), ℂ)) (k : ℕ) : ∃ C, ∀ t, ‖kernel F t h‖ ≤ C * ((1 + ‖t‖) ^ k)⁻¹ := by
  obtain ⟨C, c, H⟩ := F.exists_weight_le pi_pos k
  refine ⟨(∫ v, (1 + ‖v‖) ^ (2 * k) ∂gauss F.q') * (C * Schwartz.size (2 * k) h), fun t => ?_⟩
  rw [kernel, ← integral_const_mul, mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_moment _ _).mul_const _) (.of_forall fun v => ?_)
  have A := Schwartz.size_le_iff.1 (le_refl (Schwartz.size (2 * k) h)) 0 (Nat.zero_le _) (F.pos t + v)
  rw [norm_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le]
  grw [← A, (le_div_iff₀ (by positivity)).2 (H t v)]
  rw [norm_iteratedFDeriv_zero, mul_pow]; apply le_of_eq; ring

theorem continuous_kernel (F : BallForms n n) (h : 𝓢(Euc (Fin n), ℂ)) : Continuous fun t => kernel F t h :=
  have := F.pos.continuous_of_finiteDimensional
  .mul (by unfold quad; fun_prop) (continuous_of_dominated (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun _ => .of_forall fun _ => h.norm_le_seminorm ℝ _) (integrable_const _) (.of_forall fun _ => by fun_prop))

theorem integrable_of_decay {f : (Fin n → ℝ) → ℂ} {C} (c : Continuous f) (d : ∀ t, ‖f t‖ ≤ C * ((1 + ‖t‖) ^ (n + 1))⁻¹) : Integrable f :=
  ((integrable_one_add_norm (r := (n + 1 : ℕ)) (by simp)).const_mul C).mono' c.aestronglyMeasurable
    (.of_forall fun t => by rw [rpow_neg (by positivity), rpow_natCast]; exact d t)

def IsDual (F F' : BallForms n n) : Prop := F'.blockᵀ * F.block = 1

theorem form_block (F : BallForms n n) (x) : x ⬝ᵥ F.block *ᵥ x = F.quad (x ∘ .inl) + (x ∘ .inr) ⬝ᵥ F.q' *ᵥ (x ∘ .inr) := by
  nth_rw 1 [← Sum.elim_comp_inl_inr x]
  rw [block, fromBlocks_mulVec, sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add, neg_mulVec, dotProduct_neg, dotProduct_mulVec _ F.gᵀ, vecMul_transpose,
    dotProduct_comm (F.g *ᵥ _), quad]; ring

theorem exists_isDual (z : F.block.det ≠ 0) : ∃ F', IsDual F F' := by
  obtain ⟨N, e⟩ : ∃ N, Nᵀ * F.block = 1 := ⟨F.block⁻¹ᵀ, nonsing_inv_mul _ z.isUnit⟩
  have e' : F.blockᵀ * N = 1 := by simpa using congrArg transpose e
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks 1 0 0 (-1)
  have s : F.block * J = J * F.blockᵀ := by
    simp [J, block, fromBlocks_multiply, fromBlocks_transpose, show F.qᵀ = F.q from F.q_nonneg.1, show F.q'ᵀ = F.q' from F.q'_nonneg.1]
  have s : Nᵀ * J = J * N := by simpa only [← Matrix.mul_assoc, e, Matrix.one_mul, Matrix.mul_assoc _ _ N, e', Matrix.mul_one] using
    (show Nᵀ * J * (F.blockᵀ * N) = Nᵀ * F.block * J * N by rw [Matrix.mul_assoc _ _ J, s]; simp only [Matrix.mul_assoc])
  have p (x) : 0 ≤ x ⬝ᵥ N *ᵥ x := by
    nth_rw 1 [← one_mulVec x]
    rw [← e', ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, form_block]; exact add_nonneg (F.zero_le_quad _) (F.q'_nonneg.dotProduct_mulVec_nonneg _)
  obtain ⟨q, r, g, q', rfl⟩ : ∃ q r g q', N = fromBlocks q r (-g) q' := ⟨_, _, -N.toBlocks₂₁, _, by rw [neg_neg]; exact N.fromBlocks_toBlocks.symm⟩
  obtain ⟨a, rfl, -, b⟩ : qᵀ = q ∧ gᵀ = r ∧ rᵀ = g ∧ q'ᵀ = q' := by simpa [J, fromBlocks_multiply, fromBlocks_transpose] using s
  have Q : q.PosSemidef := .of_dotProduct_mulVec_nonneg a fun x => by simpa [fromBlocks_mulVec] using p (Sum.elim x 0)
  refine ⟨⟨g, q, q', le_rfl, Q, .of_dotProduct_mulVec_nonneg b fun x => by simpa [fromBlocks_mulVec] using p (Sum.elim 0 x), (posDef_add_gram_iff Q).2 fun t x y => ?_⟩, e⟩
  have := congrArg (fun M => (M *ᵥ Sum.elim t 0) ∘ .inl) e'
  simpa [← mulVec_mulVec, fromBlocks_mulVec q, neg_mulVec, y, Q.dotProduct_mulVec_zero_iff.1 x] using this.symm

theorem integral_kernel_of_posDef (d : IsDual F F') (p : F.q.PosDef) (h : 𝓢(Euc (Fin n), ℂ)) (η) :
    0 < F.block.det ∧ √F.block.det * ∫ t, ec (η ⬝ᵥ t) * kernel F t (𝓕 h : 𝓢(_, ℂ)) = kernel F' η h := by
  obtain ⟨r, R, e⟩ : ∃ r : Matrix _ _ ℝ, r.PosSemidef ∧ F.q * r = 1 := ⟨_, p.inv.posSemidef, mul_nonsing_inv _ p.det_pos.ne'.isUnit⟩
  simp only [IsDual, block, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj, transpose_transpose, transpose_neg, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, add_neg_eq_zero, show F'.qᵀ = F'.q from F'.q_nonneg.1, show F'.q'ᵀ = F'.q' from F'.q'_nonneg.1] at d
  have g : F'.g = F'.q' * (F.g * r) := by simpa only [Matrix.mul_assoc, e, Matrix.mul_one] using congrArg (· * r) d.2.2.1
  have q : F'.q + F'.gᵀ * (F.g * r) = r := by simpa only [Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_one, Matrix.one_mul] using congrArg (· * r) d.1
  set P := F.g * r * F.gᵀ + F.q' with hP
  have s : F'.q' * P = 1 := by rw [← d.2.2.2, g, Matrix.mul_add, Matrix.mul_assoc F'.q']
  have pP : P.PosSemidef := (R.mul_mul_conjTranspose_same F.g).add F.q'_nonneg
  have Pg : P * F'.g = F.g * r := by rw [g, ← Matrix.mul_assoc, mul_eq_one_comm.1 s, Matrix.one_mul]
  have det : F.block.det = F.q.det * P.det := by
    let _ : Invertible F.q := ⟨r, mul_eq_one_comm.1 e, e⟩
    rw [block, det_fromBlocks₁₁, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, add_comm]; rfl
  refine ⟨det ▸ mul_pos p.det_pos (pP.det_nonneg.lt_of_ne' (det_ne_zero_of_left_inverse s)), ?_⟩
  have four (x) : √F.q.det * ∫ t, exp (-π * F.quad t) * ec (x ⬝ᵥ t) = exp (-π * (x ⬝ᵥ r *ᵥ x)) :=
    (integral_gauss (f := fun v => ec (x ⬝ᵥ v)) R (mul_eq_one_comm.1 e) (by fun_prop)).symm.trans (integral_ec_gauss R x)
  have i : Integrable fun t => (exp (-π * F.quad t) : ℂ) := .of_integral_ne_zero fun z => by have := four 0; simp only [zero_dotProduct, GaussianFoundations.HeckeCharacters₂.additiveCharacter_zero₂, mul_one, z] at this; simp at this
  have A : √F.q.det * ∫ t, ec (η ⬝ᵥ t) * kernel F t (𝓕 h : 𝓢(_, ℂ)) =
      ∫ ξ : Euc (Fin n), exp (-π * ((η - F.gᵀ *ᵥ ξ) ⬝ᵥ r *ᵥ (η - F.gᵀ *ᵥ ξ))) * (exp (-π * (ξ ⬝ᵥ F.q' *ᵥ ξ)) * h ξ) := by
    simp only [kernel_fourier, ← integral_const_mul (ec _)]
    rw [integral_integral_swap, ← integral_const_mul]
    · congr with ξ; rw [← four, mul_assoc, ← integral_mul_const]; congr 2 with t
      rw [sub_dotProduct, mulVec_transpose, ← dotProduct_mulVec, sub_eq_add_neg, additiveCharacter_add₂]; ring
    refine (i.mul_prod h.integrable).mono (Continuous.aestronglyMeasurable (by unfold quad; fun_prop)) (.of_forall fun x => ?_)
    simp only [Function.uncurry, norm_mul, GaussianFoundations.HeckeCharacters₂.norm_additiveCharacter₂, one_mul]; grw [norm_weight_le F.q'_nonneg, one_mul]
  rw [det, mul_comm F.q.det, sqrt_mul pP.det_nonneg, Complex.ofReal_mul, mul_assoc, A, kernel, integral_gauss F'.q'_nonneg s (by fun_prop), mul_left_comm,
    ← integral_const_mul (exp _ : ℂ), ← integral_add_left_eq_self _ (F'.pos η), integral_toLp]
  congr 2 with x
  simp only [← mul_assoc, ← Complex.ofReal_mul, ← exp_add, ← mul_add, pos_apply, WithLp.ofLp_add]
  congr 4
  have sym {S : Matrix (Fin n) (Fin n) ℝ} (h : S.PosSemidef) (x y) : x ⬝ᵥ S *ᵥ y = y ⬝ᵥ S *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Sᵀ = S from h.1, dotProduct_comm]
  have B (ξ) : (η - F.gᵀ *ᵥ ξ) ⬝ᵥ r *ᵥ (η - F.gᵀ *ᵥ ξ) + ξ ⬝ᵥ F.q' *ᵥ ξ = η ⬝ᵥ r *ᵥ η - 2 * (ξ ⬝ᵥ P *ᵥ F'.g *ᵥ η) + ξ ⬝ᵥ P *ᵥ ξ := by
    rw [mulVec_mulVec _ P, Pg]
    simp only [hP, mulVec_sub, dotProduct_sub, sub_dotProduct, add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec ξ F.g, ← mulVec_transpose, sym R η (_ *ᵥ _)]; ring
  have C : η ⬝ᵥ r *ᵥ η = F'.quad η + F'.g *ᵥ η ⬝ᵥ P *ᵥ F'.g *ᵥ η := by
    rw [← q, ← Pg, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec η F'.gᵀ, vecMul_transpose]; rfl
  rw [B, C]; simp only [mulVec_add, dotProduct_add, add_dotProduct, sym pP (_ *ᵥ _) x]; ring

def raise (F : BallForms n n) (i : ℕ) : BallForms n n :=
  have p := (PosDef.one.smul (Nat.one_div_pos_of_nat (α := ℝ) (n := i))).add_posSemidef F.q_nonneg
  ⟨F.g, (1 / (i + 1) : ℝ) • 1 + F.q, F.q', le_rfl, p.posSemidef, F.q'_nonneg, p.add_posSemidef (posSemidef_conjTranspose_mul_self F.g)⟩

theorem integral_kernel (d : IsDual F F') (h : 𝓢(Euc (Fin n), ℂ)) (η) :
    0 < F.block.det ∧ √F.block.det * ∫ t, ec (η ⬝ᵥ t) * kernel F t (𝓕 h : 𝓢(_, ℂ)) = kernel F' η h := by
  have z := det_ne_zero_of_left_inverse d
  have l : Tendsto (fun i => (raise F i).block) atTop (𝓝 F.block) := (Continuous.tendsto' (f := fun a : ℝ => fromBlocks (a • 1 + F.q) F.gᵀ (-F.g) F.q')
    (by fun_prop) 0 _ (by simp [block])).comp tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, e⟩ := eventually_atTop.1 (((continuous_id.matrix_det.tendsto _).comp l).eventually_ne z)
  replace l := l.comp (tendsto_add_atTop_nat k)
  have det := (continuous_id.matrix_det.tendsto _).comp l
  choose G D using fun i => exists_isDual (F := raise F (i + k)) (e _ le_add_self)
  have key (i) := integral_kernel_of_posDef (D i) ((PosDef.one.smul (Nat.one_div_pos_of_nat (α := ℝ))).add_posSemidef F.q_nonneg) h η
  have inv {F F' : BallForms n n} (d : IsDual F F') : F'.block = F.block⁻¹ᵀ := by rw [inv_eq_left_inv d]; rfl
  have l' : Tendsto (fun i => (G i).block) atTop (𝓝 F'.block) := by
    simp only [inv d, inv (D _)]
    exact (continuous_id.matrix_transpose.tendsto _).comp ((continuousAt_matrix_inv _ (by simpa using continuousAt_inv₀ z)).tendsto.comp l)
  refine ⟨(ge_of_tendsto' det fun i => (key i).1.le).lt_of_ne' z, tendsto_nhds_unique (.congr (fun i => (key i).2) (det.sqrt.ofReal.mul ?_)) (tendsto_kernel l' η h)⟩
  refine tendsto_integral_of_dominated_convergence _ (fun _ => (Continuous.mul (by fun_prop) (continuous_kernel _ _)).aestronglyMeasurable)
    (integrable_of_decay (continuous_kernel F (𝓕 h)) (kernel_decay F _ _).choose_spec).norm (fun i => .of_forall fun t => ?_)
    (.of_forall fun t => (tendsto_kernel (G := fun i => raise F (i + k)) l t _).const_mul _)
  have : F.quad t ≤ (raise F (i + k)).quad t := by
    simp only [quad, raise, add_mulVec, dotProduct_add]; exact le_add_of_nonneg_left ((PosSemidef.one.smul (by positivity)).dotProduct_mulVec_nonneg t)
  simp only [kernel, norm_mul, GaussianFoundations.HeckeCharacters₂.norm_additiveCharacter₂, one_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le, neg_mul]
  exact mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)

end Grand.Chain.SmoothedBallAction
