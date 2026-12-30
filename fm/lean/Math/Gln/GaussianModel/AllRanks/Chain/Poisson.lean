import Gln.GaussianModel.AllRanks.Chain.GaussianKernel

noncomputable section

namespace Grand.Chain.SmoothedBallAction

open MeasureTheory Filter Topology Set Real BallForms 𝔸
open Matrix hiding vec
open GaussianFoundations.HeckeCharacters₂ (ec additiveCharacter_add₂ pt hat)
open scoped FourierTransform SchwartzMap

variable {n : ℕ}

open UnitAddTorus in
theorem poisson_of_decay {f : (Fin n → ℝ) → ℂ} {C} (c : Continuous f) (d : ∀ t, ‖f t‖ ≤ C * ((1 + ‖t‖) ^ (n + 1))⁻¹) (s : Summable fun m => hat f (pt m)) :
    HasSum (fun m => hat f (pt m)) (∑' m, f (pt m)) := by
  have c0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (d 0)
  have cont : Continuous fun x => ∑' m, f (x + pt m) := continuous_iff_continuousAt.2 fun a => by
    refine (continuousOn_tsum (fun _ => Continuous.continuousOn (by fun_prop)) ((BlurredBall.summable_int_weight n).mul_left (C * (1 + (‖a‖ + 1)) ^ (n + 1)))
      fun m x (l : ‖x‖ ≤ ‖a‖ + 1) => (d _).trans ?_).continuousAt ((continuous_norm.tendsto a).eventually (eventually_le_nhds (lt_add_one _)))
    rw [mul_assoc, ← inv_pow, ← inv_pow, ← mul_pow]; gcongr
    change _ ≤ _ * (1 + ‖pt m‖)⁻¹
    field_simp; nlinarith [norm_le_add_norm_add' x (pt m), mul_nonneg (norm_nonneg a) (norm_nonneg (x + pt m)), norm_nonneg (x + pt m)]
  let q (x : Fin n → ℝ) : UnitAddTorus (Fin n) := fun i => x i
  have hq : IsOpenQuotientMap q := .piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have key (x) : ∑' n, f (Function.surjInv hq.1 (q x) + pt n) = ∑' n, f (x + pt n) := by
    have this (i) : ∃ k : ℤ, Function.surjInv hq.1 (q x) i = x i + k := by
      obtain ⟨k, e⟩ := QuotientAddGroup.eq.1 (congrFun (Function.surjInv_eq hq.1 (q x)) i).symm
      exact ⟨k, by simp at e; linarith⟩
    choose k e using this
    rw [← (Equiv.addLeft k).tsum_eq fun n => f (x + pt n)]
    exact tsum_congr fun n => congrArg f (funext fun i => by simp [e, pt, add_assoc])
  let F : C(UnitAddTorus (Fin n), ℂ) := ⟨fun y => ∑' n, f (Function.surjInv hq.1 y + pt n), hq.continuous_comp_iff.1 (cont.congr fun x => (key x).symm)⟩
  have wave (m x) : mFourier m (q x) = ec (pt m ⬝ᵥ x) := by
    simp only [mFourier, ContinuousMap.coe_mk, q, fourier_coe_apply, ec, dotProduct, pt, ← Complex.exp_sum]
    push_cast; rw [Finset.mul_sum, Finset.sum_mul]; congr 2; ext; ring
  have coeff : mFourierCoeff F = fun m => hat f (pt m) := funext fun m => by
    rw [mFourierCoeff_eq_integral _ _ fun _ => 0, hat,
      ← GaussianFoundations.HeckeCharacters₂.tiles_cube.integral_tsum ((integrable_of_decay c d).bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (by simp))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change mFourier (-m) (q x) * ∑' n, _ = _
    rw [key, wave, ← tsum_mul_left]
    refine tsum_congr fun k => congrArg (· * _) ?_
    rw [dotProduct_add, neg_add, additiveCharacter_add₂, (GaussianFoundations.HeckeCharacters₂.additiveCharacter_eq_one (x := -(pt m ⬝ᵥ pt k))).2 ⟨-(m ⬝ᵥ k), by simp [dotProduct, pt]⟩]; simp [dotProduct, pt]
  have := hasSum_mFourier_series_apply_of_summable (f := F) (coeff ▸ s) (q 0)
  rw [show F (q 0) = _ from key 0] at this
  simpa [coeff, wave] using this

theorem hasSum_kernel (b : BlurredBall n n) (φ : Test (Fin n) ℂ) :
    HasSum (fun t : Fin n → ℚ => kernel b.toBallForms (fun i => t i) fun u => φ (vec u (b.fin t))) (∫ x, φ x ∂b.measure) :=
  (hasSum_integral_measure (b.integrable φ)).congr_fun fun t => by
    rw [integral_smul_measure, integral_map (Continuous.aemeasurable (by fun_prop)) φ.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal (exp_pos _).le]; rfl

variable {b b' : BlurredBall n n}

theorem integral_transform (d : IsDual b.toBallForms b'.toBallForms) (e : b'.gfᵀ * b.gf = 1) (φ : Test (Fin n) ℂ) :
    √b.block.det * ∫ x, Test.transform φ x ∂b.measure = ∫ x, φ x ∂b'.measure := by
  classical
  induction φ using Test.cell_induction with
  | add φ ψ h k => simp only [map_add, Test.add_apply, integral_add (BlurredBall.integrable _ _) (BlurredBall.integrable _ _), mul_add, h, k]
  | cell h a N z => ?_
  have o : (N : ℚ) ≠ 0 := mod_cast z
  replace e : (b'.gf.map Zhat.subtype)ᵀ * b.gf.map Zhat.subtype = 1 := by rw [← transpose_map, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨η, near⟩ := exists_sub_mem_lattice o ((b.gf.map Zhat.subtype)ᵀ *ᵥ a)
  replace near := integral_mulVec_mem b'.gf near
  rw [mulVec_sub, mulVec_mulVec, mul_eq_one_comm.1 (by simpa only [transpose_mul, transpose_transpose, transpose_one] using congrArg transpose e), one_mulVec] at near
  rw [show Test.cell h a N = Test.cell h (b'.fin η) N from Test.ext fun x => by
    rw [Test.cell_apply _ _ o, Test.cell_apply _ _ o]; exact if_congr (by rw [← add_mem_cancel_right near, sub_add_sub_cancel]; rfl) rfl rfl]
  set v : Fin n → ℝ := fun i => η i
  let f (x : Fin n → ℝ) := ec (v ⬝ᵥ (N : ℝ)⁻¹ • x) * kernel b.toBallForms ((N : ℝ)⁻¹ • x) (𝓕 h : 𝓢(_, ℂ))
  have R : HasSum (fun m => kernel b'.toBallForms (v - (N : ℝ) • pt m) h) (∫ x, Test.cell h (b'.fin η) N x ∂b'.measure) := by
    have c (t u) : Test.cell h (b'.fin η) N (vec u (b'.fin t)) = if t ∈ range fun m : Fin n → ℤ => η - fun i => N * (m i : ℚ) then h u else 0 := by
      rw [Test.cell_apply _ _ o]; refine if_congr ?_ rfl rfl
      rw [finite_vec, sub_mem_comm_iff, ← map_sub, b'.fin_mem_lattice]
      exact exists_congr fun m => ⟨fun e => by simp only [← e, sub_sub_cancel], fun e => by simp only [← e, sub_sub_cancel]⟩
    refine ((Function.Injective.hasSum_iff (g := fun m : Fin n → ℤ => η - fun i => N * (m i : ℚ)) (fun _ _ => by simp [funext_iff, z]) fun t m => ?_).2
      (hasSum_kernel b' _)).congr_fun fun m => ?_
    · simp only [c, m, ite_false, kernel, integral_zero, mul_zero]
    · simp only [Function.comp_apply, c, ite_eq_left (mem_range_self m)]; congr 1; ext; simp [v, pt]
  have L : HasSum (fun m => (N ^ n : ℂ)⁻¹ * f (pt m)) (∫ x, Test.transform (Test.cell h (b'.fin η) N) x ∂b.measure) := by
    have c (t u) : Test.transform (Test.cell h (b'.fin η) N) (vec u (b.fin t)) =
        ec (v ⬝ᵥ fun i => t i) * ((N ^ n : ℂ)⁻¹ * if b.fin t ∈ lattice _ (N : ℚ)⁻¹ then (𝓕 h : 𝓢(_, ℂ)) u else 0) := by
      have p : psi (-vec 0 (b'.fin η) ⬝ᵥ vec u (b.fin t)) = 𝐞 (v ⬝ᵥ fun i => t i) := by
        rw [neg_dotProduct, 𝔸.dotProduct_eq, finite_vec, finite_vec, b'.fin_apply, b.fin_apply, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec,
          psi_eq (q := -(η ⬝ᵥ t)) (by simp [dotProduct])]; simp [dotProduct, v]
      rw [Test.cell_eq_translate, Test.transform_translate, Test.transform_cell]
      change (psi _ : ℂ) * ((|((N : ℚ) : ℝ)| ^ Fintype.card (Fin n))⁻¹ • Test.cell (𝓕 h) 0 (N : ℚ)⁻¹ _) = _
      rw [p, Fintype.card_fin, Test.cell_apply _ _ (inv_ne_zero o), Complex.real_smul]; congr 2
      · rw [Complex.ofReal_inv, Complex.ofReal_pow, Rat.cast_natCast, Nat.abs_cast, Complex.ofReal_natCast]
      · exact if_congr (by simp) rfl rfl
    refine ((Function.Injective.hasSum_iff (g := fun (m : Fin n → ℤ) i => (N : ℚ)⁻¹ * m i) (fun _ _ => by simp [funext_iff, z]) fun t m => ?_).2
      (hasSum_kernel b _)).congr_fun fun m => ?_
    · simp only [c, ite_eq_right fun i => m ((b.fin_mem_lattice.1 i).imp fun _ => Eq.symm), kernel, integral_zero, mul_zero]
    · simp only [Function.comp_apply, c, ite_eq_left (b.fin_mem_lattice.2 ⟨m, rfl⟩), f, kernel, integral_const_mul,
        show (fun i => (((N : ℚ)⁻¹ * m i : ℚ) : ℝ)) = (N : ℝ)⁻¹ • pt m by ext; simp [pt]]; ring
  have pos : (√b.block.det : ℂ) ≠ 0 := mod_cast (sqrt_pos.2 (integral_kernel d h 0).1).ne'
  have H (m) : hat f (pt m) = N ^ n / √b.block.det * kernel b'.toBallForms (v - (N : ℝ) • pt m) h := by
    have := Measure.integral_comp_inv_smul_of_nonneg volume (fun t => ec ((v - (N : ℝ) • pt m) ⬝ᵥ t) * kernel b.toBallForms t (𝓕 h : 𝓢(_, ℂ))) N.cast_nonneg
    rw [← (integral_kernel d h _).2, ← mul_assoc, div_mul_cancel₀ _ pos]
    refine .trans (integral_congr_ae (.of_forall fun x => ?_)) (this.trans (by simp))
    simp only [f, ← mul_assoc, ← additiveCharacter_add₂]; congr 2; simp; field_simp; ring
  obtain ⟨C, D⟩ := kernel_decay b.toBallForms (𝓕 h) (n + 1)
  have c0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (D 0)
  replace R := (R.mul_left _).congr_fun H
  rw [← L.tsum_eq, tsum_mul_left, (poisson_of_decay (f := f) (C := C * N ^ (n + 1)) (.mul (by fun_prop) ((continuous_kernel _ _).comp (by fun_prop))) (fun x => ?_)
    R.summable).unique R]
  · have : (N : ℂ) ≠ 0 := mod_cast z
    field_simp
  rw [norm_mul, GaussianFoundations.HeckeCharacters₂.norm_additiveCharacter₂, one_mul]; grw [D]
  rw [mul_assoc, ← inv_pow, ← inv_pow, ← mul_pow, norm_smul, norm_inv, Real.norm_natCast]
  gcongr; field_simp; gcongr; exact_mod_cast Nat.pos_of_ne_zero z

theorem exists_dual (z : b.block.det ≠ 0) : 0 < b.block.det ∧ ∃ b' : BlurredBall n n, IsDual b.toBallForms b'.toBallForms ∧ b'.gfᵀ * b.gf = 1 :=
  have ⟨F, d⟩ := exists_isDual z
  have ⟨h, e⟩ := b.primitive
  ⟨(integral_kernel d 0 0).1, ⟨F, hᵀ, b.gfᵀ, by rw [← transpose_mul, e, transpose_one]⟩, d, e⟩

theorem integral_mirror (d : IsDual b.toBallForms b'.toBallForms) (e : b'.gfᵀ * b.gf = 1) (φ : Test (Fin n) ℝ) :
    √b.block.det * ∫ x, Test.mirror φ x ∂b.measure = ∫ x, φ x ∂b'.measure := by
  have := congrArg Complex.re (integral_transform d e (Test.toComplex φ))
  rwa [Complex.re_ofReal_mul, ← RCLike.re_to_complex, ← RCLike.re_to_complex, ← integral_re (b.integrable _), ← integral_re (b'.integrable _)] at this

def squeeze (n : ℕ) (a : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := diagonal fun i => exp (Sum.elim (fun _ => -a) (fun _ => a) i)

theorem block_flow (b : BlurredBall n n) (a) : (b.flow a).block = squeeze n a * b.block * squeeze n a := by
  ext (i | i) (k | k) <;> simp [squeeze, block, BlurredBall.flow, flow, two_mul, exp_add, exp_neg] <;> field_simp

theorem det_flow (b : BlurredBall n n) (a) : (b.flow a).block.det = b.block.det := by simp [block_flow, squeeze, exp_neg]

theorem IsDual.flow (d : IsDual b.toBallForms b'.toBallForms) (a) : IsDual (b.flow a).toBallForms (b'.flow (-a)).toBallForms := by
  have e : squeeze n (-a) * squeeze n a = 1 := by rw [squeeze, squeeze, diagonal_mul_diagonal, ← diagonal_one]; congr; ext (i | i) <;> simp [exp_neg]
  rw [IsDual, block_flow, block_flow, transpose_mul, transpose_mul, show (squeeze n (-a))ᵀ = squeeze n (-a) from diagonal_transpose _]
  calc _ = squeeze n (-a) * (b'.blockᵀ * (squeeze n (-a) * squeeze n a) * b.block) * squeeze n a := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [e, Matrix.mul_one, show b'.blockᵀ * b.block = 1 from d, Matrix.mul_one, e]

end Grand.Chain.SmoothedBallAction
