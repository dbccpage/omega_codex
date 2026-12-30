import Gln.Functoriality.SmallRank.RealGroups.GodementSections.HaarMeasureGLn
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.LocalDecay
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IteratedTateEquation
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
def rT (A : Matrix (Fin m) (Fin m) 𝕜) : (AboveDiagonalIndex₃ m → 𝕜) →ₗ[ℝ] (AboveDiagonalIndex₃ m → 𝕜) where
  toFun y p := (sU y * A) p.1.1 p.1.2
  map_add' x y := by
    have : sU (x + y) = sU x + sU y := by
      ext a b; simp only [sU, Matrix.add_apply]; split_ifs <;> simp
    ext p; simp [this, Matrix.add_mul]
  map_smul' c y := by
    have : sU (c • y) = c • sU y := by
      ext a b; simp only [sU, Matrix.smul_apply]; split_ifs <;> simp
    ext p; simp [this]
theorem rightMulCoord_apply_entry (A : Matrix (Fin m) (Fin m) 𝕜) (y p) : rT A y p = (sU y * A) p.1.1 p.1.2 := rfl
theorem strictUpper_rightMulCoord_eq_mul {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.BlockTriangular id) (y : AboveDiagonalIndex₃ m → 𝕜) : sU (rT A y) = sU y * A := by
  ext a b
  by_cases hab : a < b
  · simp only [sU, hab, dif_pos, rightMulCoord_apply_entry]
  · rw [St_sU _ a b (not_lt.1 hab), Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c ≤ a
    · rw [St_sU y a c hc, zero_mul]
    · rw [hA (lt_of_le_of_lt (not_lt.1 hab) (not_le.1 hc)), mul_zero]
theorem rightMulCoord_mul_apply {A : Matrix (Fin m) (Fin m) 𝕜} (B : Matrix (Fin m) (Fin m) 𝕜) (hA : A.BlockTriangular id) (y : AboveDiagonalIndex₃ m → 𝕜) :
    rT (A * B) y = rT B (rT A y) := by
  ext p; simp only [rightMulCoord_apply_entry, strictUpper_rightMulCoord_eq_mul hA, Matrix.mul_assoc]
theorem rightMulCoord_pow_eq {Z : Matrix (Fin m) (Fin m) 𝕜} (hZ : Z.BlockTriangular id) (k : ℕ) : rT Z ^ k = rT (Z ^ k) := by
  induction k with
  | zero => ext y p; simp [rightMulCoord_apply_entry, strictUpper_apply]
  | succ k ih =>
    refine LinearMap.ext fun y => ?_
    rw [pow_succ, pow_succ', Module.End.mul_apply, ih, rightMulCoord_mul_apply _ hZ]
theorem isNilpotent_rightMulCoord_sub_one_of_unitriangular {u : GL (Fin m) 𝕜} (h : UniT u) : IsNilpotent (rT u.val - 1) := by
  have e : rT u.val - 1 = rT (u.val - 1) := by
    ext y p
    simp [rightMulCoord_apply_entry, Matrix.mul_sub, strictUpper_apply]
  rw [e]
  exact ⟨m, by rw [rightMulCoord_pow_eq (blockTriangular_of_strictUpper (uni_st h)), st_nil (uni_st h)]; ext y p; simp [rightMulCoord_apply_entry]⟩
theorem blockTriangular_of_unitriangular₃ {u : GL (Fin m) 𝕜} (h : UniT u) : u.val.BlockTriangular id := fun a b hb => by
  rw [h a b (le_of_lt hb)]; exact Matrix.one_apply_ne (ne_of_gt hb)
theorem unitriangular_mul_eq_rightMulCoord {u : GL (Fin m) 𝕜} (h : UniT u) (y : AboveDiagonalIndex₃ m → 𝕜) : uG y * u = uG (rT u.val y + cU u) := by
  apply Units.ext
  have e : sU (rT u.val y + cU u) = sU (rT u.val y) + sU (cU u) := by
    ext a b; simp only [sU, Matrix.add_apply]; split_ifs <;> simp
  rw [Units.val_mul, unitriangularOf_val, unitriangularOf_val, e, strictUpper_rightMulCoord_eq_mul (blockTriangular_of_unitriangular₃ h), sU_cU_eq_sub_one h, Matrix.add_mul, Matrix.one_mul]
  abel
theorem tR_mp {u : GL (Fin m) 𝕜} (h : UniT u) :
    MeasurePreserving (fun y : AboveDiagonalIndex₃ m → 𝕜 => rT u.val y + cU u) volume volume :=
  (measurePreserving_add_right _ (cU u)).comp (unip_mp _ _ (isNilpotent_rightMulCoord_sub_one_of_unitriangular h))
section mv
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def mvL (A : Matrix ι ι 𝕜) : (ι → 𝕜) →ₗ[ℝ] (ι → 𝕜) := (Matrix.mulVecLin A).restrictScalars ℝ
theorem abs_det_mulVecReal (A : Matrix ι ι 𝕜) : |LinearMap.det (mvL A)| = ‖A.det‖ ^ dk 𝕜 := by
  rw [mvL, LinearMap.det_restrictScalars, LocalHarmonicAnalysis.Lr.A.abs_norm, ← Matrix.toLin'_apply', LinearMap.det_toLin']
theorem det_mulVecReal_ne_zero {A : Matrix ι ι 𝕜} (hA : A.det ≠ 0) : LinearMap.det (mvL A) ≠ 0 := by
  rw [← abs_ne_zero, abs_det_mulVecReal]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hA)
def mvE (A : Matrix ι ι 𝕜) (hA : A.det ≠ 0) : (ι → 𝕜) ≃ᵐ (ι → 𝕜) :=
  ((mvL A).equivOfDetNeZero (det_mulVecReal_ne_zero hA)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
theorem mulVecEquiv_apply₂ (A : Matrix ι ι 𝕜) (hA : A.det ≠ 0) (y) : mvE A hA y = A *ᵥ y := rfl
theorem map_mv {A : Matrix ι ι 𝕜} (hA : A.det ≠ 0) : (volume : Measure (ι → 𝕜)).map (fun y => A *ᵥ y) =
    ENNReal.ofReal ((‖A.det‖ ^ dk 𝕜)⁻¹) • (volume : Measure (ι → 𝕜)) := by
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ι → 𝕜)) (det_mulVecReal_ne_zero hA)
  rw [abs_inv, abs_det_mulVecReal] at this
  exact this
theorem lint_mv {A : Matrix ι ι 𝕜} (hA : A.det ≠ 0) (F : (ι → 𝕜) → ℝ≥0∞) :
    ∫⁻ y, F (A *ᵥ y) = ENNReal.ofReal ((‖A.det‖ ^ dk 𝕜)⁻¹) * ∫⁻ y, F y := by
  have e := (mvE A hA).measurableEmbedding.lintegral_map (μ := volume) F
  have e2 : (volume : Measure (ι → 𝕜)).map (mvE A hA) = (volume : Measure (ι → 𝕜)).map (fun y => A *ᵥ y) := rfl
  rw [e2, map_mv hA, lintegral_smul_measure] at e
  simpa [mulVecEquiv_apply₂] using e.symm
theorem int_mv {A : Matrix ι ι 𝕜} (hA : A.det ≠ 0) (F : (ι → 𝕜) → ℂ) :
    ∫ y, F (A *ᵥ y) = ((‖A.det‖ ^ dk 𝕜)⁻¹ : ℝ) * ∫ y, F y := by
  have e := (mvE A hA).measurableEmbedding.integral_map (μ := volume) F
  have e2 : (volume : Measure (ι → 𝕜)).map (mvE A hA) = (volume : Measure (ι → 𝕜)).map (fun y => A *ᵥ y) := rfl
  rw [e2, map_mv hA, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at e
  simpa [mulVecEquiv_apply₂, Complex.real_smul] using e.symm
end mv
theorem sum_strictUpperIndex (g : Fin n → Fin n → ℝ) : ∑ p : AboveDiagonalIndex₃ n, g p.1.1 p.1.2 = ∑ a, ∑ b, if a < b then g a b else 0 := by
  rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) (fun x : Fin n × Fin n => g x.1 x.2)).symm
theorem sum_fst (t : Fin n → ℝ) : ∑ p : AboveDiagonalIndex₃ n, t p.1.1 = ∑ a : Fin n, ((n : ℝ) - 1 - a) * t a := by
  rw [sum_strictUpperIndex fun a _ => t a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_lt_eq_Ioi, Fin.card_Ioi, nsmul_eq_mul]
  have := a.2
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
theorem sum_snd (t : Fin n → ℝ) : ∑ p : AboveDiagonalIndex₃ n, t p.1.2 = ∑ a : Fin n, (a : ℝ) * t a := by
  rw [sum_strictUpperIndex fun _ b => t b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_gt_eq_Iio, Fin.card_Iio, nsmul_eq_mul]
theorem rho_r (a : Fin n) : (rhoB n a).re = ((n : ℝ) - 1) / 2 - a := by simp [rhoB]
theorem rho_rev (a : Fin n) : (rhoB n a.rev).re = -(rhoB n a).re := by
  rw [rho_r, rho_r, Fin.val_rev]
  have := a.2
  rw [Nat.cast_sub (by omega)]; push_cast; ring
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem iwasawa_diagonal (h : G 𝕜 n) : ∃ (y : AboveDiagonalIndex₃ n → 𝕜) (t : Fin n → ℝ), ∃ k ∈ MaximalCompactGL 𝕜 n, h = uG y * ExpDiagonalMatrix t * k := by
  obtain ⟨b, k, hk, hb, rfl⟩ := BadulescuRenardClassification.iwasawa_decomposition₂ h
  have d0 : ∀ a, b.val a a ≠ 0 := fun a => Loc.tri_ne hb a
  have n0 : ∀ a, (‖b.val a a‖ : 𝕜) ≠ 0 := fun a => by simpa using d0 a
  let e : G 𝕜 n := ⟨diagonal fun a => b.val a a / ‖b.val a a‖, diagonal fun a => ‖b.val a a‖ / b.val a a,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext a; field_simp [d0 a, n0 a],
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext a; field_simp [d0 a, n0 a]⟩
  let D : G 𝕜 n := ⟨diagonal fun a => b.val a a, diagonal fun a => (b.val a a)⁻¹,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext a; simp [d0 a],
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext a; simp [d0 a]⟩
  have he : e ∈ MaximalCompactGL 𝕜 n := Loc.mem_unitaryMaximalCompact.2 (by
    show (diagonal fun a => b.val a a / ‖b.val a a‖)ᴴ * diagonal (fun a => b.val a a / ‖b.val a a‖) = 1
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext a
    simp only [Pi.star_apply, star_div₀, RCLike.star_def, RCLike.conj_ofReal]
    have : (starRingEnd 𝕜) (b.val a a) * b.val a a = (‖b.val a a‖ : 𝕜) ^ 2 := by
      rw [mul_comm]; exact RCLike.mul_conj _
    rw [div_mul_div_comm, this]
    field_simp [n0 a])
  have hD : D = ExpDiagonalMatrix (fun a => Real.log ‖b.val a a‖) * e := Units.ext (by
    show diagonal (fun a => b.val a a) = (ExpDiagonalMatrix (fun a => Real.log ‖b.val a a‖) : G 𝕜 n).val * diagonal fun a => b.val a a / ‖b.val a a‖
    rw [Dt_eq_diagonal_exp, diagonal_mul_diagonal]
    congr 1; ext a
    rw [Real.exp_log (norm_pos_iff.2 (d0 a))]
    field_simp [n0 a])
  have hu : UniT (b * D⁻¹) := fun i j hij => by
    show (b.val * diagonal fun a => (b.val a a)⁻¹) i j = _
    rw [Matrix.mul_diagonal]
    rcases hij.lt_or_eq with h | rfl
    · rw [hb h, zero_mul, Matrix.one_apply_ne (ne_of_gt h)]
    · rw [Matrix.one_apply_eq, mul_inv_cancel₀ (d0 _)]
  refine ⟨cU (b * D⁻¹), fun a => Real.log ‖b.val a a‖, e * k, mul_mem he hk, ?_⟩
  rw [uG_cU_of_uniT hu, ← mul_assoc, mul_assoc _ _ e, ← hD]; simp
theorem blockTriangular_uG_mul_Dt (y : AboveDiagonalIndex₃ n → 𝕜) (t : Fin n → ℝ) : (uG y * ExpDiagonalMatrix t : G 𝕜 n).val.BlockTriangular id := by
  rw [Units.val_mul, Dt_eq_diagonal_exp]
  exact (blockTriangular_of_unitriangular₃ (unitriangularOf_unipotent y)).mul (blockTriangular_diagonal _)
theorem dI_iwasawa_eq_exp (y : AboveDiagonalIndex₃ n → 𝕜) (t : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : dI (uG y * ExpDiagonalMatrix t * k) a = Real.exp (t a) := by
  rw [(LocalHarmonicAnalysis.Lr.ext n).2.1 _ _ (blockTriangular_uG_mul_Dt y t) hk a, unitriangular_mul_expDiagonal_diag, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
theorem uG_mul_Dt_eq_Dt_mul_uG (Y : AboveDiagonalIndex₃ n → 𝕜) (t : Fin n → ℝ) : uG Y * ExpDiagonalMatrix t = ExpDiagonalMatrix t * uG (diagonal (cf (-t)) *ᵥ Y) := by
  have e := expDiagonal_mul_unitriangular (𝕜 := 𝕜) (-t) Y
  rw [Dt_neg_eq_inv] at e
  have e2 : DiagonalScalingMap (𝕜 := 𝕜) (-t) Y = diagonal (cf (-t)) *ᵥ Y := by rw [DiagonalScalingMap, Matrix.toLin'_apply]
  rw [e2] at e
  have := congrArg (fun x => ExpDiagonalMatrix t * x * ExpDiagonalMatrix t) e
  simpa [mul_assoc] using this
theorem longWeyl_mul_expDiagonal (t : Fin n → ℝ) : Jn n 𝕜 * ExpDiagonalMatrix t = ExpDiagonalMatrix (t ∘ Fin.rev) * Jn n 𝕜 := Units.ext (by
  ext r c
  rw [J_mul _ Jn_val, Units.val_mul, Dt_eq_diagonal_exp, Dt_eq_diagonal_exp, Matrix.diagonal_mul, Jn_val, diagonal_apply]
  by_cases h : c = r.rev
  · subst h; simp
  · simp [h, Ne.symm h])
theorem norm_det_diagonal_cf (t : Fin n → ℝ) : ‖(diagonal (cf (𝕜 := 𝕜) (-t))).det‖ =
    Real.exp (∑ a : Fin n, ((a : ℝ) - ((n : ℝ) - 1 - a)) * t a) := by
  rw [det_diagonal, norm_prod]
  have : ∀ p : AboveDiagonalIndex₃ n, ‖cf (𝕜 := 𝕜) (-t) p‖ = Real.exp (t p.1.2 - t p.1.1) := fun p => by
    rw [cf, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]; congr 1; simp; ring
  simp only [this]
  rw [← Real.exp_sum, Finset.sum_sub_distrib, sum_snd, sum_fst, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring
theorem det_diagonal_scaling_ne_zero (t : Fin n → ℝ) : (diagonal (cf (𝕜 := 𝕜) (-t))).det ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_det_diagonal_cf]; exact (Real.exp_pos _).ne'
theorem norm_Dt_diag_eq_exp (t : Fin n → ℝ) (a) : ‖(ExpDiagonalMatrix t : G 𝕜 n).val a a‖ = Real.exp (t a) := by
  rw [Dt_eq_diagonal_exp, diagonal_apply_eq, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
theorem jac_sc (ν t : Fin n → ℝ) (y : AboveDiagonalIndex₃ n → 𝕜) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) :
    (∏ a, ‖(ExpDiagonalMatrix (t ∘ Fin.rev) : G 𝕜 n).val a a‖ ^ ((dk 𝕜 : ℝ) * (ν a + (rhoB n a).re))) *
      (‖(diagonal (cf (𝕜 := 𝕜) (-t))).det‖ ^ dk 𝕜)⁻¹ = ph (ν ∘ Fin.rev) (uG y * ExpDiagonalMatrix t * k) := by
  have e1 : ∀ a, ‖(ExpDiagonalMatrix (t ∘ Fin.rev) : G 𝕜 n).val a a‖ ^ ((dk 𝕜 : ℝ) * (ν a + (rhoB n a).re)) =
      Real.exp (t a.rev * ((dk 𝕜 : ℝ) * (ν a + (rhoB n a).re))) := fun a => by
    rw [norm_Dt_diag_eq_exp, Real.exp_mul]; rfl
  have e2 : ph (ν ∘ Fin.rev) (uG y * ExpDiagonalMatrix t * k) = ∏ a, Real.exp (t a * ((dk 𝕜 : ℝ) * (ν a.rev + (rhoB n a).re))) :=
    Finset.prod_congr rfl fun a _ => by rw [dI_iwasawa_eq_exp y t hk, Real.exp_mul]; rfl
  rw [e2, norm_det_diagonal_cf]
  simp only [e1]
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  have r1 : ∑ a : Fin n, t a.rev * ((dk 𝕜 : ℝ) * (ν a + (rhoB n a).re)) =
      ∑ a : Fin n, t a * ((dk 𝕜 : ℝ) * (ν a.rev - (rhoB n a).re)) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, rho_rev]; ring
  rw [r1, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rho_r]; ring
theorem jacquet_lintegral_sphericalSection_longWeyl {ν : Fin n → ℝ} (hi : Integrable fun Y : AboveDiagonalIndex₃ n → 𝕜 => ph ν (Jn n 𝕜 * uG Y)) :
    ∃ E : ℝ≥0∞, E ≠ ⊤ ∧ ∀ h : G 𝕜 n, ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, ENNReal.ofReal (ph ν (Jn n 𝕜 * (uG Y * h))) =
      E * ENNReal.ofReal (ph (ν ∘ Fin.rev) h) := by
  refine ⟨∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, ENNReal.ofReal (ph ν (Jn n 𝕜 * uG Y)), hi.lintegral_lt_top.ne, fun h => ?_⟩
  obtain ⟨y, t, k, hk, rfl⟩ := iwasawa_diagonal h
  have hF : Measurable fun Z : AboveDiagonalIndex₃ n → 𝕜 => ENNReal.ofReal (ph ν (Jn n 𝕜 * uG Z)) :=
    (((LocalHarmonicAnalysis.Lr.F.continuous_ph_fun LocalHarmonicAnalysis.Lr.ext ν).comp (continuous_const.mul continuous_unitriangularOf)).measurable).ennreal_ofReal
  generalize hFd : (fun Z : AboveDiagonalIndex₃ n → 𝕜 => ENNReal.ofReal (ph ν (Jn n 𝕜 * uG Z))) = F at hF
  have hFa : ∀ Z, ENNReal.ofReal (ph ν (Jn n 𝕜 * uG Z)) = F Z := fun Z => by rw [← hFd]
  have hsc := jac_sc ν t y hk
  generalize hc : (∏ a, ‖(ExpDiagonalMatrix (t ∘ Fin.rev) : G 𝕜 n).val a a‖ ^ ((dk 𝕜 : ℝ) * (ν a + (rhoB n a).re))) = c at hsc
  have c0 : 0 ≤ c := by rw [← hc]; exact Finset.prod_nonneg fun a _ => by positivity
  have s1 : ∀ Y : AboveDiagonalIndex₃ n → 𝕜, ENNReal.ofReal (ph ν (Jn n 𝕜 * (uG Y * (uG y * ExpDiagonalMatrix t * k)))) =
      ENNReal.ofReal c * F (diagonal (cf (-t)) *ᵥ (rT (uG y).val Y + cU (uG y))) := fun Y => by
    rw [← hFa, ← ENNReal.ofReal_mul c0]
    congr 1
    have e : Jn n 𝕜 * (uG Y * (uG y * ExpDiagonalMatrix t * k)) =
        ExpDiagonalMatrix (t ∘ Fin.rev) * (Jn n 𝕜 * uG (diagonal (cf (-t)) *ᵥ (rT (uG y).val Y + cU (uG y)))) * k := by
      rw [← mul_assoc (uG Y), ← mul_assoc (uG Y), unitriangular_mul_eq_rightMulCoord (unitriangularOf_unipotent y), uG_mul_Dt_eq_Dt_mul_uG, ← mul_assoc, ← mul_assoc, ← mul_assoc, longWeyl_mul_expDiagonal]
    rw [e, LocalHarmonicAnalysis.Lr.F.ph_mul_of_mem_maximalCompact LocalHarmonicAnalysis.Lr.ext _ _ hk, LocalHarmonicAnalysis.Lr.F.ph_triangular_mul_eq LocalHarmonicAnalysis.Lr.ext _ (by rw [Dt_eq_diagonal_exp]; exact blockTriangular_diagonal _), hc]
  simp only [s1]
  have hC : Measurable fun Z : AboveDiagonalIndex₃ n → 𝕜 => diagonal (cf (-t)) *ᵥ Z :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have s2 := (tR_mp (unitriangularOf_unipotent y)).lintegral_comp (f := fun Z => F (diagonal (cf (-t)) *ᵥ Z)) (hF.comp hC)
  have s3 : ∫⁻ Y, ENNReal.ofReal c * F (diagonal (cf (-t)) *ᵥ (rT (uG y).val Y + cU (uG y))) =
      ENNReal.ofReal c * ∫⁻ Y, F (diagonal (cf (-t)) *ᵥ (rT (uG y).val Y + cU (uG y))) :=
    lintegral_const_mul _ ((hF.comp hC).comp (tR_mp (unitriangularOf_unipotent y)).measurable)
  rw [s3, s2, lint_mv (det_diagonal_scaling_ne_zero t) F, ← mul_assoc, ← ENNReal.ofReal_mul c0, hsc, mul_comm]
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem J_mem : Jn n 𝕜 ∈ MaximalCompactGL 𝕜 n := Loc.mem_unitaryMaximalCompact.2 (by
  have e : (Jn n 𝕜).valᴴ = (Jn n 𝕜).val := by
    ext i j
    have : i = j.rev ↔ j = i.rev := ⟨fun h => by simp [h], fun h => by simp [h]⟩
    simp [conjTranspose_apply, Jn_val, this, apply_ite star]
  rw [e, ← Units.val_mul, Jn_mul_self_eq_one, Units.val_one])
theorem tr_mem {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : tr k ∈ MaximalCompactGL 𝕜 n := Loc.mem_unitaryMaximalCompact.2 (by
  have e : (k⁻¹).val = k.valᴴ := Units.inv_eq_of_mul_eq_one_left (Loc.mem_unitaryMaximalCompact.1 hk)
  show ((k⁻¹).valᵀ)ᴴ * (k⁻¹).valᵀ = 1
  have e2 : (k.valᴴᵀ)ᴴ = k.valᵀ := by ext i j; simp [conjTranspose_apply, transpose_apply]
  rw [e, e2, ← transpose_mul, Loc.mem_unitaryMaximalCompact.1 hk, transpose_one])
theorem tr_J : tr (Jn n 𝕜) = Jn n 𝕜 := Units.ext (by
  show ((Jn n 𝕜)⁻¹).valᵀ = _
  rw [Jn_inv_eq_self, Jn_transpose_eq_self])
theorem mul_J (x : G 𝕜 n) (r c) : (x * Jn n 𝕜).val r c = x.val r c.rev := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single c.rev]
  · simp [Jn_val]
  · intro b _ hb
    have : c ≠ b.rev := fun h => hb (by simp [h])
    simp [Jn_val, this]
  · simp
theorem J_conj (x : G 𝕜 n) (r c) : (Jn n 𝕜 * x * Jn n 𝕜).val r c = x.val r.rev c.rev := by
  rw [mul_J, J_mul _ Jn_val]
theorem blockTriangular_inv₃ {b : G 𝕜 n} (hb : b.val.BlockTriangular id) : (b⁻¹).val.BlockTriangular id := by
  have := b.invertible
  rw [Matrix.coe_units_inv]; exact blockTriangular_inv_of_blockTriangular hb
theorem inv_diag {b : G 𝕜 n} (hb : b.val.BlockTriangular id) (a) : (b⁻¹).val a a = (b.val a a)⁻¹ := by
  have := LocalHarmonicAnalysis.Lr.F.tri_diag hb (blockTriangular_inv₃ hb) a
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem tr_low {b : G 𝕜 n} (hb : b.val.BlockTriangular id) : (tr b).valᵀ.BlockTriangular id := by
  show ((b⁻¹).valᵀ)ᵀ.BlockTriangular id
  rw [transpose_transpose]; exact blockTriangular_inv₃ hb
theorem tr_diag {b : G 𝕜 n} (hb : b.val.BlockTriangular id) (a) : (tr b).val a a = (b.val a a)⁻¹ := by
  show ((b⁻¹).valᵀ) a a = _
  rw [transpose_apply, inv_diag hb]
def Low (μ : Fin n → ℝ) (F : G 𝕜 n → ℝ≥0∞) : Prop := ∀ b g : G 𝕜 n, b.valᵀ.BlockTriangular id →
  F (b * g) = ENNReal.ofReal (∏ a, ‖b.val a a‖ ^ ((dk 𝕜 : ℝ) * (μ a - (rhoB n a).re))) * F g
theorem low_bd {μ : Fin n → ℝ} {F : G 𝕜 n → ℝ≥0∞} (hF : Low μ F) {C : ℝ≥0∞} (hC : ∀ k ∈ MaximalCompactGL 𝕜 n, F k ≤ C) (g : G 𝕜 n) :
    F g ≤ C * ENNReal.ofReal (ph (μ ∘ Fin.rev) (Jn n 𝕜 * g)) := by
  obtain ⟨b, k, hk, hb, e⟩ := BadulescuRenardClassification.iwasawa_decomposition₂ (Jn n 𝕜 * g)
  have e1 : g = (Jn n 𝕜 * b * Jn n 𝕜) * (Jn n 𝕜 * k) := by
    have : g = Jn n 𝕜 * (b * k) := by rw [← e, ← mul_assoc, Jn_mul_self_eq_one, one_mul]
    rw [this, mul_assoc _ (Jn n 𝕜), ← mul_assoc (Jn n 𝕜) (Jn n 𝕜) k, Jn_mul_self_eq_one, one_mul, mul_assoc]
  have low : (Jn n 𝕜 * b * Jn n 𝕜).valᵀ.BlockTriangular id := fun i j hij => by
    rw [transpose_apply, J_conj]
    exact hb (Fin.rev_lt_rev.2 hij)
  have hp : ph (μ ∘ Fin.rev) (b * k) = ∏ a, ‖b.val a a‖ ^ ((dk 𝕜 : ℝ) * (μ a.rev + (rhoB n a).re)) := by
    rw [LocalHarmonicAnalysis.Lr.F.ph_triangular_mul_eq LocalHarmonicAnalysis.Lr.ext _ hb, LocalHarmonicAnalysis.Lr.F.ph_eq_one_of_mem_KK LocalHarmonicAnalysis.Lr.ext _ hk, mul_one]; rfl
  have hq : (∏ a, ‖(Jn n 𝕜 * b * Jn n 𝕜).val a a‖ ^ ((dk 𝕜 : ℝ) * (μ a - (rhoB n a).re))) =
      ∏ a, ‖b.val a a‖ ^ ((dk 𝕜 : ℝ) * (μ a.rev + (rhoB n a).re)) := by
    rw [← Equiv.prod_comp Fin.revPerm (fun a => ‖b.val a a‖ ^ ((dk 𝕜 : ℝ) * (μ a.rev + (rhoB n a).re)))]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, J_conj, rho_rev, sub_eq_add_neg]
  conv_lhs => rw [e1, hF _ _ low, hq, ← hp]
  rw [e, mul_comm]
  gcongr
  exact hC _ (mul_mem J_mem hk)
theorem low_tr {μ : Fin n → ℝ} {F : G 𝕜 n → ℝ≥0∞} (hF : Low μ F) {C : ℝ≥0∞} (hC : ∀ k ∈ MaximalCompactGL 𝕜 n, F k ≤ C) (x : G 𝕜 n) :
    F (tr x) ≤ C * ENNReal.ofReal (∏ a, dI x a ^ ((dk 𝕜 : ℝ) * ((rhoB n a).re - μ a))) := by
  obtain ⟨b, k, hk, hb, rfl⟩ := BadulescuRenardClassification.iwasawa_decomposition₂ x
  have hq : (∏ a, ‖(tr b).val a a‖ ^ ((dk 𝕜 : ℝ) * (μ a - (rhoB n a).re))) =
      ∏ a, dI (b * k) a ^ ((dk 𝕜 : ℝ) * ((rhoB n a).re - μ a)) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [(LocalHarmonicAnalysis.Lr.ext n).2.1 _ _ hb hk, tr_diag hb, norm_inv, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
    congr 1; ring
  rw [tr_mul, hF _ _ (tr_low hb), hq, mul_comm]
  gcongr
  exact hC _ (tr_mem hk)
theorem ph_tr_Jn_mul_eq_prod (μ : Fin n → ℝ) (y : G 𝕜 n) :
    ph μ (tr (Jn n 𝕜 * y)) = ∏ a, dI y a ^ ((dk 𝕜 : ℝ) * ((rhoB n a).re - μ a.rev)) := by
  obtain ⟨b, k, hk, hb, rfl⟩ := BadulescuRenardClassification.iwasawa_decomposition₂ y
  have e1 : tr (Jn n 𝕜 * (b * k)) = (Jn n 𝕜 * tr b * Jn n 𝕜) * (Jn n 𝕜 * tr k) := by
    rw [tr_mul, tr_mul, tr_J, mul_assoc _ (Jn n 𝕜), ← mul_assoc (Jn n 𝕜) (Jn n 𝕜), Jn_mul_self_eq_one, one_mul, mul_assoc]
  have up : (Jn n 𝕜 * tr b * Jn n 𝕜).val.BlockTriangular id := fun i j hij => by
    rw [J_conj]
    exact tr_low hb (Fin.rev_lt_rev.2 hij)
  rw [e1, LocalHarmonicAnalysis.Lr.F.ph_triangular_mul_eq LocalHarmonicAnalysis.Lr.ext _ up, LocalHarmonicAnalysis.Lr.F.ph_eq_one_of_mem_KK LocalHarmonicAnalysis.Lr.ext _ (mul_mem J_mem (tr_mem hk)), mul_one,
    ← Equiv.prod_comp Fin.revPerm (fun a => dI (b * k) a ^ ((dk 𝕜 : ℝ) * ((rhoB n a).re - μ a.rev)))]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, J_conj]
  rw [(LocalHarmonicAnalysis.Lr.ext n).2.1 _ _ hb hk, tr_diag hb, norm_inv, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), rho_rev]
  congr 1; ring
theorem norm_dt_eq_prod_dI₂ (x : G 𝕜 n) : ‖dt x‖ = ∏ a, dI x a := by
  rw [dt, ← minorBound_zero_eq_norm_det]; simp [RowExteriorNorm]
theorem norm_dt_rpow_eq_prod (x : G 𝕜 n) (r : ℝ) : ‖dt x‖ ^ r = ∏ a, dI x a ^ r := by
  rw [norm_dt_eq_prod_dI₂, Real.finsetProd_rpow _ _ fun a _ => (LocalHarmonicAnalysis.Lr.F.iwasawaDiag_pos x a).le]
def pn (M : Matrix (Fin n) (Fin m) 𝕜) : ℝ := ‖(fun a b => M a b : Fin n → Fin m → 𝕜)‖
theorem pn_nonneg₂ (M : Matrix (Fin n) (Fin m) 𝕜) : 0 ≤ pn M := norm_nonneg _
theorem norm_entry_le_supNorm (M : Matrix (Fin n) (Fin m) 𝕜) (a b) : ‖M a b‖ ≤ pn M :=
  (norm_le_pi_norm (fun b => M a b) b).trans (norm_le_pi_norm (fun a b => M a b) a)
theorem pn_le_of_entry_le {M : Matrix (Fin n) (Fin m) 𝕜} {R : ℝ} (h0 : 0 ≤ R) (h : ∀ a b, ‖M a b‖ ≤ R) : pn M ≤ R :=
  (pi_norm_le_iff_of_nonneg h0).2 fun a => (pi_norm_le_iff_of_nonneg h0).2 fun b => h a b
theorem supNorm_transpose (M : Matrix (Fin n) (Fin n) 𝕜) : pn Mᵀ = pn M :=
  le_antisymm (pn_le_of_entry_le (pn_nonneg₂ _) fun a b => norm_entry_le_supNorm M b a) (pn_le_of_entry_le (pn_nonneg₂ _) fun a b => norm_entry_le_supNorm Mᵀ b a)
theorem pn_mul_le₂ {l : ℕ} (A : Matrix (Fin n) (Fin l) 𝕜) (B : Matrix (Fin l) (Fin m) 𝕜) : pn (A * B) ≤ l * pn A * pn B := by
  refine pn_le_of_entry_le (by have := pn_nonneg₂ A; have := pn_nonneg₂ B; positivity) fun a b => ?_
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun c _ => (norm_mul_le _ _).trans
    (mul_le_mul (norm_entry_le_supNorm A a c) (norm_entry_le_supNorm B c b) (norm_nonneg _) (pn_nonneg₂ A))).trans ?_
  simp [mul_assoc]
def wt (N : ℕ) (M : Matrix (Fin n) (Fin m) 𝕜) : ℝ := ((1 + pn M) ^ N)⁻¹
theorem wt_nn (N : ℕ) (M : Matrix (Fin n) (Fin m) 𝕜) : 0 ≤ wt N M := by have := pn_nonneg₂ M; unfold wt; positivity
theorem wt_of {n' m' : ℕ} (N : ℕ) {P : Matrix (Fin n) (Fin m) 𝕜} {Q : Matrix (Fin n') (Fin m') 𝕜} {c : ℝ} (c0 : 0 ≤ c)
    (h : pn Q ≤ c * pn P) : wt N P ≤ (1 + c) ^ N * wt N Q := by
  have p0 := pn_nonneg₂ P
  have q0 := pn_nonneg₂ Q
  have e : 1 + pn Q ≤ (1 + c) * (1 + pn P) := by nlinarith
  unfold wt
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) e N
theorem K_ent {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (a b) : ‖k.val a b‖ ≤ 1 := by
  have h := K_row hk a
  have : ‖k.val a b‖ ^ 2 ≤ ∑ c, ‖k.val a c‖ ^ 2 :=
    Finset.single_le_sum (f := fun c => ‖k.val a c‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
  rw [h] at this
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith) |>.trans' (le_abs_self _)
theorem supNorm_le_one_of_mem_maximalCompact {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : pn k.val ≤ 1 := pn_le_of_entry_le zero_le_one (K_ent hk)
theorem wt_K (N : ℕ) (M : G 𝕜 n) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : wt N (M * k).val ≤ (1 + n) ^ N * wt N M.val := by
  refine wt_of N (Nat.cast_nonneg n) ?_
  have e : M.val = (M * k).val * (k⁻¹).val := by rw [← Units.val_mul]; simp
  conv_lhs => rw [e]
  refine (pn_mul_le₂ _ _).trans ?_
  have := supNorm_le_one_of_mem_maximalCompact (inv_mem hk)
  have := pn_nonneg₂ (M * k).val
  nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (pn_nonneg₂ (M * k).val)]
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem integrable_inv_one_add_exp_pow_mul_exp {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : c < m) :
    Integrable fun t : ℝ => ((1 + Real.exp t) ^ m)⁻¹ * Real.exp (c * t) := by
  have cont : Continuous fun t : ℝ => ((1 + Real.exp t) ^ m)⁻¹ * Real.exp (c * t) :=
    Continuous.mul (Continuous.inv₀ (by fun_prop) fun t => by positivity) (by fun_prop)
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (integrableOn_exp_mul_Iic hc 0) cont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have : ((1 + Real.exp t) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.exp_pos t]))
    calc _ ≤ 1 * Real.exp (c * t) := by gcongr
      _ = _ := one_mul _
  · refine Integrable.mono' (integrableOn_exp_mul_Ioi (a := c - m) (by linarith) 0) cont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have : ((1 + Real.exp t) ^ m)⁻¹ ≤ (Real.exp t ^ m)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) m)
    calc _ ≤ (Real.exp t ^ m)⁻¹ * Real.exp (c * t) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
def ps0 (m : ℕ) (z : 𝕜) : ℝ := ((1 + ‖z‖) ^ m)⁻¹
theorem decayWeight_nonneg₂ (m : ℕ) (z : 𝕜) : 0 ≤ ps0 m z := by unfold ps0; positivity
theorem integrable_decayWeight₂ : Integrable (ps0 (𝕜 := 𝕜) (dk 𝕜 + 1)) := by
  have := integrable_one_add_norm (E := 𝕜) (μ := volume) (r := ((dk 𝕜 + 1 : ℕ) : ℝ)) (by push_cast; simp [dk])
  refine this.congr (ae_of_all _ fun z => ?_)
  show (1 + ‖z‖) ^ (-((dk 𝕜 + 1 : ℕ) : ℝ)) = _
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]; rfl
theorem B1_fin {ι : Type} [Fintype ι] : ∫⁻ Z : ι → 𝕜, ENNReal.ofReal (∏ p, ps0 (dk 𝕜 + 1) (Z p)) ≠ ⊤ :=
  (Integrable.fintype_prod (fun _ : ι => integrable_decayWeight₂ (𝕜 := 𝕜))).lintegral_lt_top.ne
def dE (t : ℝ) : 𝕜 := ((Real.exp t : ℝ) : 𝕜)
theorem matrixWeight_unitriangular_mul_expDiagonal_le (m m' : ℕ) (Y : AboveDiagonalIndex₃ n → 𝕜) (t : Fin n → ℝ) :
    wt (m * Fintype.card (AboveDiagonalIndex₃ n) + m' * n) (uG Y * ExpDiagonalMatrix t : G 𝕜 n).val ≤
      (∏ p : AboveDiagonalIndex₃ n, ps0 m (dE (t p.1.2) * Y p)) * ∏ a, ((1 + Real.exp (t a)) ^ m')⁻¹ := by
  have P0 := pn_nonneg₂ (uG Y * ExpDiagonalMatrix t : G 𝕜 n).val
  have h1 : ∀ p : AboveDiagonalIndex₃ n, 1 + ‖dE (𝕜 := 𝕜) (t p.1.2) * Y p‖ ≤ 1 + pn (uG Y * ExpDiagonalMatrix t : G 𝕜 n).val := fun p => by
    have := norm_entry_le_supNorm (uG Y * ExpDiagonalMatrix t : G 𝕜 n).val p.1.1 p.1.2
    rw [unitriangular_mul_expDiagonal_apply, Matrix.add_apply, Matrix.one_apply_ne p.2.ne, zero_add, strictUpper_apply, mul_comm] at this
    change ‖dE (𝕜 := 𝕜) _ * Y p‖ ≤ _ at this
    linarith
  have h2 : ∀ a, 1 + Real.exp (t a) ≤ 1 + pn (uG Y * ExpDiagonalMatrix t : G 𝕜 n).val := fun a => by
    have := norm_entry_le_supNorm (uG Y * ExpDiagonalMatrix t : G 𝕜 n).val a a
    rw [unitriangular_mul_expDiagonal_diag, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)] at this
    linarith
  simp only [ps0]
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, ← mul_inv, wt]
  refine inv_anti₀ (mul_pos (Finset.prod_pos fun p _ => by positivity) (Finset.prod_pos fun p _ => by positivity)) ?_
  have c1 : ((1 + pn (uG Y * ExpDiagonalMatrix t : G 𝕜 n).val) ^ m) ^ Fintype.card (AboveDiagonalIndex₃ n) = ∏ p : AboveDiagonalIndex₃ n, (1 + pn (uG Y * ExpDiagonalMatrix t : G 𝕜 n).val) ^ m := by
    rw [Finset.prod_const, Finset.card_univ]
  have c2 : ((1 + pn (uG Y * ExpDiagonalMatrix t : G 𝕜 n).val) ^ m') ^ n = ∏ a : Fin n, (1 + pn (uG Y * ExpDiagonalMatrix t : G 𝕜 n).val) ^ m' := by simp
  rw [pow_add, mul_comm m, pow_mul', mul_comm m', pow_mul', c1, c2]
  exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => pow_le_pow_left₀ (by positivity) (h1 p) m)
    (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => pow_le_pow_left₀ (by positivity) (h2 p) m')
    (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
def SolvableMeasureDensity (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (t : Fin n → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i)))
theorem Dn_meas : Measurable (SolvableMeasureDensity 𝕜 n) := by
  unfold SolvableMeasureDensity; exact (by fun_prop : Continuous fun t : Fin n → ℝ => Real.exp (-(2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i))).measurable.ennreal_ofReal
theorem lint_νS {H : G 𝕜 n → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x ∂νS 𝕜 n = ∫⁻ t, SolvableMeasureDensity 𝕜 n t * ∫⁻ k : MaximalCompactGL 𝕜 n, H (ExpDiagonalMatrix t * k.1) ∂hm _ := by
  have e : (dg : (Fin n → ℝ) → G 𝕜 n) = ExpDiagonalMatrix := funext diagonal_eq_expDiagonal
  have c : Continuous fun p : (Fin n → ℝ) × MaximalCompactGL 𝕜 n => (dg p.1 * p.2.1 : G 𝕜 n) := by
    rw [e]; exact (continuous_Dt.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have h1 : Measurable fun p : (Fin n → ℝ) × MaximalCompactGL 𝕜 n => H (ExpDiagonalMatrix p.1 * p.2.1) := by
    rw [← e]; exact hH.comp c.measurable
  unfold νS
  rw [lintegral_map hH c.measurable, e, lintegral_prod _ h1.aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul _ Dn_meas h1.lintegral_prod_right'
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem wt_cont (N : ℕ) : Continuous (wt N : Matrix (Fin n) (Fin m) 𝕜 → ℝ) := by
  have : Continuous (pn : Matrix (Fin n) (Fin m) 𝕜 → ℝ) := continuous_norm.comp continuous_id
  unfold wt
  exact Continuous.inv₀ (by fun_prop) fun M => by have := pn_nonneg₂ M; positivity
theorem idT (e t : Fin n → ℝ) : Real.exp (-(2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i)) *
    (∏ a, Real.exp (t a) ^ ((dk 𝕜 : ℝ) * (e a + ((n : ℝ) - 1 - a)))) * (Real.exp (∑ a : Fin n, (a : ℝ) * t a) ^ dk 𝕜)⁻¹ =
    ∏ a, Real.exp ((dk 𝕜 : ℝ) * e a * t a) := by
  simp only [← Real.exp_mul]
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rho_r]; ring
theorem norm_det_diagonal_dE (t : Fin n → ℝ) : ‖(diagonal fun p : AboveDiagonalIndex₃ n => dE (𝕜 := 𝕜) (t p.1.2)).det‖ = Real.exp (∑ a : Fin n, (a : ℝ) * t a) := by
  rw [det_diagonal, norm_prod, ← sum_snd, Real.exp_sum]
  exact Finset.prod_congr rfl fun p _ => by rw [dE, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
theorem det_diagonal_dE_ne_zero (t : Fin n → ℝ) : (diagonal fun p : AboveDiagonalIndex₃ n => dE (𝕜 := 𝕜) (t p.1.2)).det ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_det_diagonal_dE]; exact (Real.exp_pos _).ne'
theorem key_t {N' : ℕ} (m' : ℕ) (e t : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n)
    (hN' : N' = (dk 𝕜 + 1) * Fintype.card (AboveDiagonalIndex₃ n) + m' * n) :
    SolvableMeasureDensity 𝕜 n t * ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, ENNReal.ofReal (wt N' (uG Y * (ExpDiagonalMatrix t * k)).val) *
      ENNReal.ofReal (∏ a, dI (uG Y * (ExpDiagonalMatrix t * k)) a ^ ((dk 𝕜 : ℝ) * (e a + ((n : ℝ) - 1 - a)))) ≤
    ENNReal.ofReal ((1 + n) ^ N' * ∏ a, (((1 + Real.exp (t a)) ^ m')⁻¹ * Real.exp ((dk 𝕜 : ℝ) * e a * t a))) *
      ∫⁻ Z : AboveDiagonalIndex₃ n → 𝕜, ENNReal.ofReal (∏ p, ps0 (dk 𝕜 + 1) (Z p)) := by
  set R : ℝ := ∏ a, ((1 + Real.exp (t a)) ^ m')⁻¹ with hR
  set w : ℝ := ∏ a, Real.exp (t a) ^ ((dk 𝕜 : ℝ) * (e a + ((n : ℝ) - 1 - a))) with hw
  have R0 : 0 ≤ R := Finset.prod_nonneg fun _ _ => by positivity
  have w0 : 0 ≤ w := Finset.prod_nonneg fun _ _ => by positivity
  have n0 : (0 : ℝ) ≤ (1 + n) ^ N' := by positivity
  have s1 : ∀ Y : AboveDiagonalIndex₃ n → 𝕜, ENNReal.ofReal (wt N' (uG Y * (ExpDiagonalMatrix t * k)).val) *
      ENNReal.ofReal (∏ a, dI (uG Y * (ExpDiagonalMatrix t * k)) a ^ ((dk 𝕜 : ℝ) * (e a + ((n : ℝ) - 1 - a)))) ≤
      ENNReal.ofReal ((1 + n) ^ N' * R * w) * ENNReal.ofReal (∏ p : AboveDiagonalIndex₃ n, ps0 (dk 𝕜 + 1) (((diagonal fun p : AboveDiagonalIndex₃ n => dE (𝕜 := 𝕜) (t p.1.2)) *ᵥ Y) p)) := fun Y => by
    have e1 : (∏ a, dI (uG Y * (ExpDiagonalMatrix t * k)) a ^ ((dk 𝕜 : ℝ) * (e a + ((n : ℝ) - 1 - a)))) = w := by
      rw [← mul_assoc]; exact Finset.prod_congr rfl fun a _ => by rw [dI_iwasawa_eq_exp _ _ hk]
    have e2 : ∏ p : AboveDiagonalIndex₃ n, ps0 (dk 𝕜 + 1) (((diagonal fun p : AboveDiagonalIndex₃ n => dE (𝕜 := 𝕜) (t p.1.2)) *ᵥ Y) p) =
        ∏ p : AboveDiagonalIndex₃ n, ps0 (dk 𝕜 + 1) (dE (t p.1.2) * Y p) :=
      Finset.prod_congr rfl fun p _ => by rw [mulVec_diagonal]
    have P0 : 0 ≤ ∏ p : AboveDiagonalIndex₃ n, ps0 (dk 𝕜 + 1) (dE (𝕜 := 𝕜) (t p.1.2) * Y p) := Finset.prod_nonneg fun _ _ => decayWeight_nonneg₂ _ _
    rw [e1, e2, ← ENNReal.ofReal_mul (wt_nn _ _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := wt_K N' (uG Y * ExpDiagonalMatrix t) hk
    have h2 := matrixWeight_unitriangular_mul_expDiagonal_le (dk 𝕜 + 1) m' Y t
    rw [← hN', ← hR] at h2
    rw [← mul_assoc] 
    calc _ ≤ ((1 + n) ^ N' * ((∏ p : AboveDiagonalIndex₃ n, ps0 (dk 𝕜 + 1) (dE (t p.1.2) * Y p)) * R)) * w :=
          mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 n0)) w0
      _ = _ := by ring
  have hC : Measurable fun Z : AboveDiagonalIndex₃ n → 𝕜 => (diagonal fun p : AboveDiagonalIndex₃ n => dE (𝕜 := 𝕜) (t p.1.2)) *ᵥ Z :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hps : Continuous (ps0 (𝕜 := 𝕜) (dk 𝕜 + 1)) := by
    unfold ps0; exact Continuous.inv₀ (by fun_prop) fun z => by positivity
  have hF : Measurable fun Z : AboveDiagonalIndex₃ n → 𝕜 => ENNReal.ofReal (∏ p, ps0 (dk 𝕜 + 1) (Z p)) :=
    (continuous_finsetProd _ fun p _ => hps.comp (continuous_apply p)).measurable.ennreal_ofReal
  have e3 := lint_mv (det_diagonal_dE_ne_zero (𝕜 := 𝕜) t) fun Z => ENNReal.ofReal (∏ p, ps0 (dk 𝕜 + 1) (Z p))
  calc _ ≤ SolvableMeasureDensity 𝕜 n t * ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, ENNReal.ofReal ((1 + n) ^ N' * R * w) * ENNReal.ofReal (∏ p : AboveDiagonalIndex₃ n, ps0 (dk 𝕜 + 1) (((diagonal fun p : AboveDiagonalIndex₃ n => dE (𝕜 := 𝕜) (t p.1.2)) *ᵥ Y) p)) := by
        exact mul_le_mul' le_rfl (lintegral_mono s1)
    _ = _ := by
      have hG : Measurable fun Y : AboveDiagonalIndex₃ n → 𝕜 => ENNReal.ofReal (∏ p : AboveDiagonalIndex₃ n, ps0 (dk 𝕜 + 1) (((diagonal fun p : AboveDiagonalIndex₃ n => dE (𝕜 := 𝕜) (t p.1.2)) *ᵥ Y) p)) := hF.comp hC
      rw [lintegral_const_mul _ hG, e3, SolvableMeasureDensity, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have := idT (𝕜 := 𝕜) e t
      rw [norm_det_diagonal_dE, Finset.prod_mul_distrib, ← hR, ← this, ← hw]
      ring
theorem lintegral_matrixWeight_mul_iwasawaDiagonal_ne_top (hI : IwasawaMeasureFormula) {e : Fin n → ℝ} (he : ∀ a, 0 < e a) : ∃ N : ℕ,
    ∫⁻ x : G 𝕜 n, ENNReal.ofReal (wt N x.val) * ENNReal.ofReal (∏ a, dI x a ^ ((dk 𝕜 : ℝ) * (e a + ((n : ℝ) - 1 - a)))) ∂μG 𝕜 n ≠ ⊤ := by
  have hd : (0 : ℝ) < dk 𝕜 := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := 𝕜)
  obtain ⟨m', hm0⟩ := exists_nat_gt (∑ a, (dk 𝕜 : ℝ) * e a)
  have hlt : ∀ a, (dk 𝕜 : ℝ) * e a < m' := fun a => lt_of_le_of_lt
    (Finset.single_le_sum (f := fun a => (dk 𝕜 : ℝ) * e a) (fun i _ => (mul_pos hd (he i)).le) (Finset.mem_univ a)) hm0
  obtain ⟨N, hN⟩ : ∃ N, N = (dk 𝕜 + 1) * Fintype.card (AboveDiagonalIndex₃ n) + m' * n := ⟨_, rfl⟩
  refine ⟨N, ?_⟩
  obtain ⟨-, ⟨c, c0, ct, hc⟩, -⟩ := hI 𝕜 n
  have cf' : Continuous fun x : G 𝕜 n => wt N x.val := (wt_cont N).comp Units.continuous_val
  have cW : Continuous fun x : G 𝕜 n => ∏ a, dI x a ^ ((dk 𝕜 : ℝ) * (e a + ((n : ℝ) - 1 - a))) :=
    continuous_finsetProd _ fun a _ => (LocalHarmonicAnalysis.Lr.F.continuous_dI_apply LocalHarmonicAnalysis.Lr.ext a).rpow_const fun g => .inl (LocalHarmonicAnalysis.Lr.F.iwasawaDiag_pos g a).ne'
  have hf : Measurable fun x : G 𝕜 n => ENNReal.ofReal (wt N x.val) * ENNReal.ofReal (∏ a, dI x a ^ ((dk 𝕜 : ℝ) * (e a + ((n : ℝ) - 1 - a)))) :=
    cf'.measurable.ennreal_ofReal.mul cW.measurable.ennreal_ofReal
  generalize hfd : (fun x : G 𝕜 n => ENNReal.ofReal (wt N x.val) * ENNReal.ofReal (∏ a, dI x a ^ ((dk 𝕜 : ℝ) * (e a + ((n : ℝ) - 1 - a))))) = f at hf
  have hfa : ∀ x : G 𝕜 n, ENNReal.ofReal (wt N x.val) * ENNReal.ofReal (∏ a, dI x a ^ ((dk 𝕜 : ℝ) * (e a + ((n : ℝ) - 1 - a)))) = f x := fun x => by rw [← hfd]
  try simp only [hfa]
  rw [hc f hf]
  have hu : (uN : (NP n → 𝕜) → G 𝕜 n) = uG := funext G1.unipotentChart_eq_unitriangular
  have hj : Measurable fun q : (AboveDiagonalIndex₃ n → 𝕜) × G 𝕜 n => f (uG q.1 * q.2) :=
    hf.comp ((continuous_unitriangularOf.comp continuous_fst).mul continuous_snd).measurable
  have hH : Measurable fun x : G 𝕜 n => ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, f (uG Y * x) := hj.lintegral_prod_left'
  rw [hu, lint_νS hH]
  refine ENNReal.mul_ne_top ct ?_
  set T : (Fin n → ℝ) → ℝ := fun t => ∏ a, (((1 + Real.exp (t a)) ^ m')⁻¹ * Real.exp ((dk 𝕜 : ℝ) * e a * t a)) with hT
  have iT : Integrable T := Integrable.fintype_prod fun a => integrable_inv_one_add_exp_pow_mul_exp (mul_pos hd (he a)) (hlt a)
  have B0 := B1_fin (𝕜 := 𝕜) (ι := AboveDiagonalIndex₃ n)
  have hb : ∀ t, SolvableMeasureDensity 𝕜 n t * ∫⁻ k : MaximalCompactGL 𝕜 n, (∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, f (uG Y * (ExpDiagonalMatrix t * k.1))) ∂hm _ ≤
      ENNReal.ofReal ((1 + n) ^ N) * ENNReal.ofReal (T t) * ∫⁻ Z : AboveDiagonalIndex₃ n → 𝕜, ENNReal.ofReal (∏ p, ps0 (dk 𝕜 + 1) (Z p)) := fun t => by
    have hm1 : Measurable fun k : MaximalCompactGL 𝕜 n => ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, f (uG Y * (ExpDiagonalMatrix t * k.1)) :=
      hH.comp (continuous_const.mul continuous_subtype_val).measurable
    rw [← lintegral_const_mul _ hm1]
    refine (lintegral_mono fun k => ?_).trans (by
      have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
      rw [lintegral_const, measure_univ, mul_one])
    have := key_t (𝕜 := 𝕜) m' e t k.2 hN
    simp only [hfa] at this
    rwa [ENNReal.ofReal_mul (by positivity)] at this
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
  rw [lintegral_mul_const' _ _ B0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top iT.lintegral_lt_top.ne) B0
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem prod_dI_rpow_mul_norm_dt_rpow (x : G 𝕜 n) (A : Fin n → ℝ) (B : ℝ) :
    (∏ a, dI x a ^ A a) * ‖dt x‖ ^ B = ∏ a, dI x a ^ (A a + B) := by
  rw [norm_dt_rpow_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => (Real.rpow_add (LocalHarmonicAnalysis.Lr.F.iwasawaDiag_pos x a) _ _).symm
theorem norm_det_mul₄ (x y : G 𝕜 n) : ‖dt (x * y)‖ = ‖dt x‖ * ‖dt y‖ := by
  simp [dt, Units.val_mul, Matrix.det_mul]
theorem fin_of_le {X : Type} [MeasurableSpace X] {μ : Measure X} {Ψ g : X → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤) (h : ∀ x, Ψ x ≤ C * g x)
    (hg : ∫⁻ x, g x ∂μ ≠ ⊤) : ∫⁻ x, Ψ x ∂μ ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h)
  rw [lintegral_const_mul' _ _ hC]
  exact ENNReal.mul_ne_top hC hg
theorem wt_tr (N : ℕ) (M : Matrix (Fin n) (Fin n) 𝕜) : wt N Mᵀ = wt N M := by rw [wt, supNorm_transpose, wt]
theorem lintegral_matrixWeight_mul_comp_inv_ne_top (hI : IwasawaMeasureFormula) {μ : Fin n → ℝ} {σ : ℝ} (hσ : ∀ a, μ a - 1 < σ) : ∃ N : ℕ, ∀ F : G 𝕜 n → ℝ≥0∞, Measurable F → Low μ F →
    ∀ C : ℝ≥0∞, C ≠ ⊤ → (∀ k ∈ MaximalCompactGL 𝕜 n, F k ≤ C) →
    ∫⁻ h : G 𝕜 n, ENNReal.ofReal (wt N h.val) * F h⁻¹ * ENNReal.ofReal (‖dt h‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) + 1) / 2))) ∂μG 𝕜 n ≠ ⊤ := by
  obtain ⟨N, hN⟩ := lintegral_matrixWeight_mul_iwasawaDiagonal_ne_top (𝕜 := 𝕜) hI (e := fun a => σ - μ a + 1) fun a => by linarith [hσ a]
  refine ⟨N, fun F hF hL C hC hK => ?_⟩
  have cd : Continuous fun h : G 𝕜 n => ‖dt h‖ := continuous_norm.comp (Continuous.matrix_det Units.continuous_val)
  have hΨ : Measurable fun h : G 𝕜 n => ENNReal.ofReal (wt N (h⁻¹).val) * F h *
      ENNReal.ofReal (‖dt h⁻¹‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) + 1) / 2))) := by
    refine (((wt_cont N).comp (Units.continuous_val.comp continuous_inv)).measurable.ennreal_ofReal.mul hF).mul ?_
    exact ((cd.comp continuous_inv).measurable.pow_const _).ennreal_ofReal
  have e1 := (measurePreserving_inv (μG 𝕜 n)).lintegral_comp hΨ
  simp only [inv_inv] at e1
  rw [e1]
  conv_lhs => rw [← G1.map_tr (𝕜 := 𝕜) (n := n)]
  rw [lintegral_map hΨ G1.tr_cont.measurable]
  refine fin_of_le hC (fun x => ?_) hN
  have e2 : ((tr x)⁻¹).val = x.valᵀ := rfl
  have e3 : ‖dt (tr x)⁻¹‖ = ‖dt x‖ := by rw [dt, e2, det_transpose]; rfl
  have hex : (∏ a, dI x a ^ ((dk 𝕜 : ℝ) * ((rhoB n a).re - μ a))) * ‖dt x‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) + 1) / 2)) =
      ∏ a, dI x a ^ ((dk 𝕜 : ℝ) * ((σ - μ a + 1) + ((n : ℝ) - 1 - a))) := by
    rw [prod_dI_rpow_mul_norm_dt_rpow]
    exact Finset.prod_congr rfl fun a _ => by rw [rho_r]; congr 1; ring
  have pn0 : 0 ≤ ∏ a, dI x a ^ ((dk 𝕜 : ℝ) * ((rhoB n a).re - μ a)) :=
    Finset.prod_nonneg fun a _ => (Real.rpow_pos_of_pos (LocalHarmonicAnalysis.Lr.F.iwasawaDiag_pos x a) _).le
  calc _ ≤ ENNReal.ofReal (wt N x.val) * (C * ENNReal.ofReal (∏ a, dI x a ^ ((dk 𝕜 : ℝ) * ((rhoB n a).re - μ a)))) *
        ENNReal.ofReal (‖dt x‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) + 1) / 2))) := by
        rw [e2, wt_tr, e3]
        exact mul_le_mul' (mul_le_mul' le_rfl (low_tr hL hK x)) le_rfl
    _ = _ := by
      rw [← hex, ENNReal.ofReal_mul pn0]; ring
theorem lintegral_matrixWeight_mul_sphericalSection_ne_top (hI : IwasawaMeasureFormula) {μ : Fin n → ℝ} {σ : ℝ} (hσ : ∀ a, 0 < μ a + σ) : ∃ N : ℕ, ∀ g : G 𝕜 n,
    ∫⁻ x : G 𝕜 n, ENNReal.ofReal (wt N x.val) * ENNReal.ofReal (ph μ (g * x)) *
      ENNReal.ofReal (‖dt x‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) - 1) / 2))) ∂μG 𝕜 n ≠ ⊤ := by
  obtain ⟨N, hN⟩ := lintegral_matrixWeight_mul_iwasawaDiagonal_ne_top (𝕜 := 𝕜) hI (e := fun a => μ a + σ) hσ
  refine ⟨N, fun g => ?_⟩
  rw [← lintegral_mul_left_eq_self _ g⁻¹]
  refine fin_of_le (C := ENNReal.ofReal ((1 + n * pn g.val) ^ N * ‖dt g⁻¹‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) - 1) / 2))))
    ENNReal.ofReal_ne_top (fun x => ?_) hN
  have c0 : (0 : ℝ) ≤ n * pn g.val := mul_nonneg (Nat.cast_nonneg n) (pn_nonneg₂ _)
  have hw : wt N (g⁻¹ * x).val ≤ (1 + n * pn g.val) ^ N * wt N x.val := by
    refine wt_of N c0 ?_
    have e : x.val = g.val * (g⁻¹ * x).val := by rw [← Units.val_mul]; simp
    conv_lhs => rw [e]
    exact pn_mul_le₂ _ _
  have hex : ph μ x * ‖dt x‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) - 1) / 2)) =
      ∏ a, dI x a ^ ((dk 𝕜 : ℝ) * ((μ a + σ) + ((n : ℝ) - 1 - a))) := by
    rw [ph, prod_dI_rpow_mul_norm_dt_rpow]
    exact Finset.prod_congr rfl fun a _ => by rw [rho_r]; congr 1; ring
  have hd : ‖dt (g⁻¹ * x)‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) - 1) / 2)) =
      ‖dt g⁻¹‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) - 1) / 2)) * ‖dt x‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) - 1) / 2)) := by
    rw [norm_det_mul₄, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have p0 := (LocalHarmonicAnalysis.Lr.F.zero_lt_sphericalFunction μ x).le
  simp only [mul_inv_cancel_left]
  rw [hd, ← hex, ← ENNReal.ofReal_mul (wt_nn _ _), ← ENNReal.ofReal_mul (by have := wt_nn N (g⁻¹ * x).val; positivity),
    ← ENNReal.ofReal_mul (wt_nn _ _), ← ENNReal.ofReal_mul (by have := wt_nn N x.val; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ((1 + n * pn g.val) ^ N * wt N x.val) * ph μ x * (‖dt g⁻¹‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) - 1) / 2)) * ‖dt x‖ ^ ((dk 𝕜 : ℝ) * (σ + ((n : ℝ) - 1) / 2))) := by
        gcongr
    _ = _ := by ring
theorem lintegral_matrixWeight_mul_transpose_ne_top (hI : IwasawaMeasureFormula) {μ : Fin n → ℝ} {σ : ℝ} (hσ : ∀ a, μ a + σ < 1) : ∃ N : ℕ, ∀ g : G 𝕜 n,
    ∫⁻ x : G 𝕜 n, ENNReal.ofReal (wt N x.val) * ENNReal.ofReal (ph μ (g * tr x)) *
      ENNReal.ofReal (‖dt x‖ ^ ((dk 𝕜 : ℝ) * (-σ + ((n : ℝ) + 1) / 2))) ∂μG 𝕜 n ≠ ⊤ := by
  obtain ⟨N, hN⟩ := lintegral_matrixWeight_mul_iwasawaDiagonal_ne_top (𝕜 := 𝕜) hI (e := fun a => 1 - μ a.rev - σ) fun a => by linarith [hσ a.rev]
  refine ⟨N, fun g => ?_⟩
  set q : G 𝕜 n := tr g⁻¹ * Jn n 𝕜 with hq
  rw [← lintegral_mul_left_eq_self _ q]
  refine fin_of_le (C := ENNReal.ofReal ((1 + n * pn (q⁻¹).val) ^ N * ‖dt q‖ ^ ((dk 𝕜 : ℝ) * (-σ + ((n : ℝ) + 1) / 2))))
    ENNReal.ofReal_ne_top (fun x => ?_) hN
  have c0 : (0 : ℝ) ≤ n * pn (q⁻¹).val := mul_nonneg (Nat.cast_nonneg n) (pn_nonneg₂ _)
  have hw : wt N (q * x).val ≤ (1 + n * pn (q⁻¹).val) ^ N * wt N x.val := by
    refine wt_of N c0 ?_
    have e : x.val = (q⁻¹).val * (q * x).val := by rw [← Units.val_mul]; simp
    conv_lhs => rw [e]
    exact pn_mul_le₂ _ _
  have hg : g * tr (q * x) = tr (Jn n 𝕜 * x) := by
    rw [hq, mul_assoc, tr_mul, tr_tr, ← mul_assoc, mul_inv_cancel, one_mul]
  have hex : ph μ (tr (Jn n 𝕜 * x)) * ‖dt x‖ ^ ((dk 𝕜 : ℝ) * (-σ + ((n : ℝ) + 1) / 2)) =
      ∏ a, dI x a ^ ((dk 𝕜 : ℝ) * ((1 - μ a.rev - σ) + ((n : ℝ) - 1 - a))) := by
    rw [ph_tr_Jn_mul_eq_prod, prod_dI_rpow_mul_norm_dt_rpow]
    exact Finset.prod_congr rfl fun a _ => by rw [rho_r]; congr 1; ring
  have hd : ‖dt (q * x)‖ ^ ((dk 𝕜 : ℝ) * (-σ + ((n : ℝ) + 1) / 2)) =
      ‖dt q‖ ^ ((dk 𝕜 : ℝ) * (-σ + ((n : ℝ) + 1) / 2)) * ‖dt x‖ ^ ((dk 𝕜 : ℝ) * (-σ + ((n : ℝ) + 1) / 2)) := by
    rw [norm_det_mul₄, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have p0 := (LocalHarmonicAnalysis.Lr.F.zero_lt_sphericalFunction μ (tr (Jn n 𝕜 * x))).le
  simp only [hg]
  rw [hd, ← hex, ← ENNReal.ofReal_mul (wt_nn _ _), ← ENNReal.ofReal_mul (by have := wt_nn N (q * x).val; positivity),
    ← ENNReal.ofReal_mul (wt_nn _ _), ← ENNReal.ofReal_mul (by have := wt_nn N x.val; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ((1 + n * pn (q⁻¹).val) ^ N * wt N x.val) * ph μ (tr (Jn n 𝕜 * x)) * (‖dt q‖ ^ ((dk 𝕜 : ℝ) * (-σ + ((n : ℝ) + 1) / 2)) * ‖dt x‖ ^ ((dk 𝕜 : ℝ) * (-σ + ((n : ℝ) + 1) / 2))) := by
        gcongr
    _ = _ := by ring
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem ab_norm {x : 𝕜} (hx : x ≠ 0) (s : ℂ) : ‖ab x s‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * s.re) := by
  rw [ab, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 hx)]; simp
theorem norm_characterFamily_eq_rpow (C : CF 𝕜) (i : C.I) (u : ℂ) {x : 𝕜} (hx : x ≠ 0) : ‖C.ch i u x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * u.re) := by
  rw [C.sh i u x hx, norm_mul, C.nm i x hx, one_mul, ab_norm hx]
theorem ab_meas (s : ℂ) : Measurable fun x : 𝕜 => ab x s :=
  (Complex.measurable_ofReal.comp measurable_norm).pow_const _
theorem continuous_det_val : Continuous (dt : G 𝕜 n → 𝕜) := Continuous.matrix_det Units.continuous_val
theorem determinant_ne_zero (x : G 𝕜 n) : dt x ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero
theorem low_diag {b : G 𝕜 n} (hb : b.valᵀ.BlockTriangular id) (a) : b.val a a ≠ 0 := by
  have h1 := tri_det' hb
  rw [det_transpose] at h1
  have h2 : ∏ a, b.valᵀ a a ≠ 0 := by rw [← h1]; exact determinant_ne_zero b
  simpa using Finset.prod_ne_zero_iff.1 h2 a (Finset.mem_univ a)
theorem low_norm_of_lsec {χ : Fin n → 𝕜 → ℂ} {f : G 𝕜 n → ℂ} {μ : Fin n → ℝ} (hf : IsLowerBorelSection χ f)
    (hχ : ∀ a x, x ≠ 0 → ‖χ a x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * μ a)) : Low μ (fun g => ENNReal.ofReal ‖f g‖) := fun b g hb => by
  have e : ∀ a, ‖χ a (b.val a a) * ab (b.val a a) (-rhoB n a)‖ = ‖b.val a a‖ ^ ((dk 𝕜 : ℝ) * (μ a - (rhoB n a).re)) := fun a => by
    have d := low_diag hb a
    rw [norm_mul, hχ a _ d, ab_norm d, ← Real.rpow_add (norm_pos_iff.2 d)]
    congr 1; simp; ring
  simp only
  rw [hf.2 b g hb, norm_mul, norm_prod, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
  simp only [e]
theorem K_bd {f : G 𝕜 n → ℂ} (hf : Continuous f) : ∃ C : ℝ, ∀ k ∈ MaximalCompactGL 𝕜 n, ENNReal.ofReal ‖f k‖ ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := (Loc.isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun k hk => ENNReal.ofReal_le_ofReal (hC k hk)⟩
theorem lintegral_unipotent_le_sphericalSection {μ : Fin n → ℝ} {F : G 𝕜 n → ℝ≥0∞} (hL : Low μ F) {C : ℝ≥0∞} (hK : ∀ k ∈ MaximalCompactGL 𝕜 n, F k ≤ C) (hC : C ≠ ⊤)
    (hi : Integrable fun Y : AboveDiagonalIndex₃ n → 𝕜 => ph (μ ∘ Fin.rev) (Jn n 𝕜 * uG Y)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g, ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, F (uG Y * g) ≤ B * ENNReal.ofReal (ph μ g) := by
  obtain ⟨E, hE, h⟩ := jacquet_lintegral_sphericalSection_longWeyl hi
  refine ⟨C * E, ENNReal.mul_ne_top hC hE, fun g => ?_⟩
  have e : (μ ∘ Fin.rev) ∘ Fin.rev = μ := funext fun a => by simp
  have := h g
  rw [e] at this
  rw [mul_assoc, ← this, ← lintegral_const_mul' _ _ hC]
  exact lintegral_mono fun Y => low_bd hL hK _
theorem schwartz_dec {n m : ℕ} (Φ : SchwartzMap (Fin n → Fin m → 𝕜) ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Matrix (Fin n) (Fin m) 𝕜, ‖Φ M‖ ≤ C * wt N M := by
  have key : ∀ x : Fin n → Fin m → 𝕜, (1 + ‖x‖) ^ N * ‖Φ x‖ ≤ 2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) Φ := fun x => by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl Φ x
    rwa [norm_iteratedFDeriv_zero] at h
  refine ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) Φ, by positivity, fun M => ?_⟩
  rw [wt, ← div_eq_mul_inv, le_div_iff₀ (by have := pn_nonneg₂ M; positivity), mul_comm]
  exact key M
theorem psi_cont (b : Bool) : Continuous fun Y : AboveDiagonalIndex₃ n → 𝕜 => ps b (supA (uG Y).val) :=
  (MatrixFourierIwasawa.ps_cont b).comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by
    split_ifs
    · exact (Units.continuous_val.comp continuous_unitriangularOf).matrix_elem i j
    · exact continuous_const)
theorem fubini_jacquet_integral {X : Type} [MeasurableSpace X] {m : Measure X} [SFinite m] {A : X → ℂ} {q : X → G 𝕜 n} {f : G 𝕜 n → ℂ} {μ : Fin n → ℝ}
    {B : ℝ≥0∞} {ψ : (AboveDiagonalIndex₃ n → 𝕜) → ℂ} (hA : Measurable A) (hq : Measurable q) (hf : Continuous f)
    (hB : ∀ g, ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, ENNReal.ofReal ‖f (uG Y * g)‖ ≤ B * ENNReal.ofReal (ph μ g)) (hBt : B ≠ ⊤)
    (hfin : ∫⁻ x, ENNReal.ofReal ‖A x‖ * ENNReal.ofReal (ph μ (q x)) ∂m ≠ ⊤) (hψ : Measurable ψ) (h1 : ∀ Y, ‖ψ Y‖ = 1) :
    ∫ x, A x * (∫ Y, f (uG Y * q x) * ψ Y) ∂m = ∫ Y, ψ Y * (∫ x, A x * f (uG Y * q x) ∂m) := by
  have hm : Measurable fun p : X × (AboveDiagonalIndex₃ n → 𝕜) => A p.1 * (f (uG p.2 * q p.1) * ψ p.2) :=
    (hA.comp measurable_fst).mul ((hf.measurable.comp ((continuous_unitriangularOf.measurable.comp measurable_snd).mul (hq.comp measurable_fst))).mul
      (hψ.comp measurable_snd))
  have hm' : Measurable (Function.uncurry fun (x : X) (Y : AboveDiagonalIndex₃ n → 𝕜) => A x * (f (uG Y * q x) * ψ Y)) := hm
  have hT : Integrable (Function.uncurry fun (x : X) (Y : AboveDiagonalIndex₃ n → 𝕜) => A x * (f (uG Y * q x) * ψ Y)) (m.prod volume) := by
    refine ⟨hm'.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lt_top_iff_ne_top, lintegral_prod _ (hm'.norm.ennreal_ofReal.aemeasurable)]
    refine fin_of_le hBt (fun x => ?_) hfin
    have e : ∀ Y, ENNReal.ofReal ‖Function.uncurry (fun (x : X) (Y : AboveDiagonalIndex₃ n → 𝕜) => A x * (f (uG Y * q x) * ψ Y)) (x, Y)‖ =
        ENNReal.ofReal ‖A x‖ * ENNReal.ofReal ‖f (uG Y * q x)‖ := fun Y => by
      rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      simp [Function.uncurry, h1]
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
    exact mul_le_mul' le_rfl (hB _)
  simp only [← integral_const_mul]
  rw [integral_integral_swap hT]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only; ring
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem jacquetIntegral_eq_integral (b : Bool) (f : G 𝕜 n → ℂ) (g : G 𝕜 n) :
    LowerBorelJacquetIntegral b f g = ∫ Y : AboveDiagonalIndex₃ n → 𝕜, f (uG Y * g) * ps (!b) (supA (uG Y).val) := by
  unfold LowerBorelJacquetIntegral; simp only [G1.unipotentChart_eq_unitriangular]
theorem en4 {a c w p d : ℝ} (ha : a ≤ c * w * d) (hc : 0 ≤ c) (hw : 0 ≤ w) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    ENNReal.ofReal a * ENNReal.ofReal p ≤ ENNReal.ofReal c * (ENNReal.ofReal w * ENNReal.ofReal p * ENNReal.ofReal d) := by
  calc _ ≤ ENNReal.ofReal (c * w * d) * ENNReal.ofReal p := mul_le_mul' (ENNReal.ofReal_le_ofReal ha) le_rfl
    _ = _ := by rw [ENNReal.ofReal_mul (mul_nonneg hc hw), ENNReal.ofReal_mul hc]; ring
theorem re_p (n : ℕ) : ((((n : ℂ) + 1) / 2 : ℂ)).re = ((n : ℝ) + 1) / 2 := by
  have : (((n : ℂ) + 1) / 2 : ℂ) = ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]
theorem re_m (n : ℕ) : ((((n : ℂ) - 1) / 2 : ℂ)).re = ((n : ℝ) - 1) / 2 := by
  have : (((n : ℂ) - 1) / 2 : ℂ) = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]
theorem X1_norm (C : CF 𝕜) (j : C.I) (s : ℂ) (x : G 𝕜 n) :
    ‖(C.ch j s (dt x))⁻¹ * ab (dt x) (((n : ℂ) + 1) / 2)‖ = ‖dt x‖ ^ ((dk 𝕜 : ℝ) * (-s.re + ((n : ℝ) + 1) / 2)) := by
  have d := norm_pos_iff.2 (determinant_ne_zero x)
  rw [norm_mul, norm_inv, norm_characterFamily_eq_rpow C j s (determinant_ne_zero x), ab_norm (determinant_ne_zero x), re_p, ← Real.rpow_neg d.le, ← Real.rpow_add d]
  congr 1; ring
theorem X2_norm (C : CF 𝕜) (j : C.I) (s : ℂ) (x : G 𝕜 n) :
    ‖C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)‖ = ‖dt x‖ ^ ((dk 𝕜 : ℝ) * (s.re + ((n : ℝ) - 1) / 2)) := by
  have d := norm_pos_iff.2 (determinant_ne_zero x)
  rw [norm_mul, norm_characterFamily_eq_rpow C j s (determinant_ne_zero x), ab_norm (determinant_ne_zero x), re_m, ← Real.rpow_add d]
  congr 1; ring
theorem continuous_schwartz_comp_val (Φ : SchwartzMap (Fin n → Fin n → 𝕜) ℂ) : Continuous fun x : G 𝕜 n => Φ x.val :=
  Φ.continuous.comp (f := fun x : G 𝕜 n => (fun a b => x.val a b : Fin n → Fin n → 𝕜))
    (continuous_pi fun a => continuous_pi fun b => (Units.continuous_val : Continuous fun x : G 𝕜 n => x.val).matrix_elem a b)
theorem asm_of (hI : IwasawaMeasureFormula) (hG : GindikinKarpelevichOpenCone₂) (hF : MatrixFourierIwasawa.MatrixFourierSchwartz₂) (hS : GodementJacquetStripSections) : GodementJacquetForJacquetIntegrals := by
  intro 𝕜 _ C n b i μ j s f hst hmono hsec g Θ
  have hχ : ∀ a x, x ≠ 0 → ‖C.ch (i a) (μ a) x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * (μ a).re) := fun a x hx => norm_characterFamily_eq_rpow C _ _ hx
  have hL := low_norm_of_lsec hsec hχ
  obtain ⟨Cf, hCf⟩ := K_bd hsec.1
  have hν : StrictAnti ((fun a => (μ a).re) ∘ Fin.rev) := fun a b hab => hmono (Fin.rev_lt_rev.2 hab)
  have hi : Integrable fun Y : AboveDiagonalIndex₃ n → 𝕜 => ph ((fun a => (μ a).re) ∘ Fin.rev) (Jn n 𝕜 * uG Y) := by
    have := hG 𝕜 n _ hν
    simpa only [G1.unipotentChart_eq_unitriangular] using this
  obtain ⟨B, hBt, hB⟩ := lintegral_unipotent_le_sphericalSection hL hCf ENNReal.ofReal_ne_top hi
  have fgs := hS 𝕜 C n i μ j s f hst hsec
  obtain ⟨Ft, hFt⟩ := hF 𝕜 n n true Θ
  obtain ⟨N1, hN1⟩ := lintegral_matrixWeight_mul_sphericalSection_ne_top (𝕜 := 𝕜) hI (μ := fun a => (μ a).re) (σ := s.re) fun a => by simpa using (hst a).1
  obtain ⟨N2, hN2⟩ := lintegral_matrixWeight_mul_transpose_ne_top (𝕜 := 𝕜) hI (μ := fun a => (μ a).re) (σ := s.re) fun a => by simpa using (hst a).2
  obtain ⟨c1, c10, hc1⟩ := schwartz_dec Θ N1
  obtain ⟨c2, c20, hc2⟩ := schwartz_dec Ft N2
  have dtm : Measurable (dt : G 𝕜 n → 𝕜) := continuous_det_val.measurable
  have hA1 : Measurable fun x : G 𝕜 n => Ft x.val * ((C.ch j s (dt x))⁻¹ * ab (dt x) (((n : ℂ) + 1) / 2)) :=
    (continuous_schwartz_comp_val Ft).measurable.mul (((C.ms j s).comp dtm).inv.mul ((ab_meas _).comp dtm))
  have hA2 : Measurable fun x : G 𝕜 n => Θ x.val * (C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) :=
    (continuous_schwartz_comp_val Θ).measurable.mul (((C.ms j s).comp dtm).mul ((ab_meas _).comp dtm))
  have f1 : ∫⁻ x : G 𝕜 n, ENNReal.ofReal ‖Ft x.val * ((C.ch j s (dt x))⁻¹ * ab (dt x) (((n : ℂ) + 1) / 2))‖ *
      ENNReal.ofReal (ph (fun a => (μ a).re) (g * tr x)) ∂μG 𝕜 n ≠ ⊤ := by
    refine fin_of_le (C := ENNReal.ofReal c2) ENNReal.ofReal_ne_top (fun x => ?_) (hN2 g)
    refine en4 ?_ c20 (wt_nn _ _) (LocalHarmonicAnalysis.Lr.F.zero_lt_sphericalFunction _ _).le (by positivity)
    rw [norm_mul, X1_norm]
    exact mul_le_mul_of_nonneg_right (hc2 _) (by positivity)
  have f2 : ∫⁻ x : G 𝕜 n, ENNReal.ofReal ‖Θ x.val * (C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2))‖ *
      ENNReal.ofReal (ph (fun a => (μ a).re) (g * x)) ∂μG 𝕜 n ≠ ⊤ := by
    refine fin_of_le (C := ENNReal.ofReal c1) ENNReal.ofReal_ne_top (fun x => ?_) (hN1 g)
    refine en4 ?_ c10 (wt_nn _ _) (LocalHarmonicAnalysis.Lr.F.zero_lt_sphericalFunction _ _).le (by positivity)
    rw [norm_mul, X2_norm]
    exact mul_le_mul_of_nonneg_right (hc1 _) (by positivity)
  have hψ : Measurable fun Y : AboveDiagonalIndex₃ n → 𝕜 => ps (!b) (supA (uG Y).val) := (psi_cont _).measurable
  have L := fubini_jacquet_integral (m := μG 𝕜 n) hA1 (q := fun x => g * tr x) (continuous_const.mul G1.tr_cont).measurable hsec.1 hB hBt f1 hψ
    fun Y => MatrixFourierIwasawa.norm_ps _ _
  have R := fubini_jacquet_integral (m := μG 𝕜 n) hA2 (q := fun x => g * x) (continuous_const.mul continuous_id).measurable hsec.1 hB hBt f2 hψ
    fun Y => MatrixFourierIwasawa.norm_ps _ _
  have e1 : ∫ x : G 𝕜 n, matrixFourierTransform true Θ x.val * LowerBorelJacquetIntegral b f (g * tr x) * ((C.ch j s (dt x))⁻¹ * ab (dt x) (((n : ℂ) + 1) / 2)) ∂μG 𝕜 n =
      ∫ x : G 𝕜 n, Ft x.val * ((C.ch j s (dt x))⁻¹ * ab (dt x) (((n : ℂ) + 1) / 2)) *
        (∫ Y : AboveDiagonalIndex₃ n → 𝕜, f (uG Y * (g * tr x)) * ps (!b) (supA (uG Y).val)) ∂μG 𝕜 n :=
    integral_congr_ae (ae_of_all _ fun x => by
      simp only [jacquetIntegral_eq_integral, hFt]; ring)
  have e2 : ∫ x : G 𝕜 n, Θ x.val * LowerBorelJacquetIntegral b f (g * x) * (C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) ∂μG 𝕜 n =
      ∫ x : G 𝕜 n, Θ x.val * (C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) *
        (∫ Y : AboveDiagonalIndex₃ n → 𝕜, f (uG Y * (g * x)) * ps (!b) (supA (uG Y).val)) ∂μG 𝕜 n :=
    integral_congr_ae (ae_of_all _ fun x => by
      simp only [jacquetIntegral_eq_integral]; ring)
  rw [e1, e2, L, R, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  have h := fgs (uG Y * g) Θ
  have h1 : ∫ x : G 𝕜 n, Ft x.val * ((C.ch j s (dt x))⁻¹ * ab (dt x) (((n : ℂ) + 1) / 2)) * f (uG Y * (g * tr x)) ∂μG 𝕜 n =
      ∫ x : G 𝕜 n, matrixFourierTransform true Θ x.val * f (uG Y * g * tr x) * ((C.ch j s (dt x))⁻¹ * ab (dt x) (((n : ℂ) + 1) / 2)) ∂μG 𝕜 n :=
    integral_congr_ae (ae_of_all _ fun x => by simp only [hFt, mul_assoc]; ring_nf)
  have h2 : ∫ x : G 𝕜 n, Θ x.val * (C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) * f (uG Y * (g * x)) ∂μG 𝕜 n =
      ∫ x : G 𝕜 n, Θ x.val * f (uG Y * g * x) * (C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) ∂μG 𝕜 n :=
    integral_congr_ae (ae_of_all _ fun x => by simp only [mul_assoc]; ring_nf)
  simp only
  rw [h1, h2, h]
  ring
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
def e1 : AboveDiagonalIndex₃ n ≃ {q : AboveDiagonalIndex₃ (n + 1) // q.1.2.val < n} where
  toFun p := ⟨⟨(p.1.1.castSucc, p.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.2 p.2⟩, by simp⟩
  invFun q := ⟨(⟨q.1.1.1.val, (Fin.lt_def.1 q.1.2).trans q.2⟩, ⟨q.1.1.2.val, q.2⟩), Fin.lt_def.2 (Fin.lt_def.1 q.1.2)⟩
  left_inv p := by simp
  right_inv q := by simp
def e2 : Fin n ≃ {q : AboveDiagonalIndex₃ (n + 1) // ¬ q.1.2.val < n} where
  toFun a := ⟨⟨(a.castSucc, Fin.last n), Fin.castSucc_lt_last a⟩, by simp⟩
  invFun q := ⟨q.1.1.1.val, by have := Fin.lt_def.1 q.1.2; have := q.1.1.2.2; have := q.2; omega⟩
  left_inv a := by simp
  right_inv q := by
    apply Subtype.ext; apply Subtype.ext
    have := q.1.1.2.2; have := q.2
    refine Prod.ext (by simp) (Fin.ext ?_)
    simp; omega
theorem cat_mp : MeasurePreserving (fun p : (AboveDiagonalIndex₃ n → 𝕜) × (Fin n → 𝕜) => cat p.1 p.2) (volume.prod volume) volume := by
  have h1 := (measurePreserving_piEquivPiSubtypeProd (fun _ : AboveDiagonalIndex₃ (n + 1) => (volume : Measure 𝕜)) (fun q => q.1.2.val < n)).symm
  have h2 := measurePreserving_piCongrLeft (fun _ : {q : AboveDiagonalIndex₃ (n + 1) // q.1.2.val < n} => (volume : Measure 𝕜)) e1
  have h3 := measurePreserving_piCongrLeft (fun _ : {q : AboveDiagonalIndex₃ (n + 1) // ¬ q.1.2.val < n} => (volume : Measure 𝕜)) e2
  have := h1.comp (h2.prod h3)
  have key : (fun p : (AboveDiagonalIndex₃ n → 𝕜) × (Fin n → 𝕜) => cat p.1 p.2) = ⇑(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : AboveDiagonalIndex₃ (n + 1) => 𝕜) fun q => q.1.2.val < n).symm ∘
      Prod.map ⇑(MeasurableEquiv.piCongrLeft (fun _ => 𝕜) e1) ⇑(MeasurableEquiv.piCongrLeft (fun _ => 𝕜) e2) := by
    funext ⟨y, z⟩ q
    by_cases h : q.1.2.val < n
    · simp [cat, h, Equiv.piCongrLeft_apply, e1, MeasurableEquiv.coe_piCongrLeft]
    · simp [cat, h, Equiv.piCongrLeft_apply, e2, MeasurableEquiv.coe_piCongrLeft]
  rw [key]
  exact this
def P0 (h : G 𝕜 n) (y : Fin n → 𝕜) : Matrix (Fin n) (Fin (n + 1)) 𝕜 := of fun r => (Fin.snoc (h.val r) (y r) : Fin (n + 1) → 𝕜)
theorem P0_c (h : G 𝕜 n) (y) (r c) : P0 h y r (Fin.castSucc c) = h.val r c := by simp [P0]
theorem P0_l (h : G 𝕜 n) (y) (r) : P0 h y r (Fin.last n) = y r := by simp [P0]
theorem hy_eq (h : G 𝕜 n) (y) (g) : (hy h y g : Matrix (Fin n) (Fin (n + 1)) 𝕜) = P0 h y * g.val := rfl
theorem P0_em (h x : G 𝕜 n) (y) : P0 h y * (em x).val = P0 (h * x) y := by
  ext r c
  refine Fin.lastCases ?_ (fun c => ?_) c
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, P0_c, P0_l, em, blockEmbedding_castSucc_last, blockEmbedding_last_last]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, P0_c, P0_l, em, blockEmbedding_castSucc_castSucc, blockEmbedding_last_castSucc, Units.val_mul]
theorem blockRow_mul_unitriangular (h : G 𝕜 n) (z : Fin n → 𝕜) : P0 h 0 * (uG (cat 0 z)).val = P0 h (h.val *ᵥ z) := by
  ext r c
  refine Fin.lastCases ?_ (fun c => ?_) c
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, P0_c, P0_l, e12, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, P0_c, P0_l, e11, uG0, Matrix.one_apply]
theorem hy_shear_eq (h : G 𝕜 n) (y : AboveDiagonalIndex₃ n → 𝕜) (z : Fin n → 𝕜) (g : G 𝕜 (n + 1)) :
    hy (h * (uG y)⁻¹) 0 (uG (cat y ((uG y).val *ᵥ z)) * g) = hy h (h.val *ᵥ z) g := by
  rw [← embed_unitriangularOf_mul_column n.le_succ]
  show P0 (h * (uG y)⁻¹) 0 * ((em (uG y) * uG (cat 0 z) * g).val) = P0 h (h.val *ᵥ z) * g.val
  rw [Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, P0_em, inv_mul_cancel_right, blockRow_mul_unitriangular]
theorem blk {b : G 𝕜 (n + 1)} (hb : b.valᵀ.BlockTriangular id) : ∃ b' : G 𝕜 n, b'.valᵀ.BlockTriangular id ∧
    (∀ a c, b'.val a c = b.val a.castSucc c.castSucc) ∧ (∀ h : G 𝕜 n, P0 h 0 * b.val = P0 (h * b') 0) ∧
    dt b = dt b' * b.val (Fin.last n) (Fin.last n) := by
  let M : Matrix (Fin n) (Fin n) 𝕜 := fun a c => b.val a.castSucc c.castSucc
  have hM : Mᵀ.BlockTriangular id := fun i j hij => hb (show j.castSucc < i.castSucc from Fin.castSucc_lt_castSucc_iff.2 hij)
  have d1 : M.det = ∏ a : Fin n, b.val a.castSucc a.castSucc := by
    rw [← det_transpose, tri_det' hM]; rfl
  have d2 : dt b = (∏ a : Fin n, b.val a.castSucc a.castSucc) * b.val (Fin.last n) (Fin.last n) := by
    rw [dt, ← det_transpose, tri_det' hb, Fin.prod_univ_castSucc]; rfl
  have d3 : M.det ≠ 0 := by
    rw [d1]; exact Finset.prod_ne_zero_iff.2 fun a _ => low_diag hb _
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M d3, hM, fun a c => rfl, fun h => ?_, ?_⟩
  · ext r c
    refine Fin.lastCases ?_ (fun c => ?_) c
    · have : ∀ l : Fin n, b.val l.castSucc (Fin.last n) = 0 := fun l => hb (show l.castSucc < Fin.last n from Fin.castSucc_lt_last l)
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc, P0_c, P0_l, this]
    · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, P0_c, P0_l, Units.val_mul, Pi.zero_apply, zero_mul, add_zero]
      rfl
  · rw [d2]; congr 1; exact d1.symm
theorem ab_mul (x y : 𝕜) (s : ℂ) : ab (x * y) s = ab x s * ab y s := by
  simp only [ab, norm_mul]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
theorem ab_one (s : ℂ) : ab (1 : 𝕜) s = 1 := by simp [ab]
theorem ab_add {x : 𝕜} (hx : x ≠ 0) (s t : ℂ) : ab x (s + t) = ab x s * ab x t := by
  rw [ab, ab, ab, mul_add, Complex.cpow_add _ _ (by simpa using hx)]
theorem ab_ne {x : 𝕜} (hx : x ≠ 0) (s : ℂ) : ab x s ≠ 0 := by
  rw [← norm_ne_zero_iff, ab_norm hx]; exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _).ne'
theorem ab_zero {x : 𝕜} (hx : x ≠ 0) : ab x 0 = 1 := by
  rw [ab, mul_zero, Complex.cpow_zero]
theorem ab_inv {x : 𝕜} (hx : x ≠ 0) (s : ℂ) : ab x⁻¹ s = ab x (-s) := by
  refine mul_left_cancel₀ (ab_ne hx s) ?_
  rw [← ab_mul, mul_inv_cancel₀ hx, ab_one, ← ab_add hx, add_neg_cancel, ab_zero hx]
theorem ab_prod {ι : Type} (s : Finset ι) (β : ι → 𝕜) (c : ℂ) : ab (∏ a ∈ s, β a) c = ∏ a ∈ s, ab (β a) c := by
  induction s using Finset.induction_on with
  | empty => simp [ab_one]
  | insert a s h ih => rw [Finset.prod_insert h, Finset.prod_insert h, ab_mul, ih]
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem dt_map_mul (x y : G 𝕜 n) : dt (x * y) = dt x * dt y := by simp [dt, Units.val_mul, Matrix.det_mul]
theorem det_val_inv (x : G 𝕜 n) : dt x⁻¹ = (dt x)⁻¹ := by
  have := dt_map_mul x x⁻¹
  rw [mul_inv_cancel] at this
  have h1 : dt (1 : G 𝕜 n) = 1 := by simp [dt]
  rw [h1] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem dt_uG_eq_one (y : AboveDiagonalIndex₃ n → 𝕜) : dt (uG y) = 1 := by rw [dt, unitriangularOf_val, det_one_add_strictUpper]
theorem qc_ne {χ : 𝕜 → ℂ} (q : IsQuasiCharacter₂ χ) {x : 𝕜} (hx : x ≠ 0) : χ x ≠ 0 := by
  intro h
  have := q.mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, q.one, h, zero_mul] at this
  exact one_ne_zero this
theorem qc_inv {χ : 𝕜 → ℂ} (q : IsQuasiCharacter₂ χ) {x : 𝕜} (hx : x ≠ 0) : χ x⁻¹ = (χ x)⁻¹ := by
  have := q.mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, q.one] at this
  exact eq_inv_of_mul_eq_one_right this.symm
def GodementSectionIntegrand (χ : 𝕜 → ℂ) (f : G 𝕜 n → ℂ) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (g : G 𝕜 (n + 1)) (h : G 𝕜 n) : ℂ :=
  Φ (hy h 0 g) * f h⁻¹ * (χ (dt h) * ab (dt h) (((n : ℂ) + 1) / 2))
def pf (n : ℕ) (χ : 𝕜 → ℂ) (g : G 𝕜 (n + 1)) : ℂ := χ (dt g) * ab (dt g) ((n : ℂ) / 2)
theorem godementSection_eq (χ : 𝕜 → ℂ) (f : G 𝕜 n → ℂ) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (g : G 𝕜 (n + 1)) :
    GodementSection χ f Φ g = pf n χ g * ∫ h, GodementSectionIntegrand χ f Φ g h ∂μG 𝕜 n := rfl
theorem pf_mul {χ : 𝕜 → ℂ} (q : IsQuasiCharacter₂ χ) (x y : G 𝕜 (n + 1)) : pf n χ (x * y) = pf n χ x * pf n χ y := by
  rw [pf, pf, pf, dt_map_mul, q.mul _ _ (determinant_ne_zero x) (determinant_ne_zero y), ab_mul]; ring
def ka (χv : Fin n → 𝕜 → ℂ) (χ : 𝕜 → ℂ) (b : G 𝕜 (n + 1)) (b' : G 𝕜 n) : ℂ :=
  (∏ a : Fin n, χv a (b.val a.castSucc a.castSucc) * ab (b.val a.castSucc a.castSucc) (-rhoB n a)) *
    ((χ (dt b'))⁻¹ * ab (dt b') (-(((n : ℂ) + 1) / 2)))
theorem godementSectionIntegrand_triangular_mul {χv : Fin n → 𝕜 → ℂ} {χ : 𝕜 → ℂ} {f : G 𝕜 n → ℂ} (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (q : IsQuasiCharacter₂ χ) (hf : IsLowerBorelSection χv f)
    {b : G 𝕜 (n + 1)} {b' : G 𝕜 n} (h1 : b'.valᵀ.BlockTriangular id) (h2 : ∀ a c, b'.val a c = b.val a.castSucc c.castSucc)
    (h3 : ∀ h : G 𝕜 n, P0 h 0 * b.val = P0 (h * b') 0) (g : G 𝕜 (n + 1)) (h : G 𝕜 n) :
    GodementSectionIntegrand χ f Φ (b * g) (h * b'⁻¹) = ka χv χ b b' * GodementSectionIntegrand χ f Φ g h := by
  have e1 : hy (h * b'⁻¹) 0 (b * g) = hy h 0 g := by
    show P0 (h * b'⁻¹) 0 * (b * g).val = P0 h 0 * g.val
    rw [Units.val_mul, ← Matrix.mul_assoc, h3, inv_mul_cancel_right]
  have e2 : f (h * b'⁻¹)⁻¹ = (∏ a : Fin n, χv a (b.val a.castSucc a.castSucc) * ab (b.val a.castSucc a.castSucc) (-rhoB n a)) * f h⁻¹ := by
    rw [_root_.mul_inv_rev, inv_inv, hf.2 b' h⁻¹ h1]
    simp only [h2]
  have e3 : χ (dt (h * b'⁻¹)) = χ (dt h) * (χ (dt b'))⁻¹ := by
    rw [dt_map_mul, det_val_inv, q.mul _ _ (determinant_ne_zero h) (inv_ne_zero (determinant_ne_zero b')), qc_inv q (determinant_ne_zero b')]
  have e4 : ab (dt (h * b'⁻¹)) (((n : ℂ) + 1) / 2) = ab (dt h) (((n : ℂ) + 1) / 2) * ab (dt b') (-(((n : ℂ) + 1) / 2)) := by
    rw [dt_map_mul, det_val_inv, ab_mul, ab_inv (determinant_ne_zero b')]
  rw [GodementSectionIntegrand, e1, e2, e3, e4, ka, GodementSectionIntegrand]; ring
theorem sc_id {χ : 𝕜 → ℂ} (q : IsQuasiCharacter₂ χ) (h00 : ∀ x : 𝕜, x ≠ 0 → χ x ≠ 0) {χv : Fin n → 𝕜 → ℂ} {χw : Fin (n + 1) → 𝕜 → ℂ} (hv : ∀ a : Fin n, χw a.castSucc = χv a)
    (hl : χw (Fin.last n) = χ) {β : Fin (n + 1) → 𝕜} (h0 : ∀ a, β a ≠ 0) {D : 𝕜} (hD : D = ∏ a : Fin n, β a.castSucc) :
    χ (D * β (Fin.last n)) * ab (D * β (Fin.last n)) ((n : ℂ) / 2) *
      ((∏ a : Fin n, χv a (β a.castSucc) * ab (β a.castSucc) (-rhoB n a)) * ((χ D)⁻¹ * ab D (-(((n : ℂ) + 1) / 2)))) =
    ∏ a, χw a (β a) * ab (β a) (-rhoB (n + 1) a) := by
  have D0 : D ≠ 0 := by rw [hD]; exact Finset.prod_ne_zero_iff.2 fun a _ => h0 _
  have r1 : ∀ a : Fin n, ab (β a.castSucc) (-rhoB (n + 1) a.castSucc) = ab (β a.castSucc) (-rhoB n a) * ab (β a.castSucc) (-(1 / 2)) := fun a => by
    rw [← ab_add (h0 _)]; congr 1
    simp only [rhoB, Fin.val_castSucc]; push_cast; ring
  have r2 : -rhoB (n + 1) (Fin.last n) = (n : ℂ) / 2 := by
    simp only [rhoB, Fin.val_last]; push_cast; ring
  have r3 : ab D ((n : ℂ) / 2) * ab D (-(((n : ℂ) + 1) / 2)) = ab D (-(1 / 2)) := by
    rw [← ab_add D0]; congr 1; ring
  have r4 : ab D (-(1 / 2)) = ∏ a : Fin n, ab (β a.castSucc) (-(1 / 2)) := by rw [hD, ab_prod]
  rw [Fin.prod_univ_castSucc, hl, r2]
  simp only [hv, r1]
  have r5 : ∏ a : Fin n, χv a (β a.castSucc) * (ab (β a.castSucc) (-rhoB n a) * ab (β a.castSucc) (-(1 / 2))) =
      (∏ a : Fin n, χv a (β a.castSucc) * ab (β a.castSucc) (-rhoB n a)) * ab D (-(1 / 2)) := by
    rw [r4, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by ring
  rw [r5, ← r3, q.mul _ _ D0 (h0 _), ab_mul]
  have := h00 D D0
  field_simp
theorem pk {χ : 𝕜 → ℂ} (q : IsQuasiCharacter₂ χ) (h00 : ∀ x : 𝕜, x ≠ 0 → χ x ≠ 0) {χv : Fin n → 𝕜 → ℂ} {χw : Fin (n + 1) → 𝕜 → ℂ} (hv : ∀ a : Fin n, χw a.castSucc = χv a)
    (hl : χw (Fin.last n) = χ) {b : G 𝕜 (n + 1)} (hb : b.valᵀ.BlockTriangular id) {b' : G 𝕜 n}
    (h2 : ∀ a c, b'.val a c = b.val a.castSucc c.castSucc) (h4 : dt b = dt b' * b.val (Fin.last n) (Fin.last n)) :
    pf n χ b * ka χv χ b b' = ∏ a, χw a (b.val a a) * ab (b.val a a) (-rhoB (n + 1) a) := by
  have hD : dt b' = ∏ a : Fin n, b.val a.castSucc a.castSucc := by
    have hl' : b'.valᵀ.BlockTriangular id := fun i j hij => by
      rw [transpose_apply, h2]; exact hb (show j.castSucc < i.castSucc from Fin.castSucc_lt_castSucc_iff.2 hij)
    rw [dt, ← det_transpose, tri_det' hl']
    exact Finset.prod_congr rfl fun a _ => h2 a a
  have := sc_id q h00 hv hl (β := fun a => b.val a a) (fun a => low_diag hb a) hD
  rw [← this, pf, ka, h4]
theorem godementSection_mul {χ : 𝕜 → ℂ} (q : IsQuasiCharacter₂ χ) (h00 : ∀ x : 𝕜, x ≠ 0 → χ x ≠ 0) {χv : Fin n → 𝕜 → ℂ} {χw : Fin (n + 1) → 𝕜 → ℂ} (hv : ∀ a : Fin n, χw a.castSucc = χv a)
    (hl : χw (Fin.last n) = χ) {f : G 𝕜 n → ℂ} (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (hf : IsLowerBorelSection χv f) {b : G 𝕜 (n + 1)}
    (hb : b.valᵀ.BlockTriangular id) (g : G 𝕜 (n + 1)) :
    GodementSection χ f Φ (b * g) = (∏ a, χw a (b.val a a) * ab (b.val a a) (-rhoB (n + 1) a)) * GodementSection χ f Φ g := by
  obtain ⟨b', h1, h2, h3, h4⟩ := blk hb
  rw [← pk q h00 hv hl hb h2 h4, godementSection_eq, godementSection_eq, pf_mul q,
    ← integral_mul_right_eq_self (GodementSectionIntegrand χ f Φ (b * g)) b'⁻¹]
  simp only [godementSectionIntegrand_triangular_mul Φ q hf h1 h2 h3]
  rw [integral_const_mul]; ring
def F1 (χ : 𝕜 → ℂ) (f : G 𝕜 n → ℂ) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (g : G 𝕜 (n + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal ‖pf n χ g‖ * ∫⁻ h, ENNReal.ofReal ‖GodementSectionIntegrand χ f Φ g h‖ ∂μG 𝕜 n
theorem norm_borelCharacter {χ : Fin n → 𝕜 → ℂ} {μ : Fin n → ℝ} (hχ : ∀ a x, x ≠ 0 → ‖χ a x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * μ a)) {b : G 𝕜 n}
    (hb : b.valᵀ.BlockTriangular id) :
    ‖∏ a, χ a (b.val a a) * ab (b.val a a) (-rhoB n a)‖ = ∏ a, ‖b.val a a‖ ^ ((dk 𝕜 : ℝ) * (μ a - (rhoB n a).re)) := by
  rw [norm_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  have d := low_diag hb a
  rw [norm_mul, hχ a _ d, ab_norm d, ← Real.rpow_add (norm_pos_iff.2 d)]
  congr 1; simp; ring
theorem F1_low {χ : 𝕜 → ℂ} (q : IsQuasiCharacter₂ χ) (h00 : ∀ x : 𝕜, x ≠ 0 → χ x ≠ 0) {χv : Fin n → 𝕜 → ℂ} {χw : Fin (n + 1) → 𝕜 → ℂ} (hv : ∀ a : Fin n, χw a.castSucc = χv a)
    (hl : χw (Fin.last n) = χ) {f : G 𝕜 n → ℂ} (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (hf : IsLowerBorelSection χv f) {μ : Fin (n + 1) → ℝ}
    (hχ : ∀ a x, x ≠ 0 → ‖χw a x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * μ a)) : Low μ (F1 χ f Φ) := fun b g hb => by
  obtain ⟨b', h1, h2, h3, h4⟩ := blk hb
  rw [← norm_borelCharacter hχ hb, ← pk q h00 hv hl hb h2 h4, F1, F1, pf_mul q,
    ← lintegral_mul_right_eq_self (fun h => ENNReal.ofReal ‖GodementSectionIntegrand χ f Φ (b * g) h‖) b'⁻¹]
  simp only [godementSectionIntegrand_triangular_mul Φ q hf h1 h2 h3, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem continuous_pn : Continuous (pn : Matrix (Fin n) (Fin m) 𝕜 → ℝ) := continuous_norm.comp continuous_id
theorem norm_comp_hy_le_wt_of_isCompact (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (N : ℕ) {S : Set (G 𝕜 (n + 1))} (hS : IsCompact S) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ g ∈ S, ∀ h : G 𝕜 n, ‖Φ (hy h 0 g)‖ ≤ c * wt N h.val := by
  obtain ⟨c0, c00, hc0⟩ := schwartz_dec Φ N
  have hcont : Continuous fun g : G 𝕜 (n + 1) => pn (g⁻¹).val := continuous_pn.comp (Units.continuous_val.comp continuous_inv)
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn hcont.continuousOn
  have R0 : 0 ≤ |R| := abs_nonneg _
  refine ⟨c0 * (1 + (n + 1 : ℕ) * |R|) ^ N, by positivity, fun g hg h => ?_⟩
  have h1 : pn h.val ≤ ((n + 1 : ℕ) * |R|) * pn (P0 h 0 * g.val) := by
    have e0 : pn h.val ≤ pn (P0 h 0) := pn_le_of_entry_le (pn_nonneg₂ _) fun a b => by
      rw [← P0_c h 0 a b]; exact norm_entry_le_supNorm _ _ _
    have e1 : P0 h 0 = (P0 h 0 * g.val) * (g⁻¹).val := by
      rw [Matrix.mul_assoc, ← Units.val_mul]; simp
    have e2 : pn (g⁻¹).val ≤ |R| := by
      have := hR g hg
      rw [Real.norm_of_nonneg (pn_nonneg₂ _)] at this
      exact this.trans (le_abs_self _)
    refine e0.trans ?_
    conv_lhs => rw [e1]
    refine (pn_mul_le₂ _ _).trans ?_
    have p0 := pn_nonneg₂ (P0 h 0 * g.val)
    calc _ ≤ ((n + 1 : ℕ) : ℝ) * pn (P0 h 0 * g.val) * |R| := by gcongr
      _ = _ := by ring
  have h2 := wt_of N (by positivity) h1
  calc ‖Φ (hy h 0 g)‖ ≤ c0 * wt N (P0 h 0 * g.val) := hc0 _
    _ ≤ c0 * ((1 + (n + 1 : ℕ) * |R|) ^ N * wt N h.val) := by gcongr
    _ = _ := by ring
theorem P0_cont : Continuous fun h : G 𝕜 n => P0 h 0 := by
  refine continuous_matrix fun a c => ?_
  refine Fin.lastCases ?_ (fun c => ?_) c
  · simp only [P0_l]; exact continuous_const
  · simp only [P0_c]; exact (Units.continuous_val : Continuous fun x : G 𝕜 n => x.val).matrix_elem a c
theorem continuous_blockRow_mul : Continuous fun p : G 𝕜 (n + 1) × G 𝕜 n => (hy p.2 0 p.1 : Fin n → Fin (n + 1) → 𝕜) :=
  Continuous.matrix_mul (P0_cont.comp continuous_snd) (Units.continuous_val.comp continuous_fst)
theorem continuous_absPow_det (s : ℂ) : Continuous fun x : G 𝕜 n => ab (dt x) s :=
  (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_det_val)).cpow continuous_const
    fun x => Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 (determinant_ne_zero x))
theorem continuous_character_comp_dt {χ : 𝕜 → ℂ} (q : IsQuasiCharacter₂ χ) : Continuous fun x : G 𝕜 n => χ (dt x) :=
  q.sm.continuousOn.comp_continuous continuous_det_val determinant_ne_zero
theorem continuous_godementSectionIntegrand {χ : 𝕜 → ℂ} (q : IsQuasiCharacter₂ χ) {f : G 𝕜 n → ℂ} (hf : Continuous f) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) :
    Continuous fun p : G 𝕜 (n + 1) × G 𝕜 n => GodementSectionIntegrand χ f Φ p.1 p.2 :=
  ((Φ.continuous.comp continuous_blockRow_mul).mul (hf.comp (continuous_inv.comp continuous_snd))).mul
    (((continuous_character_comp_dt q).comp continuous_snd).mul ((continuous_absPow_det _).comp continuous_snd))
theorem X_norm (C : CF 𝕜) (i : C.I) (u : ℂ) (h : G 𝕜 n) :
    ‖C.ch i u (dt h) * ab (dt h) (((n : ℂ) + 1) / 2)‖ = ‖dt h‖ ^ ((dk 𝕜 : ℝ) * (u.re + ((n : ℝ) + 1) / 2)) := by
  have d := norm_pos_iff.2 (determinant_ne_zero h)
  rw [norm_mul, norm_characterFamily_eq_rpow C i u (determinant_ne_zero h), ab_norm (determinant_ne_zero h), re_p, ← Real.rpow_add d]
  congr 1; ring
theorem godementSectionIntegrand_dominated_on_compact (hI : IwasawaMeasureFormula) (C : CF 𝕜) (i : C.I) (u : ℂ) {χv : Fin n → 𝕜 → ℂ} {f : G 𝕜 n → ℂ} {μ : Fin n → ℝ} (hf : IsLowerBorelSection χv f)
    (hχ : ∀ a x, x ≠ 0 → ‖χv a x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * μ a)) (hσ : ∀ a, μ a - 1 < u.re) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1))
    {S : Set (G 𝕜 (n + 1))} (hS : IsCompact S) :
    ∃ bd : G 𝕜 n → ℝ, Integrable bd (μG 𝕜 n) ∧ ∀ g ∈ S, ∀ h, ‖GodementSectionIntegrand (C.ch i u) f Φ g h‖ ≤ bd h := by
  obtain ⟨N, hN⟩ := lintegral_matrixWeight_mul_comp_inv_ne_top (𝕜 := 𝕜) hI hσ
  obtain ⟨Cf, hCf⟩ := K_bd hf.1
  have fin := hN _ (hf.1.norm.measurable.ennreal_ofReal) (low_norm_of_lsec hf hχ) _ ENNReal.ofReal_ne_top hCf
  obtain ⟨c, c0, hc⟩ := norm_comp_hy_le_wt_of_isCompact Φ N hS
  have cw : Continuous fun h : G 𝕜 n => wt N h.val := (wt_cont N).comp Units.continuous_val
  have cfi : Continuous fun h : G 𝕜 n => ‖f h⁻¹‖ := (hf.1.comp continuous_inv).norm
  have cd : Continuous fun h : G 𝕜 n => ‖dt h‖ ^ ((dk 𝕜 : ℝ) * (u.re + ((n : ℝ) + 1) / 2)) :=
    (continuous_norm.comp continuous_det_val).rpow_const fun x => .inl (norm_ne_zero_iff.2 (determinant_ne_zero x))
  refine ⟨fun h => c * (wt N h.val * ‖f h⁻¹‖ * ‖dt h‖ ^ ((dk 𝕜 : ℝ) * (u.re + ((n : ℝ) + 1) / 2))), ?_, fun g hg h => ?_⟩
  · refine ⟨(continuous_const.mul ((cw.mul cfi).mul cd)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun h => by have := wt_nn N h.val; positivity), lt_top_iff_ne_top]
    refine fin_of_le (C := ENNReal.ofReal c) ENNReal.ofReal_ne_top (fun h => ?_) fin
    rw [ENNReal.ofReal_mul c0, ENNReal.ofReal_mul (by have := wt_nn N h.val; positivity), ENNReal.ofReal_mul (wt_nn _ _)]
  · rw [GodementSectionIntegrand, norm_mul, norm_mul, X_norm]
    calc _ ≤ (c * wt N h.val) * ‖f h⁻¹‖ * ‖dt h‖ ^ ((dk 𝕜 : ℝ) * (u.re + ((n : ℝ) + 1) / 2)) := by
          gcongr; exact hc g hg h
      _ = _ := by ring
theorem godementSection_cont (hI : IwasawaMeasureFormula) (C : CF 𝕜) (i : C.I) (u : ℂ) {χv : Fin n → 𝕜 → ℂ} {f : G 𝕜 n → ℂ} {μ : Fin n → ℝ} (hf : IsLowerBorelSection χv f)
    (hχ : ∀ a x, x ≠ 0 → ‖χv a x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * μ a)) (hσ : ∀ a, μ a - 1 < u.re) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) :
    Continuous (GodementSection (C.ch i u) f Φ) := by
  have hc := continuous_godementSectionIntegrand (C.qc i u) hf.1 Φ
  have e : GodementSection (C.ch i u) f Φ = fun g => pf n (C.ch i u) g * ∫ h, GodementSectionIntegrand (C.ch i u) f Φ g h ∂μG 𝕜 n := funext fun g => godementSection_eq _ _ _ g
  rw [e]
  refine Continuous.mul ((continuous_character_comp_dt (C.qc i u)).mul (continuous_absPow_det _)) (continuous_iff_continuousAt.2 fun g0 => ?_)
  obtain ⟨S, hS, hg0⟩ := exists_compact_mem_nhds g0
  obtain ⟨bd, ib, hb⟩ := godementSectionIntegrand_dominated_on_compact hI C i u hf hχ hσ Φ hS
  refine continuousAt_of_dominated (bound := bd) (Eventually.of_forall fun g => ?_)
    (Filter.mem_of_superset hg0 fun g hg => ae_of_all _ (hb g hg)) ib (ae_of_all _ fun h => ?_)
  · exact (hc.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  · exact (hc.comp (Continuous.prodMk continuous_id continuous_const)).continuousAt
theorem norm_charFactor_compact (C : CF 𝕜) (i : C.I) (u : ℂ) {k : G 𝕜 (n + 1)} (hk : k ∈ MaximalCompactGL 𝕜 (n + 1)) : ‖pf n (C.ch i u) k‖ = 1 := by
  have d : ‖dt k‖ = 1 := K_det hk
  rw [pf, norm_mul, norm_characterFamily_eq_rpow C i u (determinant_ne_zero k), ab_norm (determinant_ne_zero k), d]; simp
theorem F1_K (hI : IwasawaMeasureFormula) (C : CF 𝕜) (i : C.I) (u : ℂ) {χv : Fin n → 𝕜 → ℂ} {f : G 𝕜 n → ℂ} {μ : Fin n → ℝ} (hf : IsLowerBorelSection χv f)
    (hχ : ∀ a x, x ≠ 0 → ‖χv a x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * μ a)) (hσ : ∀ a, μ a - 1 < u.re) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ k ∈ MaximalCompactGL 𝕜 (n + 1), F1 (C.ch i u) f Φ k ≤ D := by
  obtain ⟨bd, ib, hb⟩ := godementSectionIntegrand_dominated_on_compact hI C i u hf hχ hσ Φ (Loc.isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin (n + 1)))
  refine ⟨∫⁻ h, ENNReal.ofReal (bd h) ∂μG 𝕜 n, ib.lintegral_lt_top.ne, fun k hk => ?_⟩
  rw [F1, norm_charFactor_compact C i u hk, ENNReal.ofReal_one, one_mul]
  exact lintegral_mono fun h => ENNReal.ofReal_le_ofReal (hb k hk h)
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem sup_cat (y : AboveDiagonalIndex₃ n → 𝕜) (z : Fin n → 𝕜) : supA (uG (cat y z)).val = supA (uG y).val + eA n 𝕜 ⬝ᵥ z := by
  rw [superdiagonalSum_fin, superdiagonalSum_fin, Fin.sum_univ_castSucc]
  have hl : ∑ j : Fin (n + 1), (if (j : ℕ) = (Fin.last n : ℕ) + 1 then (uG (cat y z)).val (Fin.last n) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; simp; omega)
  have hc : ∀ a : Fin n, ∑ j : Fin (n + 1), (if (j : ℕ) = ((a.castSucc : Fin (n + 1)) : ℕ) + 1 then (uG (cat y z)).val a.castSucc j else 0) =
      (∑ j : Fin n, if (j : ℕ) = a + 1 then (uG y).val a j else 0) + if n = a + 1 then z a else 0 := fun a => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, e11, e12]
  rw [hl, add_zero]
  simp only [hc]
  rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : n = a + 1
  · simp [eA, h]
  · have : ¬ (a : ℕ) + 1 = n := fun e => h e.symm
    simp [eA, h, this]
theorem dotProduct_unitriangular_mulVec {u : G 𝕜 n} (h : UniT u) (z : Fin n → 𝕜) : eA n 𝕜 ⬝ᵥ (u.val *ᵥ z) = eA n 𝕜 ⬝ᵥ z := by
  have e : eA n 𝕜 ᵥ* u.val = eA n 𝕜 := by
    conv_rhs => rw [← Matrix.vecMul_one (eA n 𝕜)]
    ext i
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (a : ℕ) + 1 = n
    · rw [h a i (Fin.le_def.2 (by have := i.2; omega))]
    · simp [eA, ha]
  rw [dotProduct_mulVec, e]
theorem lr_dot (h : G 𝕜 n) (z : Fin n → 𝕜) : lr h⁻¹ ⬝ᵥ (h.val *ᵥ z) = eA n 𝕜 ⬝ᵥ z := by
  rw [lr, ← dotProduct_mulVec, mulVec_mulVec, ← Units.val_mul]; simp
theorem ab_one' {x : 𝕜} : ab x 1 = ((‖x‖ ^ dk 𝕜 : ℝ) : ℂ) := by
  rw [ab, mul_one, Complex.cpow_natCast]; push_cast; rfl
theorem X_X' (h : G 𝕜 n) : ab (dt h) (((n : ℂ) + 1) / 2) * (((‖h.val.det‖ ^ dk 𝕜)⁻¹ : ℝ) : ℂ) = ab (dt h) (((n : ℂ) - 1) / 2) := by
  have e : ((n : ℂ) + 1) / 2 = ((n : ℂ) - 1) / 2 + 1 := by ring
  have d : ‖h.val.det‖ ≠ 0 := norm_ne_zero_iff.2 (determinant_ne_zero h)
  rw [e, ab_add (determinant_ne_zero h), ab_one', mul_assoc, ← Complex.ofReal_mul]
  have : ‖dt h‖ ^ dk 𝕜 * (‖h.val.det‖ ^ dk 𝕜)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ d)
  rw [this]; simp
def ShearChangeOfVariables (p : ((AboveDiagonalIndex₃ n → 𝕜) × (Fin n → 𝕜)) × G 𝕜 n) : (AboveDiagonalIndex₃ (n + 1) → 𝕜) × G 𝕜 n :=
  (cat p.1.1 ((uG p.1.1).val *ᵥ p.1.2), p.2 * (uG p.1.1)⁻¹)
theorem Xi_mp : MeasurePreserving (ShearChangeOfVariables (𝕜 := 𝕜) (n := n)) (((volume : Measure (AboveDiagonalIndex₃ n → 𝕜)).prod (volume : Measure (Fin n → 𝕜))).prod (μG 𝕜 n))
    ((volume : Measure (AboveDiagonalIndex₃ (n + 1) → 𝕜)).prod (μG 𝕜 n)) := by
  have c1 : Continuous fun q : (AboveDiagonalIndex₃ n → 𝕜) × (Fin n → 𝕜) => (uG q.1).val *ᵥ q.2 :=
    Continuous.matrix_mulVec (Units.continuous_val.comp (continuous_unitriangularOf.comp continuous_fst)) continuous_snd
  have sk : MeasurePreserving (fun q : (AboveDiagonalIndex₃ n → 𝕜) × (Fin n → 𝕜) => (q.1, (uG q.1).val *ᵥ q.2)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun y z => (uG y).val *ᵥ z) c1.measurable
      (ae_of_all _ fun y => (mv_mp _ (unitriangularOf_unipotent y)).map_eq)
  have cs := cat_mp.comp sk
  have c2 : Continuous fun q : ((AboveDiagonalIndex₃ n → 𝕜) × (Fin n → 𝕜)) × G 𝕜 n => q.2 * (uG q.1.1)⁻¹ :=
    continuous_snd.mul (continuous_inv.comp (continuous_unitriangularOf.comp (continuous_fst.comp continuous_fst)))
  exact cs.skew_product (g := fun q h => h * (uG q.1)⁻¹) c2.measurable
    (ae_of_all _ fun q => map_mul_right_eq_self _ _)
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G4
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem invariant_uG_mul_left {χ : 𝕜 → ℂ} (y : AboveDiagonalIndex₃ (n + 1) → 𝕜) (g : G 𝕜 (n + 1)) : pf n χ (uG y * g) = pf n χ g := by
  rw [pf, pf, dt_map_mul, dt_uG_eq_one, one_mul]
def Tq (b : Bool) (χ : 𝕜 → ℂ) (f : G 𝕜 n → ℂ) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (g : G 𝕜 (n + 1)) (p : (AboveDiagonalIndex₃ (n + 1) → 𝕜) × G 𝕜 n) : ℂ :=
  GodementSectionIntegrand χ f Φ (uG p.1 * g) p.2 * ps (!b) (supA (uG p.1).val)
theorem continuous_Tq {χ : 𝕜 → ℂ} (q : IsQuasiCharacter₂ χ) {f : G 𝕜 n → ℂ} (hf : Continuous f) (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (g : G 𝕜 (n + 1)) :
    Continuous (Tq b χ f Φ g) :=
  ((continuous_godementSectionIntegrand q hf Φ).comp (Continuous.prodMk ((continuous_unitriangularOf.comp continuous_fst).mul continuous_const) continuous_snd)).mul
    ((psi_cont _).comp continuous_fst)
theorem integrable_Tq (C : CF 𝕜) (i : C.I) (u : ℂ) {f : G 𝕜 n → ℂ} (hf : Continuous f) {μ : Fin (n + 1) → ℝ} (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1))
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hb : ∀ g, ∫⁻ Y : AboveDiagonalIndex₃ (n + 1) → 𝕜, F1 (C.ch i u) f Φ (uG Y * g) ≤ B * ENNReal.ofReal (ph μ g)) (g : G 𝕜 (n + 1)) :
    Integrable (Tq b (C.ch i u) f Φ g) ((volume : Measure (AboveDiagonalIndex₃ (n + 1) → 𝕜)).prod (μG 𝕜 n)) := by
  have hc := continuous_Tq (C.qc i u) hf b Φ g
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lt_top_iff_ne_top, lintegral_prod _ (hc.norm.measurable.ennreal_ofReal.aemeasurable)]
  have p0 : ENNReal.ofReal ‖pf n (C.ch i u) g‖ ≠ 0 := by
    have : ‖pf n (C.ch i u) g‖ ≠ 0 := by
      rw [norm_ne_zero_iff, pf]
      exact mul_ne_zero (qc_ne (C.qc i u) (determinant_ne_zero g)) (ab_ne (determinant_ne_zero g) _)
    simpa using lt_of_le_of_ne (norm_nonneg _) this.symm
  have e : ∀ Y : AboveDiagonalIndex₃ (n + 1) → 𝕜, F1 (C.ch i u) f Φ (uG Y * g) = ENNReal.ofReal ‖pf n (C.ch i u) g‖ *
      ∫⁻ h, ENNReal.ofReal ‖Tq b (C.ch i u) f Φ g (Y, h)‖ ∂μG 𝕜 n := fun Y => by
    rw [F1, invariant_uG_mul_left]; congr 2; funext h
    rw [Tq, norm_mul, MatrixFourierIwasawa.norm_ps, mul_one]
  have h1 := hb g
  simp only [e] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  intro h2
  rw [h2, ENNReal.mul_top p0] at h1
  exact (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top) (top_le_iff.1 h1)
theorem Tq_shear_eq (b : Bool) (χ : 𝕜 → ℂ) (f : G 𝕜 n → ℂ) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (g : G 𝕜 (n + 1)) (y : AboveDiagonalIndex₃ n → 𝕜) (z : Fin n → 𝕜) (h : G 𝕜 n) :
    Tq b χ f Φ g (ShearChangeOfVariables ((y, z), h)) = f (uG y * h⁻¹) * ps (!b) (supA (uG y).val) *
      ((χ (dt h) * ab (dt h) (((n : ℂ) + 1) / 2)) * (Φ (hy h (h.val *ᵥ z) g) * ps (!b) (eA n 𝕜 ⬝ᵥ z))) := by
  have e1 : dt (h * (uG y)⁻¹) = dt h := by rw [dt_map_mul, det_val_inv, dt_uG_eq_one]; simp
  simp only [Tq, ShearChangeOfVariables, GodementSectionIntegrand, hy_shear_eq, e1, _root_.mul_inv_rev, inv_inv, sup_cat, dotProduct_unitriangular_mulVec (unitriangularOf_unipotent y), MatrixFourierIwasawa.ps_add]
  ring
theorem godement_jacquetIntegral_eq_jacquetIntegral_section (hI : IwasawaMeasureFormula) (C : CF 𝕜) (i : C.I) (u : ℂ) {χv : Fin n → 𝕜 → ℂ} {χw : Fin (n + 1) → 𝕜 → ℂ} (hv : ∀ a : Fin n, χw a.castSucc = χv a)
    (hl : χw (Fin.last n) = C.ch i u) {f : G 𝕜 n → ℂ} {μ : Fin n → ℝ} {μw : Fin (n + 1) → ℝ} (hf : IsLowerBorelSection χv f)
    (hχ : ∀ a x, x ≠ 0 → ‖χv a x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * μ a)) (hχw : ∀ a x, x ≠ 0 → ‖χw a x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * μw a))
    (hσ : ∀ a, μ a - 1 < u.re) (hi : Integrable fun Y : AboveDiagonalIndex₃ (n + 1) → 𝕜 => ph (μw ∘ Fin.rev) (Jn (n + 1) 𝕜 * uG Y))
    (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (g : G 𝕜 (n + 1)) :
    God b (C.ch i u) (LowerBorelJacquetIntegral b f) Φ g = LowerBorelJacquetIntegral b (GodementSection (C.ch i u) f Φ) g := by
  have q := C.qc i u
  have hL := F1_low q (fun x hx => qc_ne q hx) hv hl Φ hf hχw
  obtain ⟨D, hD, hK⟩ := F1_K hI C i u hf hχ hσ Φ
  obtain ⟨B, hB, hb⟩ := lintegral_unipotent_le_sphericalSection hL hK hD hi
  have hT := integrable_Tq C i u hf.1 b Φ hB hb g
  have hc := continuous_Tq q hf.1 b Φ g
  have hR : Integrable (Tq b (C.ch i u) f Φ g ∘ ShearChangeOfVariables) (((volume : Measure (AboveDiagonalIndex₃ n → 𝕜)).prod (volume : Measure (Fin n → 𝕜))).prod (μG 𝕜 n)) :=
    (Xi_mp.integrable_comp hc.aestronglyMeasurable).2 hT
  have s1 : LowerBorelJacquetIntegral b (GodementSection (C.ch i u) f Φ) g = pf n (C.ch i u) g * ∫ p, Tq b (C.ch i u) f Φ g p ∂((volume : Measure (AboveDiagonalIndex₃ (n + 1) → 𝕜)).prod (μG 𝕜 n)) := by
    rw [jacquetIntegral_eq_integral, integral_prod _ hT, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun Y => ?_)
    simp only [godementSection_eq, invariant_uG_mul_left, Tq]
    rw [integral_mul_const]; ring
  have s2 : ∫ p, Tq b (C.ch i u) f Φ g p ∂((volume : Measure (AboveDiagonalIndex₃ (n + 1) → 𝕜)).prod (μG 𝕜 n)) =
      ∫ p, (Tq b (C.ch i u) f Φ g ∘ ShearChangeOfVariables) p ∂(((volume : Measure (AboveDiagonalIndex₃ n → 𝕜)).prod (volume : Measure (Fin n → 𝕜))).prod (μG 𝕜 n)) := by
    conv_lhs => rw [← Xi_mp.map_eq]
    exact integral_map Xi_mp.aemeasurable (by rw [Xi_mp.map_eq]; exact hc.aestronglyMeasurable)
  rw [s1, s2, integral_prod_symm _ hR]
  show C.ch i u (dt g) * ab (dt g) ((n : ℂ) / 2) * _ = _
  rw [pf]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hR.prod_left_ae] with h hh
  rw [integral_prod _ hh]
  have hz : ∀ y : AboveDiagonalIndex₃ n → 𝕜, ∫ z, (Tq b (C.ch i u) f Φ g ∘ ShearChangeOfVariables) ((y, z), h) =
      f (uG y * h⁻¹) * ps (!b) (supA (uG y).val) * ((C.ch i u (dt h) * ab (dt h) (((n : ℂ) - 1) / 2)) *
        ∫ w, Φ (hy h w g) * ps (!b) (lr h⁻¹ ⬝ᵥ w)) := fun y => by
    simp only [Function.comp, Tq_shear_eq]
    rw [integral_const_mul, integral_const_mul]
    have := int_mv (determinant_ne_zero h : h.val.det ≠ 0) fun w => Φ (hy h w g) * ps (!b) (lr h⁻¹ ⬝ᵥ w)
    simp only [lr_dot] at this
    rw [this, ← X_X' h]
    ring
  simp only [hz]
  rw [integral_mul_const, ← jacquetIntegral_eq_integral]
  ring
end ArchimedeanWhittakerTheory.GodementSections.G4
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac G1 G4
theorem godementEqJacquetIntegral_of_iw_of_gk0 : IwasawaMeasureFormula → GindikinKarpelevichOpenCone₂ → GodementEqJacquetIntegral := by
  intro hI hG 𝕜 _ C b Φ i μ n hS
  induction n with
  | zero =>
    have hE : IsEmpty (NP 0) := ⟨fun p => p.1.1.elim0⟩
    refine ⟨⟨continuous_const, fun b g hb => by simp [IteratedGodementSection]⟩, ?_⟩
    funext g
    have hv : (volume : Measure (NP 0 → 𝕜)).real univ = 1 := by
      show (Measure.pi fun _ : NP 0 => (volume : Measure 𝕜)).real univ = 1
      rw [measureReal_def, Measure.pi_empty_univ]; simp
    simp [GodementTower, IteratedGodementSection, LowerBorelJacquetIntegral, SymplecticTransfer.supA, ps, hv]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun a c hac hc => hS a c hac (by omega)
    have hχ : ∀ (a : Fin n) x, x ≠ 0 → ‖C.ch (i a) (μ a) x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * (μ a).re) := fun a x hx => norm_characterFamily_eq_rpow C _ _ hx
    have hχw : ∀ (a : Fin (n + 1)) x, x ≠ 0 → ‖C.ch (i a) (μ a) x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * (μ a).re) := fun a x hx => norm_characterFamily_eq_rpow C _ _ hx
    have hσ : ∀ a : Fin n, (μ a).re - 1 < (μ n).re := fun a => by
      have := (hS a n a.2 (by omega)).1
      linarith
    have hν : StrictAnti ((fun a : Fin (n + 1) => (μ a).re) ∘ Fin.rev) := fun a c hac =>
      (hS _ _ (Fin.lt_def.1 (Fin.rev_lt_rev.2 hac)) (Fin.is_lt _)).1
    have hi : Integrable fun Y : AboveDiagonalIndex₃ (n + 1) → 𝕜 => ph ((fun a : Fin (n + 1) => (μ a).re) ∘ Fin.rev) (Jn (n + 1) 𝕜 * uG Y) := by
      have := hG 𝕜 (n + 1) _ hν
      simpa only [G1.unipotentChart_eq_unitriangular] using this
    refine ⟨⟨godementSection_cont hI C _ _ h1 hχ hσ (Φ n), fun b g hb => ?_⟩, ?_⟩
    · exact godementSection_mul (χw := fun a : Fin (n + 1) => C.ch (i a) (μ a)) (C.qc _ _) (fun x hx => qc_ne (C.qc _ _) hx) (fun a => rfl) rfl (Φ n) h1 hb g
    · funext g
      show God b (C.ch (i n) (μ n)) (GodementTower C b Φ i μ n) (Φ n) g = LowerBorelJacquetIntegral b (GodementSection (C.ch (i n) (μ n)) (IteratedGodementSection C Φ i μ n) (Φ n)) g
      rw [h2]
      exact godement_jacquetIntegral_eq_jacquetIntegral_section hI C _ _ (χw := fun a : Fin (n + 1) => C.ch (i a) (μ a)) (fun a => rfl) rfl h1 hχ hχw hσ hi b (Φ n) g
theorem asmJ : JacquetIntegralImplication := fun hI hG hS => G4.asm_of hI hG MatrixFourierIwasawa.fs hS
end ArchimedeanWhittakerTheory.GodementSections
end
end
