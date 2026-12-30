import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.OppositeUnipotent
section
open Matrix MeasureTheory
open scoped ComplexConjugate ContDiff ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.B
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
open scoped MatrixOrder ENNReal
variable {q j : ℕ}
def cT {κ : Type} (i : ℕ) (Z : Matrix κ (Fin j) 𝕜) : Matrix κ (Fin j) 𝕜 := fun r c => if c.val < i then Z r c else 0
def rT (s : ℕ) (Z : Matrix (Fin q) (Fin j) 𝕜) : Matrix (Fin q) (Fin j) 𝕜 := fun r c => if s ≤ r.val then Z r c else 0
def cs (x : Fin j → 𝕜) (Z : Matrix (Fin q) (Fin j) 𝕜) : Matrix (Fin (q + 1)) (Fin j) 𝕜 :=
  fun r => Fin.cons (α := fun _ => Fin j → 𝕜) x (fun r => Z r) r
theorem cs_zero (x) (Z : Matrix (Fin q) (Fin j) 𝕜) (c) : cs x Z 0 c = x c := rfl
theorem cs_succ (x) (Z : Matrix (Fin q) (Fin j) 𝕜) (r c) : cs x Z r.succ c = Z r c := rfl
theorem det_one_add_conjTranspose_mul_eq_DD {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (Y : Matrix ι κ 𝕜) :
    (1 + Yᴴ * Y).det = (DD Y : 𝕜) := by rw [det_one_add_mul_comm, det_one_add_mul_conjTranspose_eq]
theorem zero_lt_DD {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (Y : Matrix ι κ 𝕜) : 0 < DD Y :=
  one_pos.trans_le (one_le_DD Y)
theorem DD_cT_eq_det_pad {κ : Type} [Fintype κ] [DecidableEq κ] (i) (Z : Matrix κ (Fin j) 𝕜) :
    (DD (cT i Z) : 𝕜) = (pad (fun c => c.val < i) (1 + Zᴴ * Z)).det := by
  rw [← det_one_add_conjTranspose_mul_eq_DD]; congr 1; ext a b
  simp only [pad, Matrix.add_apply, mul_apply, conjTranspose_apply, cT]
  by_cases ha : a.val < i <;> by_cases hb : b.val < i <;> simp [ha, hb]
theorem cT_eq_self {κ : Type} (Z : Matrix κ (Fin j) 𝕜) : cT j Z = Z := by ext a b; simp [cT]
theorem gram_cs (x : Fin j → 𝕜) (Z : Matrix (Fin q) (Fin j) 𝕜) :
    (cs x Z)ᴴ * cs x Z = Zᴴ * Z + (replicateRow Unit x)ᴴ * replicateRow Unit x := by
  ext a b
  simp [cs_zero, cs_succ, mul_apply, Fin.sum_univ_succ, add_comm]
theorem DD_rT_succ_cs (s x) (Z : Matrix (Fin q) (Fin j) 𝕜) : DD (rT (s + 1) (cs x Z)) = DD (rT s Z) := by
  have : rT (s + 1) (cs x Z) = cs 0 (rT s Z) := by
    ext a b; refine Fin.cases ?_ (fun a => ?_) a <;> simp [rT, cs_zero, cs_succ]
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [this, ← det_one_add_conjTranspose_mul_eq_DD, ← det_one_add_conjTranspose_mul_eq_DD, gram_cs]
  congr 2; ext a b; simp [mul_apply]
theorem rT_zero_eq_self (Z : Matrix (Fin q) (Fin j) 𝕜) : rT 0 Z = Z := by ext a b; simp [rT]
theorem exists_cholesky_one_add_conjTranspose_mul (Z : Matrix (Fin q) (Fin j) 𝕜) : ∃ b : Matrix (Fin j) (Fin j) 𝕜, b.BlockTriangular id ∧ 1 + Zᴴ * Z = bᴴ * b := by
  obtain ⟨g, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
    (PosSemidef.one.add (posSemidef_conjTranspose_mul_self Z)).nonneg
  obtain ⟨U, T, h1, h2, rfl⟩ := qr g
  refine ⟨T, h2, ?_⟩
  rw [e, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h1, Matrix.one_mul]
theorem DD_cT_cs_vecMul {Z : Matrix (Fin q) (Fin j) 𝕜} {b : Matrix (Fin j) (Fin j) 𝕜} (hb : b.BlockTriangular id)
    (e : 1 + Zᴴ * Z = bᴴ * b) (i y) :
    DD (cT i (cs (y ᵥ* b) Z)) = DD (cT i Z) * DD (cT i (replicateRow Unit y)) := by
  have h (a c : Fin j) (h1 : a.val < i) (h2 : ¬ c.val < i) : bᴴ a c = 0 := by
    rw [conjTranspose_apply, hb (show a < c from by rw [Fin.lt_def]; omega), star_zero]
  have e1 : 1 + (cs (y ᵥ* b) Z)ᴴ * cs (y ᵥ* b) Z =
      bᴴ * (1 + (replicateRow Unit y)ᴴ * replicateRow Unit y) * bᴴᴴ := by
    rw [gram_cs, ← add_assoc, e, replicateRow_vecMul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have e2 : 1 + Zᴴ * Z = bᴴ * 1 * bᴴᴴ := by simp [e]
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [RCLike.ofReal_mul, DD_cT_eq_det_pad, DD_cT_eq_det_pad, DD_cT_eq_det_pad, e1, e2, det_pad_conj h, det_pad_conj h, pad_one, det_one, mul_one]
theorem norm_abs (z : 𝕜) : |Algebra.norm ℝ z| = ‖z‖ ^ dk 𝕜 := by
  rw [Algebra.norm_apply, ← LinearMap.normDet_eq_abs_det]
  by_cases h : z = 0
  · subst h; simp [LinearMap.normDet_zero]
  have n0 : ‖z‖ ≠ 0 := by simpa using h
  let f : 𝕜 →ₗᵢ[ℝ] 𝕜 := ⟨Algebra.lmul ℝ 𝕜 (‖z‖⁻¹ • z), fun x => by simp [norm_smul, n0]⟩
  have : Algebra.lmul ℝ 𝕜 z = ‖z‖ • f.toLinearMap := by ext x; simp [f, smul_smul, n0]
  rw [this, LinearMap.normDet_smul, f.normDet_eq_one]; simp
theorem cov (μ : Measure (Fin j → 𝕜)) [μ.IsAddHaarMeasure] {b : Matrix (Fin j) (Fin j) 𝕜} (hb : b.det ≠ 0)
    (f : (Fin j → 𝕜) → ℝ≥0∞) : ∫⁻ x, f x ∂μ ≤ ENNReal.ofReal (‖b.det‖ ^ dk 𝕜) * ∫⁻ y, f (y ᵥ* b) ∂μ := by
  let L := (toLin' bᵀ).restrictScalars ℝ
  have hL : |LinearMap.det L| = ‖b.det‖ ^ dk 𝕜 := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', det_transpose, norm_abs]
  have p : 0 < ‖b.det‖ ^ dk 𝕜 := pow_pos (norm_pos_iff.2 hb) _
  have := lintegral_map_le (μ := μ) f (g := L) L.continuous_of_finiteDimensional.measurable.aemeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ (abs_pos.1 (hL ▸ p)), lintegral_smul_measure, abs_inv, hL] at this
  simp only [L, LinearMap.restrictScalars_apply, toLin'_apply, mulVec_transpose] at this
  refine le_trans (le_of_eq ?_) (mul_le_mul_right this _)
  rw [smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul p.le, mul_inv_cancel₀ p.ne']; simp
def GindikinKarpelevichIntegrand (ε : ℝ) (Z : Matrix (Fin q) (Fin j) 𝕜) : ℝ := (∏ i : Fin j, DD (cT (i + 1) Z) ^ (-(dk 𝕜 : ℝ) / 2)) *
  DD Z ^ (-(dk 𝕜 * ε) / 2) * ∏ r : Fin q, DD (rT (r + 1) Z) ^ (-(dk 𝕜 : ℝ) / 2)
theorem zero_lt_Ph (ε) (Z : Matrix (Fin q) (Fin j) 𝕜) : 0 < GindikinKarpelevichIntegrand ε Z :=
  mul_pos (mul_pos (Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (zero_lt_DD _) _) (Real.rpow_pos_of_pos (zero_lt_DD _) _))
    (Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (zero_lt_DD _) _)
def hh (ε : ℝ) (y : Fin j → 𝕜) : ℝ := ∏ i, (1 + ‖y i‖ ^ 2) ^ (-(dk 𝕜 * (1 + ε / j) : ℝ) / 2)
theorem row_integrand_le_majorant {ε : ℝ} (hε : 0 < ε) (y : Fin j → 𝕜) :
    (∏ i : Fin j, DD (cT (i + 1) (replicateRow Unit y)) ^ (-(dk 𝕜 : ℝ) / 2)) *
      DD (replicateRow Unit y) ^ (-(dk 𝕜 * ε) / 2) ≤ hh ε y := by
  have p := zero_lt_DD (replicateRow Unit y)
  have : DD (replicateRow Unit y) ^ (-(dk 𝕜 * ε) / 2) ≤ ∏ _i : Fin j, DD (replicateRow Unit y) ^ (-(dk 𝕜 * (ε / j)) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast p.le]
    refine Real.rpow_le_rpow_of_exponent_le (one_le_DD _) ?_
    rcases j.eq_zero_or_pos with rfl | h
    · have : 0 ≤ (dk 𝕜 : ℝ) * ε := by positivity
      simp; linarith
    · have : (j : ℝ) ≠ 0 := by positivity
      apply le_of_eq; field_simp
  refine (mul_le_mul_of_nonneg_left this (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (zero_lt_DD _).le _)).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Real.rpow_nonneg (zero_lt_DD _).le _) (Real.rpow_nonneg p.le _)) fun i _ => ?_
  have p1 : 0 < 1 + ‖y i‖ ^ 2 := by positivity
  rw [show -(dk 𝕜 * (1 + ε / j) : ℝ) / 2 = -(dk 𝕜 : ℝ) / 2 + -(dk 𝕜 * (ε / j)) / 2 by ring, Real.rpow_add p1]
  have a1 : 0 ≤ (dk 𝕜 : ℝ) * (ε / j) := by positivity
  have a2 : 0 ≤ (dk 𝕜 : ℝ) := by positivity
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos p1 ?_ (by linarith)) (Real.rpow_le_rpow_of_nonpos p1 ?_ (by linarith))
    (Real.rpow_nonneg p.le _) (Real.rpow_nonneg p1.le _)
  · simpa [cT] using one_add_norm_sq_le_DD (cT (i + 1) (replicateRow Unit y)) () i
  · simpa using one_add_norm_sq_le_DD (replicateRow Unit y) () i
theorem step {ε : ℝ} (hε : 0 < ε) (μ : Measure (Fin j → 𝕜)) [μ.IsAddHaarMeasure] (Z : Matrix (Fin q) (Fin j) 𝕜) :
    ∫⁻ x, ENNReal.ofReal (GindikinKarpelevichIntegrand ε (cs x Z)) ∂μ ≤ ENNReal.ofReal (GindikinKarpelevichIntegrand ε Z) * ∫⁻ y, ENNReal.ofReal (hh ε y) ∂μ := by
  obtain ⟨b, hb, e⟩ := exists_cholesky_one_add_conjTranspose_mul Z
  have hd : DD Z = ‖b.det‖ ^ 2 := by
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [← det_one_add_conjTranspose_mul_eq_DD, e, det_mul, det_conjTranspose, RCLike.star_def, RCLike.conj_mul]; simp
  have h0 : b.det ≠ 0 := fun z => (zero_lt_DD Z).ne' (by rw [hd, z]; simp)
  have p := norm_pos_iff.2 h0
  refine (cov μ h0 _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (zero_lt_Ph _ _).le]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (row_integrand_le_majorant hε y) (zero_lt_Ph ε Z).le))
  have s1 := DD_cT_cs_vecMul hb e j y
  simp only [cT_eq_self] at s1
  have s2 : ‖b.det‖ ^ dk 𝕜 * DD Z ^ (-(dk 𝕜 : ℝ) / 2) = 1 := by
    rw [hd, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul p.le, ← Real.rpow_add p]
    convert Real.rpow_zero _; push_cast; ring
  simp only [GindikinKarpelevichIntegrand, DD_cT_cs_vecMul hb e, s1, Fin.prod_univ_succ, Fin.val_succ, Fin.val_zero, DD_rT_succ_cs, rT_zero_eq_self,
    Real.mul_rpow (zero_lt_DD _).le (zero_lt_DD _).le, Finset.prod_mul_distrib]
  refine Eq.trans ?_ (mul_one _)
  rw [← s2]
  ring
theorem lintegral_majorant_lt_top {ε : ℝ} (hε : 0 < ε) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] :
    ∫⁻ y, ENNReal.ofReal (hh ε y) ∂(Measure.pi fun _ : Fin j => μ) < ⊤ := by
  refine Integrable.lintegral_lt_top (Integrable.fintype_prod (f := fun (_ : Fin j) (y : 𝕜) =>
    (1 + ‖y‖ ^ 2) ^ (-(dk 𝕜 * (1 + ε / j) : ℝ) / 2)) fun i => integrable_rpow_neg_one_add_norm_sq ?_)
  have : (0 : ℝ) < dk 𝕜 := by exact_mod_cast Module.finrank_pos
  have : (0 : ℝ) < j := by exact_mod_cast i.pos
  have : 0 < dk 𝕜 * (ε / j) := by positivity
  linarith
theorem lintegral_matrixIntegrand_lt_top {ε : ℝ} (hε : 0 < ε) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (q : ℕ) :
    ∫⁻ Z : Fin q → Fin j → 𝕜, ENNReal.ofReal (GindikinKarpelevichIntegrand ε (of Z)) ∂(Measure.pi fun _ => Measure.pi fun _ => μ) < ⊤ := by
  induction q with
  | zero => simp [lintegral_unique]
  | succ q ih =>
    have : SigmaFinite (Measure.pi fun _ : Fin j => μ) := inferInstance
    have : SigmaFinite (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin j => μ) := Measure.pi.sigmaFinite _
    rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) => Measure.pi fun _ : Fin j => μ) 0).symm.lintegral_map_equiv]
    refine ((lintegral_prod_swap (μ := Measure.pi fun _ : Fin j => μ)
      (ν := Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin j => μ) _).symm.trans_le (lintegral_prod_le _)).trans_lt (lt_of_le_of_lt (lintegral_mono fun Z => ?_)
      ((lintegral_mul_const' _ _ (lintegral_majorant_lt_top (j := j) hε μ).ne).trans_lt (ENNReal.mul_lt_top ih (lintegral_majorant_lt_top (j := j) hε μ))))
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    exact step hε _ (of Z)
end LocalHarmonicAnalysis.Lr.B
end
end
section
open Matrix MeasureTheory
open scoped ComplexConjugate ContDiff ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.B
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
open scoped ENNReal
theorem sphericalVector_eq_prod_rowExteriorNorm (j : ℕ) (ε : ℝ) {g : G 𝕜 n} (h : RowExteriorNorm 0 g = 1) : ph (fun a : Fin n => if a.val < j then ε else 0) g =
    (∏ a : Fin n, (RowExteriorNorm (a + 1) g ^ 2) ^ (-(dk 𝕜 : ℝ) / 2)) * (RowExteriorNorm j g ^ 2) ^ (-(dk 𝕜 * ε) / 2) := by
  have p (i) : 0 < RowExteriorNorm i g ^ 2 := pow_pos (zero_lt_rowExteriorNorm i g) 2
  have L (i) : Real.log (RowExteriorNorm i g ^ 2) = 2 * ∑ a : Fin n, if i ≤ a.val then Real.log (dI g a) else 0 := by
    rw [Real.log_pow, RowExteriorNorm, Real.log_prod fun a _ => (iwasawaDiag_pos g a).ne', Finset.sum_filter]; rfl
  have h0 := L 0
  simp only [h, one_pow, Real.log_one, zero_le, if_true] at h0
  simp only [ph, Real.rpow_def_of_pos (p _), Real.rpow_def_of_pos (iwasawaDiag_pos _ _), ← Real.exp_sum, ← Real.exp_add, L]
  congr 1
  have c (b : Fin n) : ∑ a : Fin n, (if a.val + 1 ≤ b.val then Real.log (dI g b) else 0) = b.val * Real.log (dI g b) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fin.card_Iio]
    congr 3; ext a; simp
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
  simp only [c]
  have : ∀ a : Fin n, Real.log (dI g a) * (dk 𝕜 * ((if a.val < j then ε else 0) + (rhoB n a).re)) =
      dk 𝕜 * (ε + (n - 1) / 2) * Real.log (dI g a) - dk 𝕜 * (a.val * Real.log (dI g a)) -
        dk 𝕜 * ε * if j ≤ a.val then Real.log (dI g a) else 0 := fun a => by
    have : (rhoB n a).re = (n - 1) / 2 - a.val := by simp [rhoB]
    rw [this]
    by_cases e : a.val < j
    · simp only [e, e.not_ge, if_true, if_false]; ring
    · simp only [e, not_lt.1 e, if_true, if_false]; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination (-(dk 𝕜 * (ε + (n - 1) / 2)) / 2) * h0
section
variable {j q : ℕ}
def zE : (Fin q → Fin j → 𝕜) ≃ₗ[ℝ] (LowerLeftBlockIndex (j + q) j → 𝕜) where
  toFun W p := W ⟨p.1.1.val - j, by have := p.2.2; omega⟩ ⟨p.1.2.val, p.2.1⟩
  invFun X r c := X ⟨(Fin.natAdd j r, Fin.castAdd q c), by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv W := by funext r c; simp
  right_inv X := by
    funext ⟨⟨a, b⟩, h⟩
    simp only
    congr 3
    have : j ≤ a.val := h.2
    ext; simp; omega
theorem DD_nM_eq_DD_zE_symm (X : LowerLeftBlockIndex (j + q) j → 𝕜) : DD (nM j X) = DD (of (zE.symm X)) := by
  have : (nM j X).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks 0 0 (of (zE.symm X)) 0 := by
    ext (a | a) (b | b)
    · exact dif_neg (by simp)
    · exact dif_neg (by simp)
    · exact dif_pos (by simp)
    · exact dif_neg (by simp)
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [← det_one_add_mul_conjTranspose_eq, ← det_one_add_mul_conjTranspose_eq, ← det_submatrix_equiv_self finSumFinEquiv, submatrix_add, Pi.add_apply, Pi.add_apply,
    submatrix_one_equiv, ← submatrix_mul_equiv _ _ _ finSumFinEquiv, ← conjTranspose_submatrix, this,
    fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add]
  simp
theorem sphericalVector_oppositeUnipotent (ε : ℝ) (W : Fin q → Fin j → 𝕜) :
    ph (fun a : Fin (j + q) => if a.val < j then ε else 0) (nb j (zE W)) = GindikinKarpelevichIntegrand ε (of W) := by
  rw [sphericalVector_eq_prod_rowExteriorNorm j ε (mon' _ j 0 _ 0 le_rfl zero_le_one).2.2.2.1, GindikinKarpelevichIntegrand, Fin.prod_univ_add]
  simp only [Dl_nb_sq, DD_nM_eq_DD_zE_symm, cut_self, LinearEquiv.symm_apply_apply]
  have e1 (i : Fin j) : of (zE.symm (cut j ((Fin.castAdd q i).val + 1) (zE W))) = cT (i + 1) (of W) := by
    ext r c
    have : i.val + 1 ≤ j + r.val := by omega
    simp only [zE, cut, cT, of_apply, LinearEquiv.coe_symm_mk, Fin.val_natAdd, Fin.val_castAdd, this, true_and]
    simp
  have e2 (i : Fin q) : of (zE.symm (cut j ((Fin.natAdd j i).val + 1) (zE W))) = rT (i + 1) (of W) := by
    ext r c
    have : c.val ≤ j + i.val := by omega
    simp [zE, cut, rT, this]
  simp only [e1, e2]; ring
end
theorem haar_map {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₗ[ℝ] E') (μ : Measure E) [μ.IsAddHaarMeasure] : (μ.map e).IsAddHaarMeasure :=
  e.toContinuousLinearEquiv.isAddHaarMeasure_map μ
theorem lintegral_sphericalVector_lt_top (j : ℕ) (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ X, ENNReal.ofReal (ph (fun a : Fin n => if a.val < j then ε else 0) (nb j X)) ∂μ < ⊤ := by
  rcases le_or_gt j n with h | h
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
    let μ0 : Measure 𝕜 := Measure.addHaar
    let π : Measure (Fin q → Fin j → 𝕜) := Measure.pi fun _ => Measure.pi fun _ => μ0
    have : (Measure.pi fun _ : Fin j => μ0).IsAddHaarMeasure := inferInstance
    have : SigmaFinite (Measure.pi fun _ : Fin j => μ0) := inferInstance
    have : π.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    have := haar_map zE π
    rw [Measure.isAddLeftInvariant_eq_smul μ (π.map zE), lintegral_smul_measure]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ((lintegral_map_le _
      (by exact (zE (𝕜 := 𝕜)).toLinearMap.continuous_of_finiteDimensional.measurable.aemeasurable)).trans_lt ?_)
    simp only [sphericalVector_oppositeUnipotent]
    exact lintegral_matrixIntegrand_lt_top hε μ0 q
  · have : IsEmpty (LowerLeftBlockIndex n j) := ⟨fun p => by have := p.2.2; omega⟩
    rw [lintegral_unique]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_univ.measure_lt_top
theorem oppositeUnipotent_continuous (j) : Continuous (nb j : (LowerLeftBlockIndex n j → 𝕜) → G 𝕜 n) := by
  have (a b : Fin n) : Continuous fun X : LowerLeftBlockIndex n j → 𝕜 => nM j X a b := by unfold nM; split_ifs <;> fun_prop
  exact cont_gl (fun a b => continuous_const.add (this a b)) fun a b => continuous_const.sub (this a b)
theorem continuous_sphericalVector (ν) : Continuous (ph ν : G 𝕜 n → ℝ) :=
  continuous_finsetProd _ fun a _ => (sm_fun_dI a).cont.rpow_const fun g => .inl (iwasawaDiag_pos g a).ne'
theorem sphericalVector_mul_maximalCompact (ν) (g : G 𝕜 n) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) : ph ν (g * k) = ph ν g := by simp [ph, dI_mul_compact_eq g hk]
def cj (j : ℕ) (k : G 𝕜 n) : (LowerLeftBlockIndex n j → 𝕜) →ₗ[ℝ] (LowerLeftBlockIndex n j → 𝕜) where
  toFun X p := (k.val * nM j X * (k⁻¹).val) p.1.1 p.1.2
  map_add' X Y := by funext p; simp [nilpotentMatrix_add, mul_add, add_mul]
  map_smul' t X := by funext p; simp [nM_real_smul]
theorem nilpotentMatrix_conj_of_mem {j} {k : G 𝕜 n} (h : k ∈ MaximalCompactInterLevi 𝕜 n j) (X) : nM j (cj j k X) = k.val * nM j X * (k⁻¹).val := by
  ext a b
  have h1 : MemMaximalParabolic j k := h.2
  have h2 : MemMaximalParabolic j k⁻¹ := (inv_mem h).2
  rw [nM]; split_ifs with e
  · rfl
  rw [mul_apply, K_inv h.1]
  refine (Finset.sum_eq_zero fun c _ => ?_).symm
  rw [mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [nM]; split_ifs with e'
  · rcases not_and_or.1 e with e | e
    · simp [h1 b c e'.1 (not_lt.1 e)]
    · have := h2 d a (not_le.1 e) e'.2
      rw [K_inv h.1, conjTranspose_apply, star_eq_zero] at this
      simp [this]
  · simp
theorem mul_oppositeUnipotent_eq {j} {k : G 𝕜 n} (h : k ∈ MaximalCompactInterLevi 𝕜 n j) (X) : k * nb j X = nb j (cj j k X) * k := Units.ext (by
  simp only [Units.val_mul, oppositeUnipotent_val, nilpotentMatrix_conj_of_mem h, add_mul, mul_add, Matrix.mul_assoc, Units.inv_mul, mul_one, one_mul])
theorem conj_inv_conj_nilradical {j} {k : G 𝕜 n} (h : k ∈ MaximalCompactInterLevi 𝕜 n j) (X) : cj j k⁻¹ (cj j k X) = X := by
  funext p
  show ((k⁻¹).val * nM j (cj j k X) * (k⁻¹⁻¹).val) p.1.1 p.1.2 = _
  rw [nilpotentMatrix_conj_of_mem h, inv_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
    Units.inv_mul, Matrix.mul_one]
  simp [nM, p.2.1, p.2.2]
theorem map_conj_haar_eq {j} {k : G 𝕜 n} (h : k ∈ MaximalCompactInterLevi 𝕜 n j) (μ : Measure (LowerLeftBlockIndex n j → 𝕜)) [μ.IsAddHaarMeasure] :
    μ.map (cj j k) = μ := by
  let e : (LowerLeftBlockIndex n j → 𝕜) ≃ₗ[ℝ] (LowerLeftBlockIndex n j → 𝕜) := .ofLinearMap (cj j k) (cj j k⁻¹)
    (LinearMap.ext fun X => by simpa using conj_inv_conj_nilradical (inv_mem h) X) (LinearMap.ext (conj_inv_conj_nilradical h))
  have := haar_map e μ
  have e1 := Measure.isAddLeftInvariant_eq_smul (μ.map e) μ
  let S := {X : LowerLeftBlockIndex n j → 𝕜 | RowExteriorNorm j (nb j X) < 2}
  have So : IsOpen S := isOpen_lt ((sm_fun_Dl j).cont.comp (oppositeUnipotent_continuous j)) continuous_const
  have S0 : μ S ≠ 0 := So.measure_ne_zero μ ⟨0, by
    have : nb j (0 : LowerLeftBlockIndex n j → 𝕜) = 1 := Units.ext (by ext a b; simp [oppositeUnipotent_val, nM])
    simp [S, this, Dl_eq_one_of_mem_KK j (one_mem _)]⟩
  have S1 : μ S ≠ ⊤ := ((measure_mono fun X hX => mem_closedBall_zero_iff.2 (by
    have := (mon' n j 0 X 0 le_rfl zero_le_one).2.2.2.2
    have h2 : RowExteriorNorm j (nb j X) < 2 := hX
    nlinarith [zero_lt_rowExteriorNorm j (nb j X), norm_nonneg X])).trans_lt (isCompact_closedBall 0 2).measure_lt_top).ne
  have inv (X) : RowExteriorNorm j (nb j (cj j k X)) = RowExteriorNorm j (nb j X) := by
    have h1 := Dl_mul_of_memMaximalParabolic (i := j) h.2 1
    rw [mul_one, Dl_eq_one_of_mem_KK j h.1, Dl_eq_one_of_mem_KK j (one_mem _), mul_one] at h1
    rw [← Dl_mul_of_mem_KK j _ h.1, ← mul_oppositeUnipotent_eq h, Dl_mul_of_memMaximalParabolic h.2, ← h1, one_mul]
  have e2 : μ.map e S = μ S := by
    rw [Measure.map_apply (f := e) (e.toLinearMap.continuous_of_finiteDimensional.measurable) So.measurableSet]
    congr 1; ext X; exact iff_of_eq (congrArg (· < 2) (inv X))
  rw [e1, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.mul_eq_right S0 S1, ENNReal.coe_eq_one] at e2
  rw [e2, one_smul] at e1
  exact e1
theorem gk' : GK 𝕜 := fun n j μ _ ε hε => by
  have : SecondCountableTopology (G 𝕜 n) := val_emb.secondCountableTopology
  have := isProbabilityMeasure_hm (MaximalCompactInterLevi 𝕜 n j)
  set ν := fun a : Fin n => if a.val < j then ε else 0
  have c : Continuous fun p : (LowerLeftBlockIndex n j → 𝕜) × MaximalCompactInterLevi 𝕜 n j => ph ν (p.2.1 * nb j p.1) :=
    (continuous_sphericalVector ν).comp ((continuous_subtype_val.comp continuous_snd).mul ((oppositeUnipotent_continuous j).comp continuous_fst))
  refine ⟨c.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (f := fun p : (LowerLeftBlockIndex n j → 𝕜) × MaximalCompactInterLevi 𝕜 n j => ph ν (p.2.1 * nb j p.1))
    (Filter.Eventually.of_forall fun p =>
    Finset.prod_nonneg fun a _ => Real.rpow_nonneg (iwasawaDiag_pos _ _).le _)).2 ?_⟩
  rw [← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans_lt ?_
  have (k : MaximalCompactInterLevi 𝕜 n j) : ∫⁻ X, ENNReal.ofReal (ph ν (k.1 * nb j X)) ∂μ = ∫⁻ X, ENNReal.ofReal (ph ν (nb j X)) ∂μ := by
    simp only [mul_oppositeUnipotent_eq k.2, sphericalVector_mul_maximalCompact ν _ k.2.1]
    conv_rhs => rw [← map_conj_haar_eq k.2 μ]
    exact (lintegral_map ((continuous_sphericalVector ν).comp (oppositeUnipotent_continuous j)).measurable.ennreal_ofReal
      (cj j k.1).continuous_of_finiteDimensional.measurable).symm
  simp only [Prod.swap, this, lintegral_const, measure_univ, mul_one]
  exact lintegral_sphericalVector_lt_top j μ hε
end LocalHarmonicAnalysis.Lr.B
namespace LocalHarmonicAnalysis.Lr
theorem gk {𝕜 : Type} [RCLike 𝕜] : GK 𝕜 := B.gk'
end LocalHarmonicAnalysis.Lr
end
end
