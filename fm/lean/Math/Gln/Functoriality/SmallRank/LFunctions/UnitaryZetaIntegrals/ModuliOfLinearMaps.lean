import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
section gen
variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
theorem measure_pi_map_eq_prod_smul (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)] (f : ∀ i, X i → X i)
    (hf : ∀ i, Measurable (f i)) (r : ι → ℝ≥0) (h : ∀ i, (ν i).map (f i) = r i • ν i) :
    (Measure.pi ν).map (fun x i => f i (x i)) = (∏ i, r i) • Measure.pi ν := by
  have mF : Measurable fun (x : ∀ i, X i) i => f i (x i) :=
    measurable_pi_lambda fun i => (hf i).comp (measurable_pi_apply i)
  have A : Measure.pi (fun i => r i • ν i) = (Measure.pi ν).map (fun x i => f i (x i)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [map_apply mF (MeasurableSet.univ_pi hs)]
    have : (fun (x : ∀ i, X i) i => f i (x i)) ⁻¹' Set.univ.pi s = Set.univ.pi fun i => f i ⁻¹' s i := by
      ext; simp
    rw [this, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← h i, map_apply (hf i) (hs i)]
  have B : Measure.pi (fun i => r i • ν i) = (∏ i, r i) • Measure.pi ν := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, ENNReal.ofNNReal_finsetProd,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [← A, B]
end gen
section fld
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}
abbrev SquareArrayFunctions (n : ℕ) (K : Type) := Fin n × Fin n → K
def rmL (g : Matrix (Fin n) (Fin n) (Fv F w)) (M : SquareArrayFunctions n (Fv F w)) : SquareArrayFunctions n (Fv F w) :=
  fun p => ∑ k, g p.1 k * M (k, p.2)
def rmR (g : Matrix (Fin n) (Fin n) (Fv F w)) (M : SquareArrayFunctions n (Fv F w)) : SquareArrayFunctions n (Fv F w) :=
  fun p => ∑ k, M (p.1, k) * g k p.2
theorem continuous_matrixLeftMul (g : Matrix (Fin n) (Fin n) (Fv F w)) : Continuous (rmL g) :=
  continuous_pi fun p => continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply _)
theorem continuous_matrixRightMul (g : Matrix (Fin n) (Fin n) (Fv F w)) : Continuous (rmR g) :=
  continuous_pi fun p => continuous_finsetSum _ fun k _ => (continuous_apply _).mul continuous_const
theorem matrixLeftMul_mul (g h : Matrix (Fin n) (Fin n) (Fv F w)) (M : SquareArrayFunctions n (Fv F w)) :
    rmL (g * h) M = rmL g (rmL h M) := by
  funext p
  simp only [rmL, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem matrixRightMul_mul (g h : Matrix (Fin n) (Fin n) (Fv F w)) (M : SquareArrayFunctions n (Fv F w)) :
    rmR (g * h) M = rmR h (rmR g M) := by
  funext p
  simp only [rmR, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem matrixLeftMul_one (M : SquareArrayFunctions n (Fv F w)) : rmL 1 M = M := by
  funext p; simp [rmL, Matrix.one_apply]
theorem matrixRightMul_one (M : SquareArrayFunctions n (Fv F w)) : rmR 1 M = M := by
  funext p; simp [rmR, Matrix.one_apply]
def mfB (n : ℕ) (w : Pl F) : Set (SquareArrayFunctions n (Fv F w)) := {M | ∀ p, ‖M p‖ ≤ 1}
theorem integralMatrixBall_eq_pi : mfB n w = Set.univ.pi fun _ => {x : Fv F w | ‖x‖ ≤ 1} := by ext; simp [mfB]
theorem measurableSet_integralMatrixBall : MeasurableSet (mfB n w) := by
  rw [integralMatrixBall_eq_pi]; exact MeasurableSet.univ_pi fun _ => meas_ball 1
theorem measure_integralMatrixBall_ne_zero (μ : Measure (SquareArrayFunctions n (Fv F w))) [μ.IsAddHaarMeasure] : μ (mfB n w) ≠ 0 := by
  refine IsOpen.measure_ne_zero μ ?_ ⟨0, by simp [mfB]⟩
  rw [integralMatrixBall_eq_pi]; exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_int w
theorem measure_integralMatrixBall_ne_top (μ : Measure (SquareArrayFunctions n (Fv F w))) [μ.IsAddHaarMeasure] : μ (mfB n w) ≠ ⊤ := by
  refine (IsCompact.measure_lt_top ?_).ne
  rw [integralMatrixBall_eq_pi]; exact isCompact_univ_pi fun _ => isCompact_int w
theorem measure_matrixBall_zpow (μ : Measure (SquareArrayFunctions n (Fv F w))) [μ.IsAddHaarMeasure] (k : ℤ) :
    μ {M | ∀ p, ‖M p‖ ≤ qv w ^ k} = ENNReal.ofReal (qv w ^ ((n : ℤ) * (n * k))) * μ (mfB n w) := by
  obtain ⟨c, -, rfl⟩ := addHaar_eq_smul μ (Measure.pi fun _ : Fin n × Fin n => localFieldHaar w)
  have h0 := pi_box (v := w) (fun _ : Fin n × Fin n => (0 : ℤ))
  have hk := pi_box (v := w) (fun _ : Fin n × Fin n => k)
  simp only [zpow_zero, Finset.sum_const_zero, ENNReal.ofReal_one] at h0
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def, mfB, h0, hk, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_one]
  rw [mul_comm]; congr 3; simp; ring
theorem matrixLeftMul_diagonal (d : Fin n → Fv F w) (M : SquareArrayFunctions n (Fv F w)) (p) : rmL (diagonal d) M p = d p.1 * M p := by
  simp [rmL, diagonal_apply]
theorem matrixRightMul_diagonal (d : Fin n → Fv F w) (M : SquareArrayFunctions n (Fv F w)) (p) : rmR (diagonal d) M p = M p * d p.2 := by
  simp [rmR, diagonal_apply]
theorem norm_sum_le_one_of_forall_le_one {x : Fin n → Fv F w} (h : ∀ k, ‖x k‖ ≤ 1) : ‖∑ k, x k‖ ≤ 1 :=
  norm_sum_le_of_le_local _ _ zero_le_one fun k _ => h k
theorem haar_map_matrixLeftMul (μ : Measure (SquareArrayFunctions n (Fv F w))) [μ.IsAddHaarMeasure] (g : GL (Fin n) (Fv F w)) :
    μ.map (rmL g.val) = ENNReal.ofReal (‖g.val.det‖ ^ (n : ℤ))⁻¹ • μ := by
  refine gl_scale μ (fun g => AddMonoidHom.mk' (rmL g.val) fun a b => by
      funext p; simp [rmL, mul_add, Finset.sum_add_distrib]) (fun g => continuous_matrixLeftMul _)
    (fun x => by simp [matrixLeftMul_one]) (fun g h x => by simp [Units.val_mul, matrixLeftMul_mul]) measurableSet_integralMatrixBall (measure_integralMatrixBall_ne_zero μ)
    (measure_integralMatrixBall_ne_top μ) (fun k hk x hx p => norm_sum_le_one_of_forall_le_one fun m => by
      rw [norm_mul]; exact mul_le_one₀ ((mem_integralGLSubgroup.1 hk).1 _ _) (norm_nonneg _) (hx _)) n ?_ g
  have e : (AddMonoidHom.mk' (rmL (tμ n w fun _ => (1 : ℤ)).val) fun a b => by
      funext p; simp [rmL, mul_add, Finset.sum_add_distrib]) ⁻¹' mfB n w =
      {M | ∀ p, ‖M p‖ ≤ qv w ^ (1 : ℤ)} := by
    ext M
    simp only [Set.mem_preimage, AddMonoidHom.mk'_apply, mfB, Set.mem_ofPred_eq, tμ, diagonalGL_val, matrixLeftMul_diagonal,
      norm_mul, norm_unif_zpow]
    refine forall_congr' fun p => ?_
    rw [_root_.zpow_neg, zpow_one, inv_mul_le_iff₀ (residueCard_pos₃ w), mul_one]
  rw [e, measure_matrixBall_zpow μ 1, mul_one]
theorem haar_map_matrixRightMul (μ : Measure (SquareArrayFunctions n (Fv F w))) [μ.IsAddHaarMeasure] (g : GL (Fin n) (Fv F w)) :
    μ.map (rmR g.val) = ENNReal.ofReal (‖g.val.det‖ ^ (n : ℤ))⁻¹ • μ := by
  have H := gl_scale μ (fun g => AddMonoidHom.mk' (rmR (g⁻¹).val) fun a b => by
      funext p; simp [rmR, add_mul, Finset.sum_add_distrib]) (fun g => continuous_matrixRightMul _)
    (fun x => by simp [matrixRightMul_one]) (fun g h x => by simp [_root_.mul_inv_rev, Units.val_mul, matrixRightMul_mul])
    measurableSet_integralMatrixBall (measure_integralMatrixBall_ne_zero μ)
    (measure_integralMatrixBall_ne_top μ) (fun k hk x hx p => norm_sum_le_one_of_forall_le_one fun m => by
      rw [norm_mul]; exact mul_le_one₀ (hx _) (norm_nonneg _) ((mem_integralGLSubgroup.1 hk).2 _ _)) (-(n : ℤ)) ?_ g⁻¹
  · simp only [AddMonoidHom.mk'_apply, inv_inv] at H
    rw [H]; congr 2
    have : (g⁻¹ : GL (Fin n) (Fv F w)).val.det = (g.val.det)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one])
    rw [this, norm_inv, _root_.inv_zpow', neg_neg]
  have e : (AddMonoidHom.mk' (rmR ((tμ n w fun _ => (1 : ℤ))⁻¹).val) fun a b => by
      funext p; simp [rmR, add_mul, Finset.sum_add_distrib]) ⁻¹' mfB n w =
      {M | ∀ p, ‖M p‖ ≤ qv w ^ (-1 : ℤ)} := by
    ext M
    simp only [← tμ_neg]
    simp only [Set.mem_preimage, AddMonoidHom.mk'_apply, mfB, Set.mem_ofPred_eq, tμ, diagonalGL_val,
      matrixRightMul_diagonal, norm_mul, norm_unif_zpow, Pi.neg_apply, neg_neg]
    refine forall_congr' fun p => ?_
    rw [zpow_one, ← le_div_iff₀ (residueCard_pos₃ w), _root_.zpow_neg, zpow_one, one_div]
  rw [e, measure_matrixBall_zpow μ (-1)]; congr 3; ring
theorem haar_map_matrixLeftMul_rightMul (μ : Measure (SquareArrayFunctions n (Fv F w))) [μ.IsAddHaarMeasure] (c d : GL (Fin n) (Fv F w)) :
    μ.map (fun M => rmR d.val (rmL c.val M)) =
      ((Real.toNNReal (‖c.val.det‖ ^ n * ‖d.val.det‖ ^ n))⁻¹ : ℝ≥0) • μ := by
  rw [show (fun M => rmR d.val (rmL c.val M)) = rmR d.val ∘ rmL c.val from rfl,
    ← Measure.map_map (continuous_matrixRightMul _).measurable (continuous_matrixLeftMul _).measurable, haar_map_matrixLeftMul,
    Measure.map_smul _ (continuous_matrixRightMul d.val).measurable.aemeasurable,
    haar_map_matrixRightMul, smul_smul]
  congr 1
  have hc : 0 < ‖c.val.det‖ ^ n := pow_pos (norm_pos_iff.2 c.det_ne_zero) n
  have hd : 0 < ‖d.val.det‖ ^ n := pow_pos (norm_pos_iff.2 d.det_ne_zero) n
  simp only [zpow_natCast]
  rw [ENNReal.coe_inv (by simpa using mul_pos hc hd), ← ENNReal.ofReal.eq_1, ENNReal.ofReal_mul hc.le,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
    ENNReal.ofReal_inv_of_pos hd, ENNReal.ofReal_inv_of_pos hc, mul_comm]
end fld
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
abbrev SemilocalMatrixSpace (n : ℕ) (v : V E) := Fin n × Fin n → SemilocalCompletion v
def matrixLeftMulLocal (g : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) (M : SemilocalMatrixSpace n v) : SemilocalMatrixSpace n v := fun p => ∑ k, g p.1 k * M (k, p.2)
def matrixRightMulLocal (g : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) (M : SemilocalMatrixSpace n v) : SemilocalMatrixSpace n v := fun p => ∑ k, M (p.1, k) * g k p.2
theorem matrixLeftMulLocal_cont (g : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) : Continuous (matrixLeftMulLocal g) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)
theorem matrixRightMulLocal_cont (g : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) : Continuous (matrixRightMulLocal g) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ => (continuous_apply _).mul continuous_const
abbrev PlacewiseMatrixSpace (n : ℕ) (v : V E) := ∀ w : Ov v, SquareArrayFunctions n (Fv E w.1)
def matrixPlaceComponentsEquiv : SemilocalMatrixSpace n v ≃ₜ+ PlacewiseMatrixSpace n v where
  toFun M w p := evO w (M p)
  invFun Z p := mkA fun w => Z w p
  left_inv M := rfl
  right_inv Z := rfl
  map_add' M M' := by funext w p; simp
  continuous_toFun := continuous_pi fun w => continuous_pi fun p => (continuous_semilocalEval w).comp (continuous_apply p)
  continuous_invFun := continuous_pi fun p => continuous_semilocalCompletion_of_eval fun w => by
    simp only [semilocalEval_mk]; exact (continuous_apply p).comp (continuous_apply w)
theorem matrixPlaceComponentsEquiv_apply (M : SemilocalMatrixSpace n v) (w p) : matrixPlaceComponentsEquiv M w p = evO w (M p) := rfl
theorem matrixPlaceComponentsEquiv_leftMul_rightMul (c d : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) (M : SemilocalMatrixSpace n v) :
    matrixPlaceComponentsEquiv (matrixRightMulLocal d (matrixLeftMulLocal c M)) = fun w => rmR (d.map (evO w)) (rmL (c.map (evO w)) (matrixPlaceComponentsEquiv M w)) := by
  funext w p; simp [matrixPlaceComponentsEquiv_apply, matrixLeftMulLocal, matrixRightMulLocal, rmL, rmR, _root_.map_sum, map_mul]
def nuZ (n : ℕ) (v : V E) : Measure (PlacewiseMatrixSpace n v) := Measure.pi fun w : Ov v => Measure.pi fun _ : Fin n × Fin n => localFieldHaar w.1
instance : (nuZ n v).IsAddHaarMeasure := by unfold nuZ; infer_instance
def muA (n : ℕ) (v : V E) : Measure (SemilocalMatrixSpace n v) := (nuZ n v).map (matrixPlaceComponentsEquiv (n := n) (v := v)).symm
instance : (muA n v).IsAddHaarMeasure := (matrixPlaceComponentsEquiv (n := n) (v := v)).symm.isAddHaarMeasure_map _
theorem semilocalMatrixMeasure_map_leftMul_rightMul (c d : LocalSiegelLevi n v) :
    (muA n v).map (fun M => matrixRightMulLocal d.val (matrixLeftMulLocal c.val M)) = ENNReal.ofReal (abA c ^ n * abA d ^ n)⁻¹ • muA n v := by
  have hL : Continuous (fun M => matrixRightMulLocal d.val (matrixLeftMulLocal c.val M)) := (matrixRightMulLocal_cont _).comp (matrixLeftMulLocal_cont _)
  let LZ : PlacewiseMatrixSpace n v → PlacewiseMatrixSpace n v := fun Z w => rmR (gw w d).val (rmL (gw w c).val (Z w))
  have hLZ : Continuous LZ := continuous_pi fun w => ((continuous_matrixRightMul _).comp (continuous_matrixLeftMul _)).comp (continuous_apply w)
  have e : (fun M => matrixRightMulLocal d.val (matrixLeftMulLocal c.val M)) ∘ matrixPlaceComponentsEquiv.symm = matrixPlaceComponentsEquiv.symm ∘ LZ := funext fun Z => by
    apply matrixPlaceComponentsEquiv.injective; simp only [Function.comp_apply, ContinuousAddEquiv.apply_symm_apply, matrixPlaceComponentsEquiv_leftMul_rightMul]; rfl
  have hp := measure_pi_map_eq_prod_smul (fun w : Ov v => Measure.pi fun _ : Fin n × Fin n => localFieldHaar w.1)
    (fun w Z => rmR (gw w d).val (rmL (gw w c).val Z)) (fun w => ((continuous_matrixRightMul _).comp (continuous_matrixLeftMul _)).measurable)
    _ fun w => haar_map_matrixLeftMul_rightMul _ (gw w c) (gw w d)
  have hS : Continuous (⇑(matrixPlaceComponentsEquiv (n := n) (v := v)).symm) := map_continuous _
  rw [muA, Measure.map_map hL.measurable hS.measurable, e,
    ← Measure.map_map hS.measurable hLZ.measurable]
  change ((nuZ n v).map LZ).map _ = _
  rw [nuZ, hp, Measure.map_smul _ hS.measurable.aemeasurable]
  congr 1
  rw [Real.toNNReal_inv, Finset.prod_inv_distrib, ← Real.toNNReal_prod_of_nonneg fun w _ => by positivity]
  congr 2
  simp only [placeComponent_det, abA, Finset.prod_mul_distrib, Finset.prod_pow]
theorem haar_map_matrixLeftMulLocal_rightMulLocal (μ : Measure (SemilocalMatrixSpace n v)) [μ.IsAddHaarMeasure] (c d : LocalSiegelLevi n v) :
    μ.map (fun M => matrixRightMulLocal d.val (matrixLeftMulLocal c.val M)) = ENNReal.ofReal (abA c ^ n * abA d ^ n)⁻¹ • μ := by
  obtain ⟨κ, -, rfl⟩ := addHaar_eq_smul μ (muA n v)
  have hL : Continuous (fun M => matrixRightMulLocal d.val (matrixLeftMulLocal c.val M)) := (matrixRightMulLocal_cont _).comp (matrixLeftMulLocal_cont _)
  rw [Measure.map_smul _ hL.measurable.aemeasurable, semilocalMatrixMeasure_map_leftMul_rightMul, smul_comm]
def skewCongruenceAction (c : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) : Skew n (SemilocalCompletion v) := ⟨c.val * b.1 * c.valᴴ, by
  have hb : b.1ᴴ = -b.1 := b.2
  show star (c.val * b.1 * c.valᴴ) = -(c.val * b.1 * c.valᴴ)
  rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hb]
  simp [Matrix.mul_assoc]⟩
theorem skewCongruenceAction_val (c : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) : (skewCongruenceAction c b).1 = c.val * b.1 * c.valᴴ := rfl
theorem skewCongruenceAction_skewCongruenceAction (c d : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) : skewCongruenceAction c (skewCongruenceAction d b) = skewCongruenceAction (c * d) b :=
  Subtype.ext (by simp [skewCongruenceAction_val, Matrix.mul_assoc, conjTranspose_mul])
theorem skewCongruenceAction_one (b : Skew n (SemilocalCompletion v)) : skewCongruenceAction 1 b = b := Subtype.ext (by simp [skewCongruenceAction_val])
theorem continuous_skewCongruenceAction (c : LocalSiegelLevi n v) : Continuous (skewCongruenceAction c) :=
  Continuous.subtype_mk ((continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const) _
def skewCongruenceEquiv (c : LocalSiegelLevi n v) : Skew n (SemilocalCompletion v) ≃ₜ+ Skew n (SemilocalCompletion v) where
  toFun := skewCongruenceAction c
  invFun := skewCongruenceAction c⁻¹
  left_inv b := by rw [skewCongruenceAction_skewCongruenceAction, inv_mul_cancel, skewCongruenceAction_one]
  right_inv b := by rw [skewCongruenceAction_skewCongruenceAction, mul_inv_cancel, skewCongruenceAction_one]
  map_add' b b' := Subtype.ext (by simp [skewCongruenceAction_val, Matrix.mul_add, Matrix.add_mul])
  continuous_toFun := continuous_skewCongruenceAction c
  continuous_invFun := continuous_skewCongruenceAction c⁻¹
theorem star_half : star (⅟2 : SemilocalCompletion v) = ⅟2 := by
  have := congrArg star (invOf_mul_self (2 : SemilocalCompletion v))
  rw [star_mul', star_one, star_ofNat] at this
  exact (invOf_eq_left_inv this).symm
theorem skew_entry (b : Skew n (SemilocalCompletion v)) (i j) : star (b.1 j i) = -b.1 i j := by
  have hb : b.1ᴴ = -b.1 := b.2
  have := congrFun (congrFun hb i) j
  simpa [conjTranspose_apply] using this
variable (u : (SemilocalCompletion v)ˣ) (hu : star (u : SemilocalCompletion v) = -u)
include hu in
theorem star_units_inv_eq_neg : star ((u⁻¹ : (SemilocalCompletion v)ˣ) : SemilocalCompletion v) = -((u⁻¹ : (SemilocalCompletion v)ˣ) : SemilocalCompletion v) := by
  have h := congrArg star (u.mul_inv)
  rw [star_mul', hu, star_one] at h
  have h2 : (u : SemilocalCompletion v) * ((u⁻¹ : (SemilocalCompletion v)ˣ) : SemilocalCompletion v) = 1 := u.mul_inv
  linear_combination (-star ((u⁻¹ : (SemilocalCompletion v)ˣ) : SemilocalCompletion v)) * h2 + (-((u⁻¹ : (SemilocalCompletion v)ˣ) : SemilocalCompletion v)) * h
def phS : Skew n (SemilocalCompletion v) × Skew n (SemilocalCompletion v) ≃ₜ+ SemilocalMatrixSpace n v where
  toFun S p := S.1.1 p.1 p.2 + u * S.2.1 p.1 p.2
  invFun M := (⟨of fun i j => ⅟2 * (M (i, j) - star (M (j, i))), by
      show (of fun i j => ⅟2 * (M (i, j) - star (M (j, i))))ᴴ = -(of fun i j => ⅟2 * (M (i, j) - star (M (j, i))))
      ext i j; simp [conjTranspose_apply, star_half]; ring⟩,
    ⟨of fun i j => ((u⁻¹ : (SemilocalCompletion v)ˣ) : SemilocalCompletion v) * ⅟2 * (M (i, j) + star (M (j, i))), by
      show (of fun i j => ((u⁻¹ : (SemilocalCompletion v)ˣ) : SemilocalCompletion v) * ⅟2 * (M (i, j) + star (M (j, i))))ᴴ =
        -(of fun i j => ((u⁻¹ : (SemilocalCompletion v)ˣ) : SemilocalCompletion v) * ⅟2 * (M (i, j) + star (M (j, i))))
      ext i j; simp [conjTranspose_apply, star_half, star_units_inv_eq_neg u hu]; ring⟩)
  left_inv S := by
    have h2 := invOf_mul_self (2 : SemilocalCompletion v)
    have hu' : (u : SemilocalCompletion v) * ((u⁻¹ : (SemilocalCompletion v)ˣ) : SemilocalCompletion v) = 1 := u.mul_inv
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext i j <;>
      simp only [of_apply, star_add, star_mul', hu, skew_entry]
    · linear_combination (S.1.1 i j) * h2
    · linear_combination (S.2.1 i j * ((u⁻¹ : (SemilocalCompletion v)ˣ) : SemilocalCompletion v) * u) * h2 + (S.2.1 i j) * hu'
  right_inv M := by
    have h2 := invOf_mul_self (2 : SemilocalCompletion v)
    have hu' : (u : SemilocalCompletion v) * ((u⁻¹ : (SemilocalCompletion v)ˣ) : SemilocalCompletion v) = 1 := u.mul_inv
    funext ⟨i, j⟩
    simp only [of_apply]
    linear_combination (M (i, j)) * h2 + ⅟2 * (M (i, j) + star (M (j, i))) * hu'
  map_add' S S' := by funext p; simp; ring
  continuous_toFun := continuous_pi fun p =>
    ((continuous_subtype_val.comp continuous_fst).matrix_elem p.1 p.2).add
      (continuous_const.mul ((continuous_subtype_val.comp continuous_snd).matrix_elem p.1 p.2))
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _)
      (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _)
    · exact continuous_const.mul ((continuous_apply _).sub ((continuous_apply _).star))
    · exact continuous_const.mul ((continuous_apply _).add ((continuous_apply _).star))
theorem skewPairToMatrix_apply (S : Skew n (SemilocalCompletion v) × Skew n (SemilocalCompletion v)) (p) :
    phS u hu S p = S.1.1 p.1 p.2 + u * S.2.1 p.1 p.2 := rfl
theorem skewPairToMatrix_skewCongruenceAction (c : LocalSiegelLevi n v) (S : Skew n (SemilocalCompletion v) × Skew n (SemilocalCompletion v)) :
    matrixRightMulLocal (star c).val (matrixLeftMulLocal c.val (phS u hu S)) = phS u hu (skewCongruenceAction c S.1, skewCongruenceAction c S.2) := by
  funext ⟨i, j⟩
  simp only [matrixRightMulLocal, matrixLeftMulLocal, skewPairToMatrix_apply, skewCongruenceAction_val, Matrix.mul_apply, Units.coe_star, star_eq_conjTranspose,
    conjTranspose_apply, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
theorem absDet_star (c : LocalSiegelLevi n v) : abA (star c) = abA c := by
  simp only [abA, Units.coe_star, star_eq_conjTranspose, det_conjTranspose]
  rw [← prod_comp_conjPlaceOver₂]
  exact Finset.prod_congr rfl fun w _ => by rw [norm_semilocalEval_star, conjPlaceOver_conjPlaceOver]
include hu in
theorem skewVolume_map_skewCongruenceAction (c : LocalSiegelLevi n v) : (volU n v).map (skewCongruenceAction c) = ENNReal.ofReal (abA c ^ n)⁻¹ • volU n v := by
  have : ((volU n v).map (skewCongruenceEquiv c)).IsAddHaarMeasure := (skewCongruenceEquiv c).isAddHaarMeasure_map _
  obtain ⟨κ, -, hκ⟩ := addHaar_eq_smul ((volU n v).map (skewCongruenceEquiv c)) (volU n v)
  change (volU n v).map (skewCongruenceAction c) = κ • volU n v at hκ
  have hP : (((volU n v).prod (volU n v)).map (phS u hu)).IsAddHaarMeasure := (phS u hu).isAddHaarMeasure_map _
  set P := ((volU n v).prod (volU n v)).map (phS u hu)
  have hph : Continuous (phS (n := n) u hu) := map_continuous _
  have hL : Continuous (fun M => matrixRightMulLocal (star c).val (matrixLeftMulLocal c.val M)) := (matrixRightMulLocal_cont _).comp (matrixLeftMulLocal_cont _)
  have h1 := haar_map_matrixLeftMulLocal_rightMulLocal P c (star c)
  have h2 : P.map (fun M => matrixRightMulLocal (star c).val (matrixLeftMulLocal c.val M)) = ((κ : ℝ≥0∞) * κ) • P := by
    rw [Measure.map_map hL.measurable hph.measurable,
      show (fun M => matrixRightMulLocal (star c).val (matrixLeftMulLocal c.val M)) ∘ phS u hu = phS u hu ∘ Prod.map (skewCongruenceAction c) (skewCongruenceAction c) from
        funext fun S => skewPairToMatrix_skewCongruenceAction u hu c S,
      ← Measure.map_map hph.measurable ((continuous_skewCongruenceAction c).prodMap (continuous_skewCongruenceAction c)).measurable,
      ← Measure.map_prod_map _ _ (continuous_skewCongruenceAction c).measurable (continuous_skewCongruenceAction c).measurable, hκ, Measure.prod_smul_left,
      Measure.prod_smul_right, Measure.map_smul _ hph.measurable.aemeasurable,
      Measure.map_smul _ hph.measurable.aemeasurable, smul_smul]
    rfl
  rw [absDet_star, h2] at h1
  let B : Set (SemilocalMatrixSpace n v) := Set.univ.pi fun _ => {x | ‖x‖ ≤ 1}
  have B0 : P B ≠ 0 := IsOpen.measure_ne_zero P (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_semilocalCompletion_closedBall one_pos)
    ⟨0, by simp [B]⟩
  have B1 : P B ≠ ⊤ := (IsCompact.measure_lt_top (isCompact_univ_pi fun _ => isCompact_semilocalCompletion_closedBall 1)).ne
  have e := congrArg (fun m : Measure (SemilocalMatrixSpace n v) => m B) h1
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def] at e
  have e2 := (ENNReal.mul_left_inj B0 B1).1 e
  rw [hκ]
  congr 1
  have hc : 0 < abA c ^ n := pow_pos (absDet_pos₃ c) n
  rw [ENNReal.ofReal_inv_of_pos (mul_pos hc hc), ENNReal.ofReal_mul hc.le,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal.eq_1] at e2
  have e3 : κ * κ = (abA c ^ n)⁻¹.toNNReal * (abA c ^ n)⁻¹.toNNReal := by exact_mod_cast e2
  exact (sq_eq_sq₀ (by positivity) (by positivity)).1 (by rw [sq, sq]; exact e3)
omit hu in
theorem cL_one' {w u : Pl E} (h : cP w = u) : cL h 1 = 1 := map_one _
omit hu in
theorem cL_neg_one {w u : Pl E} (h : cP w = u) : cL h (-1) = -1 := by rw [map_neg, map_one]
omit hu in
theorem skew_unit {ψ : Psi v} (h : IsUnramifiedAdditiveDatum ψ) : ∃ u : (SemilocalCompletion v)ˣ, star (u : SemilocalCompletion v) = -u := by
  classical
  by_cases hs : Split v
  · let x : SemilocalCompletion v := mkA fun w => if w = chosenPlaceAbove₂ v then 1 else -1
    have hx : ∀ w, evO w x ≠ 0 := fun w => by simp only [x, semilocalEval_mk]; split_ifs <;> simp
    refine ⟨(semilocalCompletion_isUnit_iff.2 hx).unit, localAlgebra_ext fun w => ?_⟩
    simp only [IsUnit.unit_spec, semilocalEval_star, map_neg, x, semilocalEval_mk]
    have h1 := (split_iff' (chosenPlaceAbove₂ v)).1 hs
    rcases placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with rfl | rfl
    · simp [h1]; exact cL_neg_one _
    · have h2 : cO (chosenPlaceAbove₂ v) ≠ chosenPlaceAbove₂ v := h1
      simp [h2]; exact (cL_one' _).trans (neg_neg 1).symm
  · obtain ⟨x, -, hx⟩ := h.unr
    have hy : ∀ w, evO w (star x - x) ≠ 0 := fun w =>
      norm_ne_zero_iff.1 (by rw [hx w ((not_split_iff w).1 hs)]; exact one_ne_zero)
    exact ⟨(semilocalCompletion_isUnit_iff.2 hy).unit, by simp⟩
include hu in
theorem haar_map_skewCongruenceAction (μ : Measure (Skew n (SemilocalCompletion v))) [μ.IsAddHaarMeasure] (c : LocalSiegelLevi n v) :
    μ.map (skewCongruenceAction c) = ENNReal.ofReal (abA c ^ n)⁻¹ • μ := by
  obtain ⟨κ, -, rfl⟩ := addHaar_eq_smul μ (volU n v)
  rw [Measure.map_smul _ (continuous_skewCongruenceAction c).measurable.aemeasurable, skewVolume_map_skewCongruenceAction u hu, smul_comm]
include hu in
theorem integral_skewCongruenceAction (c : LocalSiegelLevi n v) (F : Skew n (SemilocalCompletion v) → ℂ) :
    ∫ b, F (skewCongruenceAction c b) ∂volU n v = (abA c ^ n)⁻¹ * ∫ b, F b ∂volU n v :=
  integral_of_map (skewCongruenceEquiv c).toHomeomorph (inv_pos.2 (pow_pos (absDet_pos₃ c) n)).le (skewVolume_map_skewCongruenceAction u hu c) F
include hu in
theorem lintegral_skewCongruenceAction (c : LocalSiegelLevi n v) (F : Skew n (SemilocalCompletion v) → ℝ≥0∞) :
    ∫⁻ b, F (skewCongruenceAction c b) ∂volU n v = ENNReal.ofReal (abA c ^ n)⁻¹ * ∫⁻ b, F b ∂volU n v :=
  lintegral_of_map (skewCongruenceEquiv c).toHomeomorph (skewVolume_map_skewCongruenceAction u hu c) F
include hu in
theorem integrable_skewCongruenceAction_iff (c : LocalSiegelLevi n v) {F : Skew n (SemilocalCompletion v) → ℂ} :
    Integrable (fun b => F (skewCongruenceAction c b)) (volU n v) ↔ Integrable F (volU n v) := by
  have e := (skewCongruenceEquiv c).toHomeomorph.measurableEmbedding.integrable_map_iff (g := F) (μ := volU n v)
  change Integrable F ((volU n v).map (skewCongruenceAction c)) ↔ _ at e
  rw [skewVolume_map_skewCongruenceAction u hu, integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos (absDet_pos₃ c) n))).ne'
    ENNReal.ofReal_ne_top] at e
  exact e.symm
def vectorPlaceComponentsEquiv : (Fin n → SemilocalCompletion v) ≃ₜ+ ∀ w : Ov v, Fin n → Fv E w.1 where
  toFun x w i := evO w (x i)
  invFun Z i := mkA fun w => Z w i
  left_inv x := rfl
  right_inv Z := rfl
  map_add' x y := by funext w i; simp
  continuous_toFun := continuous_pi fun w => continuous_pi fun i => (continuous_semilocalEval w).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => continuous_semilocalCompletion_of_eval fun w => by
    simp only [semilocalEval_mk]; exact (continuous_apply i).comp (continuous_apply w)
omit hu in
theorem vectorPlaceComponentsEquiv_apply (x : Fin n → SemilocalCompletion v) (w i) : vectorPlaceComponentsEquiv x w i = evO w (x i) := rfl
omit hu in
theorem vectorPlaceComponentsEquiv_symm_apply (Z : ∀ w : Ov v, Fin n → Fv E w.1) (i) : vectorPlaceComponentsEquiv.symm Z i = mkA fun w => Z w i := rfl
omit hu in
theorem haar_map_semilocal_vecMul (μ : Measure (Fin n → SemilocalCompletion v)) [μ.IsAddHaarMeasure] (a : LocalSiegelLevi n v) :
    μ.map (· ᵥ* a.val) = ENNReal.ofReal (abA a)⁻¹ • μ := by
  let ν : Measure (∀ w : Ov v, Fin n → Fv E w.1) := Measure.pi fun w => Measure.pi fun _ : Fin n => localFieldHaar w.1
  have hS : Continuous (⇑(vectorPlaceComponentsEquiv (n := n) (v := v)).symm) := map_continuous _
  have : (ν.map vectorPlaceComponentsEquiv.symm).IsAddHaarMeasure := vectorPlaceComponentsEquiv.symm.isAddHaarMeasure_map _
  obtain ⟨κ, -, rfl⟩ := addHaar_eq_smul μ (ν.map vectorPlaceComponentsEquiv.symm)
  have hL : Continuous (· ᵥ* a.val : (Fin n → SemilocalCompletion v) → _) := continuous_id.matrix_vecMul continuous_const
  rw [Measure.map_smul _ hL.measurable.aemeasurable, smul_comm]
  congr 1
  let LZ : (∀ w : Ov v, Fin n → Fv E w.1) → _ := fun Z w => Z w ᵥ* (gw w a).val
  have hLZ : Continuous LZ := continuous_pi fun w => (continuous_apply w).matrix_vecMul continuous_const
  have e : (· ᵥ* a.val) ∘ vectorPlaceComponentsEquiv.symm = vectorPlaceComponentsEquiv.symm ∘ LZ := funext fun Z => by
    apply vectorPlaceComponentsEquiv.injective; funext w i
    simp [vectorPlaceComponentsEquiv_apply, vectorPlaceComponentsEquiv_symm_apply, LZ, vecMul, dotProduct, _root_.map_sum, map_mul, placeComponent_val_apply]
  have hp := measure_pi_map_eq_prod_smul (fun w : Ov v => Measure.pi fun _ : Fin n => localFieldHaar w.1)
    (fun w Z => Z ᵥ* (gw w a).val) (fun w => (continuous_id.matrix_vecMul continuous_const).measurable)
    (fun w => (Real.toNNReal ‖(gw w a).val.det‖)⁻¹) fun w => by
      rw [vec_map_vecMul, ENNReal.ofReal.eq_1, Real.toNNReal_inv]; rfl
  rw [Measure.map_map hL.measurable hS.measurable, e, ← Measure.map_map hS.measurable hLZ.measurable]
  change (ν.map LZ).map _ = _
  rw [hp, Measure.map_smul _ hS.measurable.aemeasurable, ENNReal.ofReal.eq_1, Real.toNNReal_inv, Finset.prod_inv_distrib,
    ← Real.toNNReal_prod_of_nonneg fun w _ => norm_nonneg _]
  simp only [placeComponent_det, abA]
  rw [ENNReal.smul_def]
end UnitaryLift.Rat
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Rat
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def Bd {ι κ : Type} (r : ℝ) (X : Matrix ι κ (SemilocalCompletion v)) : Prop := ∀ i j, ‖X i j‖ ≤ r
section bd
variable {ι κ μ : Type}
theorem Bd.mul [Fintype κ] {a b : ℝ} {X : Matrix ι κ (SemilocalCompletion v)} {Y : Matrix κ μ (SemilocalCompletion v)} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : Bd a X) (hY : Bd b Y) : Bd (a * b) (X * Y) := norm_semilocal_matrix_mul_apply_le ha hb hX hY
theorem Bd.add {r : ℝ} {X Y : Matrix ι κ (SemilocalCompletion v)} (hX : Bd r X) (hY : Bd r Y) : Bd r (X + Y) :=
  fun i j => localAlgebra_norm_add_le (hX i j) (hY i j)
theorem Bd.neg {r : ℝ} {X : Matrix ι κ (SemilocalCompletion v)} (hX : Bd r X) : Bd r (-X) := fun i j => by simpa using hX i j
theorem Bd.sub {r : ℝ} {X Y : Matrix ι κ (SemilocalCompletion v)} (hX : Bd r X) (hY : Bd r Y) : Bd r (X - Y) := by
  rw [sub_eq_add_neg]; exact hX.add hY.neg
theorem Bd.mono {r s : ℝ} {X : Matrix ι κ (SemilocalCompletion v)} (hX : Bd r X) (h : r ≤ s) : Bd s X := fun i j => (hX i j).trans h
theorem Bd_zero {r : ℝ} (hr : 0 ≤ r) : Bd r (0 : Matrix ι κ (SemilocalCompletion v)) := fun i j => by simpa using hr
theorem Bd_one [Fintype ι] [DecidableEq ι] : Bd 1 (1 : Matrix ι ι (SemilocalCompletion v)) := one_int
theorem Bd.star {r : ℝ} {X : Matrix ι κ (SemilocalCompletion v)} (hX : Bd r X) : Bd r Xᴴ := fun i j => by
  rw [conjTranspose_apply, norm_star]; exact hX j i
theorem Bd.smul {r : ℝ} {c : SemilocalCompletion v} (hc : ‖c‖ ≤ 1) (hr : 0 ≤ r) {X : Matrix ι κ (SemilocalCompletion v)} (hX : Bd r X) : Bd r (c • X) :=
  fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (norm_mul_le _ _).trans (by nlinarith [hX i j, norm_nonneg c, norm_nonneg (X i j)])
theorem Bd.smul' {c : SemilocalCompletion v} {X : Matrix ι κ (SemilocalCompletion v)} (hX : Bd 1 X) : Bd ‖c‖ (c • X) :=
  fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hX i j))
end bd
theorem max_trick {ι : Type} [Finite ι] {f : ι → ℝ} {c ε : ℝ} (hc : 0 ≤ c) (hε : ε < 1)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ M, (∀ j, f j ≤ M) → ∀ i, f i ≤ max c (ε * M)) (i : ι) : f i ≤ c := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact isEmptyElim i
  | inr _ =>
  obtain ⟨i0, hi0⟩ := Finite.exists_max f
  have h1 := h (f i0) hi0 i0
  refine (hi0 i).trans ?_
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · nlinarith [hf i0]
theorem bd_fix {X Y Z : Matrix (Fin n) (Fin n) (SemilocalCompletion v)} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hY : Bd ε Y)
    (hZ : Bd ε Z) (e : X = Y + X * Z) : Bd ε X := fun i j => by
  refine max_trick (f := fun p : Fin n × Fin n => ‖X p.1 p.2‖) h0 h1 (fun _ => norm_nonneg _)
    (fun M hM p => ?_) (i, j)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (i, j))
  have hXZ := Bd.mul (X := X) hM0 h0 (fun a b => hM (a, b)) hZ p.1 p.2
  have ep := congrFun (congrFun e p.1) p.2
  calc ‖X p.1 p.2‖ = ‖Y p.1 p.2 + (X * Z) p.1 p.2‖ := by rw [ep]; rfl
    _ ≤ max ‖Y p.1 p.2‖ ‖(X * Z) p.1 p.2‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ max ε (ε * M) := max_le_max (hY _ _) (by linarith)
theorem isUnit_near {X : Matrix (Fin n) (Fin n) (SemilocalCompletion v)} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1)
    (h : Bd ε (X - 1)) : IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det, semilocalCompletion_isUnit_iff]
  intro w hw
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hw
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hw
  apply hx0; funext i
  have key := max_trick (f := fun i => ‖x i‖) le_rfl h1 (fun _ => norm_nonneg _) (fun M hM i => by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM i)
    have e : x i = -∑ j, evO w ((X - 1) i j) * x j := by
      have := congrFun hx i
      simp only [mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply] at this
      simp only [Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, this, one_apply, apply_ite (evO w),
        map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    show ‖x i‖ ≤ _
    rw [e, norm_neg]
    refine (norm_sum_le_of_le_local _ _ (mul_nonneg h0 hM0) fun j _ => ?_).trans (le_max_right _ _)
    rw [norm_mul]
    exact mul_le_mul ((norm_semilocalEval_le _ _).trans (h i j)) (hM j) (norm_nonneg _) h0) i
  exact norm_le_zero_iff.1 key
def εm (v : V E) (m : ℕ) : ℝ := (residueCardAbove v)⁻¹ ^ m
theorem εm_nonneg (m : ℕ) : 0 ≤ εm v m := pow_nonneg (inv_nonneg.2 (residueCardAbove_pos₂ v).le) m
theorem εm_pos (m : ℕ) : 0 < εm v m := pow_pos (inv_pos.2 (residueCardAbove_pos₂ v)) m
theorem εm_le_one (m : ℕ) : εm v m ≤ 1 := pow_le_one₀ (inv_nonneg.2 (residueCardAbove_pos₂ v).le) (inv_le_one_of_one_le₀ (one_lt_placeResidueCard v).le)
theorem εm_lt_one {m : ℕ} (hm : m ≠ 0) : εm v m < 1 :=
  pow_lt_one₀ (inv_nonneg.2 (residueCardAbove_pos₂ v).le) (inv_lt_one_of_one_lt₀ (one_lt_placeResidueCard v)) hm
theorem εm_anti {m m' : ℕ} (h : m ≤ m') : εm v m' ≤ εm v m :=
  pow_le_pow_of_le_one (inv_nonneg.2 (residueCardAbove_pos₂ v).le) (inv_le_one_of_one_le₀ (one_lt_placeResidueCard v).le) h
theorem εm_mul (m m' : ℕ) : εm v (m + m') = εm v m * εm v m' := pow_add _ _ _
section JG
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def SemilocalPrincipalCongruence (ι : Type) [Fintype ι] [DecidableEq ι] (v : V E) (m : ℕ) : Subgroup (GL ι (SemilocalCompletion v)) where
  carrier := {g | g ∈ SemilocalIntegralGL ι v ∧ Bd (εm v m) (g.val - 1)}
  one_mem' := ⟨one_mem _, by simpa using Bd_zero (εm_nonneg m)⟩
  mul_mem' := fun {g h} hg hh => ⟨mul_mem hg.1 hh.1, by
    have e : (g * h).val - 1 = (g.val - 1) * h.val + (h.val - 1) := by
      rw [Units.val_mul, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [e]
    exact ((hg.2.mul (εm_nonneg m) zero_le_one (mem_KA'.1 hh.1).1).mono (mul_one _).le).add hh.2⟩
  inv_mem' := fun {g} hg => ⟨inv_mem hg.1, by
    have e : (g⁻¹).val - 1 = -((g.val - 1) * (g⁻¹).val) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Units.mul_inv]; abel
    rw [e]
    exact ((hg.2.mul (εm_nonneg m) zero_le_one (mem_KA'.1 (inv_mem hg.1)).1).mono (mul_one _).le).neg⟩
theorem mem_semilocalPrincipalCongruence_iff {m : ℕ} {g : GL ι (SemilocalCompletion v)} : g ∈ SemilocalPrincipalCongruence ι v m ↔ g ∈ SemilocalIntegralGL ι v ∧ Bd (εm v m) (g.val - 1) := Iff.rfl
theorem JG_le_KA (m : ℕ) : SemilocalPrincipalCongruence ι v m ≤ SemilocalIntegralGL ι v := fun _ h => h.1
theorem JG_antitone {m m' : ℕ} (h : m ≤ m') : SemilocalPrincipalCongruence ι v m' ≤ SemilocalPrincipalCongruence ι v m := fun _ hg => ⟨hg.1, hg.2.mono (εm_anti h)⟩
theorem conj_mem_JG_of_mem_KA {m : ℕ} {k g : GL ι (SemilocalCompletion v)} (hk : k ∈ SemilocalIntegralGL ι v) (hg : g ∈ SemilocalPrincipalCongruence ι v m) : k * g * k⁻¹ ∈ SemilocalPrincipalCongruence ι v m := by
  refine ⟨mul_mem (mul_mem hk hg.1) (inv_mem hk), ?_⟩
  have e : (k * g * k⁻¹).val - 1 = k.val * (g.val - 1) * (k⁻¹).val := by
    rw [Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
  rw [e]
  have := (Bd.mul zero_le_one (εm_nonneg m) (mem_KA'.1 hk).1 hg.2).mul (mul_nonneg zero_le_one (εm_nonneg m))
    zero_le_one (mem_KA'.1 (inv_mem hk)).1
  rwa [one_mul, mul_one] at this
theorem isOpen_JG (m : ℕ) : IsOpen (SemilocalPrincipalCongruence ι v m : Set (GL ι (SemilocalCompletion v))) := by
  have : (SemilocalPrincipalCongruence ι v m : Set (GL ι (SemilocalCompletion v))) = (SemilocalIntegralGL ι v : Set _) ∩ (fun g : GL ι (SemilocalCompletion v) => g.val - 1) ⁻¹'
      {X | ∀ i j, ‖X i j‖ ≤ εm v m} := rfl
  rw [this]
  exact isOpen_semilocalIntegralGL.inter ((isOpen_semilocal_matrix_closedBall (εm_pos m)).preimage (Units.continuous_val.sub continuous_const))
theorem eq_one_of_forall_mem_JG {g : GL ι (SemilocalCompletion v)} (h : ∀ m, g ∈ SemilocalPrincipalCongruence ι v m) : g = 1 := by
  refine Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => norm_le_zero_iff.1 ?_))
  have ht : Tendsto (fun m : ℕ => εm v m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (residueCardAbove_pos₂ v).le) (inv_lt_one_of_one_lt₀ (one_lt_placeResidueCard v))
  exact ge_of_tendsto' ht fun m => by simpa using (h m).2 i j
end JG
theorem exists_sub_open {G : Type*} [Group G] [TopologicalSpace G] {K : Set G} (hK : IsCompact K)
    (J : ℕ → Subgroup G) (hJK : ∀ m, (J m : Set G) ⊆ K) (ho : ∀ m, IsOpen (J m : Set G))
    [ContinuousMul G] (hanti : Antitone J) (htriv : ∀ g, (∀ m, g ∈ J m) → g = 1)
    {U : Set G} (hU : IsOpen U) (h1 : (1 : G) ∈ U) : ∃ m, (J m : Set G) ⊆ U := by
  have hcov : K \ U ⊆ ⋃ m, ((J m : Set G)ᶜ) := fun x hx => by
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not, SetLike.mem_coe] at h
    exact hx.2 (htriv x h ▸ h1)
  obtain ⟨m, hm⟩ := (hK.diff hU).elim_directed_cover (fun m => (J m : Set G)ᶜ)
    (fun m => (Subgroup.isClosed_of_isOpen _ (ho m)).isOpen_compl) hcov
    (Monotone.directed_le fun a b hab => Set.compl_subset_compl.2 (hanti hab))
  exact ⟨m, fun x hx => by_contra fun hxU => hm ⟨hJK m hx, hxU⟩ hx⟩
end UnitaryLift.Rat
end
end
