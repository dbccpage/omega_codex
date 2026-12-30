import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.Factorisation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetUnipotentColumnContinuity
open GeneralLinearForms.Proofs₂.ElementaryMatrixCommutation GeneralLinearForms.Proofs₂.CellUnipotentCoordinates GeneralLinearForms.Proofs₂.CellBlockDeterminant GeneralLinearForms.Proofs₂.CellBlockCoordinates GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

lemma unipotentColumn_mul_apply (x : Fin m → 𝕜) (η : GL (Fin (m + 1)) 𝕜) (i b : Fin (m + 1)) : (uc x * η).val i b = η.val i b + Fin.lastCases (motive := fun _ => 𝕜) 0 x i * η.val (Fin.last m) b := by
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [uc_val_apply, add_mul, Finset.sum_add_distrib]
  simp

lemma cellMatrix_apply_succ (x : Fin m → 𝕜) (η : GL (Fin (m + 1)) 𝕜) (a : Fin m) (b : Fin (m + 1)) : ((sg (m + 1))⁻¹ * uc x * η).val a.succ b = η.val a.castSucc b + x a * η.val (Fin.last m) b := by
  obtain ⟨-, -, -, -, -, hs3, -⟩ := firstRowUnipotentEntries_holds 𝕜 m
  have := hs3 ((sg (m + 1))⁻¹ * (uc x * η)) a b
  rw [mul_inv_cancel_left, unipotentColumn_mul_apply, Fin.lastCases_castSucc] at this
  rw [mul_assoc, ← this]

lemma cellMatrix_apply_zero (x : Fin m → 𝕜) (η : GL (Fin (m + 1)) 𝕜) (b : Fin (m + 1)) : ((sg (m + 1))⁻¹ * uc x * η).val 0 b = η.val (Fin.last m) b := by
  obtain ⟨-, -, -, -, -, -, hs4⟩ := firstRowUnipotentEntries_holds 𝕜 m
  have := hs4 ((sg (m + 1))⁻¹ * (uc x * η)) b
  rw [mul_inv_cancel_left, unipotentColumn_mul_apply, Fin.lastCases_last, zero_mul, add_zero] at this
  rw [mul_assoc, ← this]

theorem contGL {P : Type} [TopologicalSpace P] {k : ℕ} (f : P → GL (Fin k) 𝕜) (s : Set P) (h : ContinuousOn (fun p => (f p).val) s) : ContinuousOn f s := by
  have hdet : ContinuousOn (fun p => (f p).val.det) s := (Continuous.matrix_det continuous_id).comp_continuousOn h
  have hadj : ContinuousOn (fun p => (f p).val.adjugate) s := (Continuous.matrix_adjugate continuous_id).comp_continuousOn h
  have hinv : ContinuousOn (fun p => ((f p)⁻¹).val) s := by
    have e : (fun p => ((f p)⁻¹).val) = fun p => ((f p).val.det)⁻¹ • (f p).val.adjugate := by
      funext p
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
    rw [e]
    exact (hdet.inv₀ fun p _ => det_val_ne_zero₂ (f p)).smul hadj
  exact Units.isInducing_embedProduct.continuousOn_iff.mpr (h.prodMk (MulOpposite.continuous_op.comp_continuousOn hinv))

theorem cont_g : Continuous fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => (((sg (m + 1))⁻¹ * uc p.1 * p.2).val : Mx (m + 1) 𝕜) := by
  have hv : Continuous fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => (p.2.val : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) := Units.continuous_val.comp continuous_snd
  have hη : ∀ i j : Fin (m + 1), Continuous fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => p.2.val i j := fun i j => hv.matrix_elem i j
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun a => ?_) i
  · simp only [cellMatrix_apply_zero]; exact hη _ _
  · simp only [cellMatrix_apply_succ]; exact (hη _ _).add (((continuous_apply a).comp continuous_fst).mul (hη _ _))

theorem main : LastColumnCellSection → CellStableUnderSmallTranslation := by
  intro _ 𝕜 _ m S₀ hS₀
  haveI := FiniteDimensional.proper_rclike 𝕜 (Fin m → 𝕜)
  obtain ⟨C₀, hC₀⟩ := hS₀.isBounded.exists_norm_le
  set R₀ : ℝ := |C₀| with hR₀
  have hR₀0 : 0 ≤ R₀ := abs_nonneg _
  have hS₀b : ∀ y ∈ S₀, ‖y‖ ≤ R₀ := fun y hy => (hC₀ y hy).trans (le_abs_self _)
  set R₁ : ℝ := 2 * R₀ + 1 with hR₁
  set δ : ℝ := 1 / (2 * ((m : ℝ) + 1) * (R₁ + 1)) with hδ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hden : 0 < 2 * ((m : ℝ) + 1) * (R₁ + 1) := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδe : δ * (2 * ((m : ℝ) + 1) * (R₁ + 1)) = 1 := by rw [hδ]; exact one_div_mul_cancel hden.ne'
  have hδ1 : δ * (((m : ℝ) + 1) * (R₁ + 1)) = 1 / 2 := by linarith
  set G : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 → GL (Fin (m + 1)) 𝕜 := fun p => (sg (m + 1))⁻¹ * uc p.1 * p.2 with hG
  set U : Set (GL (Fin (m + 1)) 𝕜) := {η | ∀ a b, ‖(η.val - 1) a b‖ < δ} with hU
  have hlc : ∀ η ∈ U, ∀ b : Fin m, ‖η.val (Fin.last m) b.castSucc‖ < δ := fun η hη b => by
    have := hη (Fin.last m) b.castSucc
    rwa [Matrix.sub_apply, Matrix.one_apply, if_neg (Fin.castSucc_lt_last b).ne', sub_zero] at this
  have hcl : ∀ η ∈ U, ∀ a : Fin m, ‖η.val a.castSucc (Fin.last m)‖ < δ := fun η hη a => by
    have := hη a.castSucc (Fin.last m)
    rwa [Matrix.sub_apply, Matrix.one_apply, if_neg (Fin.castSucc_lt_last a).ne, sub_zero] at this
  have hcc : ∀ η ∈ U, ∀ a b : Fin m, ‖η.val a.castSucc b.castSucc - (1 : Matrix (Fin m) (Fin m) 𝕜) a b‖ < δ := fun η hη a b => by
    have := hη a.castSucc b.castSucc
    rw [Matrix.sub_apply, Matrix.one_apply] at this
    rw [Matrix.one_apply]
    simpa only [Fin.castSucc_inj] using this
  have hll : ∀ η ∈ U, ‖η.val (Fin.last m) (Fin.last m) - 1‖ < δ := fun η hη => by
    have := hη (Fin.last m) (Fin.last m)
    rwa [Matrix.sub_apply, Matrix.one_apply, if_pos rfl] at this
  have hcel : ∀ x ∈ Metric.closedBall (0 : Fin m → 𝕜) R₁, ∀ η ∈ U, (LowerLeftBlock₅ (G (x, η)).val).det ≠ 0 := by
    intro x hx η hη
    have hxn : ‖x‖ ≤ R₁ := by simpa using hx
    have e : LowerLeftBlock₅ (G (x, η)).val = 1 + of fun a b : Fin m => (η.val a.castSucc b.castSucc - (1 : Matrix (Fin m) (Fin m) 𝕜) a b) + x a * η.val (Fin.last m) b.castSucc := by
      ext a b
      show (G (x, η)).val a.succ b.castSucc = _
      rw [hG, cellMatrix_apply_succ, Matrix.add_apply, of_apply]; ring
    have hu := GeneralLinearForms.Proofs₂.FrechetLieDerivative.unit_of (of fun a b : Fin m => (η.val a.castSucc b.castSucc - (1 : Matrix (Fin m) (Fin m) 𝕜) a b) + x a * η.val (Fin.last m) b.castSucc) (δ * (R₁ + 1)) (by
      have : (m : ℝ) * (δ * (R₁ + 1)) ≤ δ * (((m : ℝ) + 1) * (R₁ + 1)) := by nlinarith [mul_nonneg hδ0.le (by positivity : (0 : ℝ) ≤ R₁ + 1)]
      linarith) (fun a b => by
      rw [of_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h1 := (hcc η hη a b).le
      have h2 : ‖x a‖ * ‖η.val (Fin.last m) b.castSucc‖ ≤ R₁ * δ := mul_le_mul ((norm_le_pi_norm x a).trans hxn) (hlc η hη b).le (norm_nonneg _) (by positivity)
      linarith)
    rw [e]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  refine ⟨U, Metric.closedBall 0 R₁, ?_, ?_, isCompact_closedBall _ _, fun x hx η hη => ?_, fun x hx η hη hc => ?_, ?_⟩
  · have : U = ⋂ a, ⋂ b, {η : GL (Fin (m + 1)) 𝕜 | ‖(η.val - 1) a b‖ < δ} := by ext η; simp [hU]
    rw [this]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_lt ?_ continuous_const
    exact ((Units.continuous_val.sub continuous_const).matrix_elem a b).norm
  · intro a b; simpa using hδ0
  · have h := hcel x hx η hη
    exact ⟨(cel_iff_det_Bk_ne_zero _).mpr h, by rw [cap_eq _ h]; exact ak_ne_zero_of_det_ne_zero _ (det_val_ne_zero₂ (G (x, η))) h⟩
  · obtain ⟨c1, c2⟩ := hc
    apply hx
    have h : (LowerLeftBlock₅ (G (x, η)).val).det ≠ 0 := (cel_iff_det_Bk_ne_zero _).mp c1
    set y := cxp ((sg (m + 1))⁻¹ * uc x * η) with hy
    have hyx : y = xk (G (x, η)).val := cellUnipotentCoordinate_eq _ h
    have hyn := hS₀b y c2
    have hsp := Bk_mulVec_xk_eq_ck (G (x, η)).val h
    rw [← hyx] at hsp
    set ul : 𝕜 := ∑ b : Fin m, η.val (Fin.last m) b.castSucc * y b - η.val (Fin.last m) (Fin.last m) with hul
    have hsumb : ∀ (cf : Fin m → 𝕜), (∀ b, ‖cf b‖ ≤ δ) → ‖∑ b, cf b * y b‖ ≤ m * (δ * R₀) := by
      intro cf hcf
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => δ * R₀) fun b _ => ?_).trans (by simp)
      rw [norm_mul]
      exact mul_le_mul (hcf b) ((norm_le_pi_norm y b).trans hyn) (norm_nonneg _) hδ0.le
    have hsmall : (m : ℝ) * (δ * R₀) + δ ≤ 1 / 2 := by
      have : (m : ℝ) * (δ * R₀) + δ ≤ δ * (((m : ℝ) + 1) * (R₁ + 1)) := by
        have h1 : 0 ≤ δ * R₀ := by positivity
        have h2 : 0 ≤ δ * (m : ℝ) := by positivity
        nlinarith
      linarith
    have hul1 : 1 / 2 ≤ ‖ul‖ := by
      have e : ul = -1 + (∑ b : Fin m, η.val (Fin.last m) b.castSucc * y b - (η.val (Fin.last m) (Fin.last m) - 1)) := by rw [hul]; ring
      have h1 : ‖∑ b : Fin m, η.val (Fin.last m) b.castSucc * y b - (η.val (Fin.last m) (Fin.last m) - 1)‖ ≤ 1 / 2 :=
        (norm_sub_le _ _).trans (by linarith [hsumb _ (fun b => (hlc η hη b).le), (hll η hη).le])
      have h2 : ‖(-1 : 𝕜)‖ - ‖∑ b : Fin m, η.val (Fin.last m) b.castSucc * y b - (η.val (Fin.last m) (Fin.last m) - 1)‖ ≤ ‖ul‖ := by
        rw [e]
        have := norm_sub_norm_le (-1 : 𝕜) (-(∑ b : Fin m, η.val (Fin.last m) b.castSucc * y b - (η.val (Fin.last m) (Fin.last m) - 1)))
        rwa [norm_neg (∑ b : Fin m, η.val (Fin.last m) b.castSucc * y b - (η.val (Fin.last m) (Fin.last m) - 1)), sub_neg_eq_add] at this
      rw [norm_neg, norm_one] at h2
      linarith
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have ha := congrFun hsp a
    have ha' : ∑ b : Fin m, (η.val a.castSucc b.castSucc + x a * η.val (Fin.last m) b.castSucc) * y b = η.val a.castSucc (Fin.last m) + x a * η.val (Fin.last m) (Fin.last m) := by
      have e1 : (LowerLeftBlock₅ (G (x, η)).val).mulVec y a = ∑ b : Fin m, (G (x, η)).val a.succ b.castSucc * y b := rfl
      have e2 : ck (G (x, η)).val a = (G (x, η)).val a.succ (Fin.last m) := rfl
      rw [e1, e2] at ha
      simp only [hG, cellMatrix_apply_succ] at ha
      exact ha
    have hkey : x a * ul = η.val a.castSucc (Fin.last m) - y a - ∑ b : Fin m, (η.val a.castSucc b.castSucc - (1 : Matrix (Fin m) (Fin m) 𝕜) a b) * y b := by
      have e3 : ∑ b : Fin m, (1 : Matrix (Fin m) (Fin m) 𝕜) a b * y b = y a := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
        · simp
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at ha' ⊢
      rw [e3, hul, mul_sub]
      linear_combination ha'
    have hrhs : ‖x a * ul‖ ≤ R₀ + 1 / 2 := by
      rw [hkey]
      refine (norm_sub_le _ _).trans ?_
      have h1 := norm_sub_le (η.val a.castSucc (Fin.last m)) (y a)
      have h2 := hsumb _ (fun b => (hcc η hη a b).le)
      have h3 := (norm_le_pi_norm y a).trans hyn
      linarith [(hcl η hη a).le]
    rw [norm_mul] at hrhs
    nlinarith [norm_nonneg (x a)]
  · have hmem : ∀ p ∈ Metric.closedBall (0 : Fin m → 𝕜) R₁ ×ˢ U, (LowerLeftBlock₅ (G p).val).det ≠ 0 := fun p hp => hcel p.1 hp.1 p.2 hp.2
    have k1 : ContinuousOn (fun p => lowerLeftBlock₆ (G p)) (Metric.closedBall (0 : Fin m → 𝕜) R₁ ×ˢ U) := by
      refine contGL _ _ ?_
      have hc : Continuous fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => LowerLeftBlock₅ (G p).val := by
        refine continuous_matrix fun a b => ?_
        exact (continuous_apply b.castSucc).comp ((continuous_apply a.succ).comp cont_g)
      exact hc.continuousOn.congr fun p hp => cellLeviPart_val _ (hmem p hp)
    have k2 : ContinuousOn (fun p => cxp (G p)) (Metric.closedBall (0 : Fin m → 𝕜) R₁ ×ˢ U) := by
      have hc : ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => xk (G p).val) (Metric.closedBall (0 : Fin m → 𝕜) R₁ ×ˢ U) := by
        intro p hp
        refine ContinuousAt.continuousWithinAt (continuousAt_pi.mpr fun b => ?_)
        exact ContinuousAt.comp (f := fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => ((G p).val : Mx (m + 1) 𝕜)) (contDiffAt_xk_of_det_ne_zero _ (hmem p hp) b).continuousAt cont_g.continuousAt
      exact hc.congr fun p hp => cellUnipotentCoordinate_eq _ (hmem p hp)
    have k3 : ContinuousOn (fun p => cap (G p)) (Metric.closedBall (0 : Fin m → 𝕜) R₁ ×ˢ U) := by
      have hc : ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => ak (G p).val) (Metric.closedBall (0 : Fin m → 𝕜) R₁ ×ˢ U) := by
        intro p hp
        refine ContinuousAt.continuousWithinAt ?_
        exact ContinuousAt.comp (f := fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => ((G p).val : Mx (m + 1) 𝕜)) (contDiffAt_ak_of_det_ne_zero _ (hmem p hp)).continuousAt cont_g.continuousAt
      exact hc.congr fun p hp => cap_eq _ (hmem p hp)
    exact k1.prodMk (k2.prodMk k3)

end GeneralLinearForms.Proofs₂.JacquetUnipotentColumnContinuity
