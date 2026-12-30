import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.DifferentiationUnderIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Unfolding.SectionIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.LocalFactors.PairDiagonal
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwiners.TorusAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.LeviVectorFields

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_gain
open GeneralLinearForms.RankinSelbergDefinitions hiding IsSmoothVector₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.ArchimedeanBounds_res GeneralLinearForms.Proofs₂.CapelliProducts GeneralLinearForms.Proofs₂.ArchimedeanHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem lieDerivative_single_diagonal {G : GL (Fin n) 𝕜 → ℂ} (h : TyN ek G) {a b : Fin n} (hab : a < b) (c : 𝕜) (t : Fin n → 𝕜ˣ) :
    lie (J 𝕜 n) (single a b c) G (dg t) = (if a.val + 1 = b.val then 2 * Real.pi * I * dd 𝕜 * (RCLike.re ((t a * (t b)⁻¹).val * c) : ℝ) else 0) * G (dg t) := by
  have ev : ∀ (s : ℝ) i j, (dg t * ex (single a b c) s * (dg t)⁻¹).val i j = (if i = j then 1 else 0) + if a = i ∧ b = j then s * ((t a * (t b)⁻¹).val * c) else 0 := by
    intro s i j
    change ((diagonal fun i => (t i).val) * NormedSpace.exp ((s : 𝕜) • single a b c) * diagonal fun i => ((t i)⁻¹).val) i j = _
    rw [IntertwinerConvergentIntegral.exp_sq0 _ (by rw [Matrix.smul_single, Matrix.single_mul_single_of_ne _ _ _ _ hab.ne']), mul_diagonal, diagonal_mul,
      Matrix.add_apply, one_apply, Matrix.smul_single, single_apply, mul_add, add_mul]
    congr 1
    · split_ifs with e
      · subst e; simp
      · simp
    · split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e; rw [smul_eq_mul, Units.val_mul]; ring
      · simp
  have e : (fun s : ℝ => G (dg t * ex (single a b c) s)) = fun s : ℝ =>
      exp ((if a.val + 1 = b.val then 2 * Real.pi * I * dd 𝕜 * (RCLike.re ((t a * (t b)⁻¹).val * c) : ℝ) else 0) * s) * G (dg t) := by
    funext s
    have := h (dg t * ex (single a b c) s * (dg t)⁻¹) (dg t) fun i j hij => by
      rw [ev, if_neg (c := a = i ∧ b = j), add_zero]
      rintro ⟨rfl, rfl⟩; exact absurd hab (not_lt.2 hij)
    rw [inv_mul_cancel_right] at this
    rw [this]
    congr 1
    have e2 : SymmetricFunctions.sup 0 (dg t * ex (single a b c) s * (dg t)⁻¹) = if a.val + 1 = b.val then s * ((t a * (t b)⁻¹).val * c) else 0 := by
      unfold SymmetricFunctions.sup
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp [ev, hab.ne]
      · intro j _ hj
        split_ifs with e
        · rw [ev, if_neg (by rintro rfl; omega), if_neg (fun e => hj e.2.symm), add_zero]
        · rfl
      · simp
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with e
        · rw [ev, if_neg (by rintro rfl; omega), if_neg (fun e => hi e.1.symm), add_zero]
        · rfl
      · simp
    rw [e2, ek]
    split_ifs
    · rw [RCLike.re_ofReal_mul]; push_cast; ring_nf
    · simp
  change deriv (fun s : ℝ => G (dg t * ex (single a b c) s)) 0 = _
  rw [e]
  generalize (if a.val + 1 = b.val then 2 * Real.pi * I * dd 𝕜 * (RCLike.re ((t a * (t b)⁻¹).val * c) : ℝ) else 0 : ℂ) = K
  have := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul K).cexp.mul_const (G (dg t))).deriv
  simpa using this

theorem norm_elementaryDerivative_diagonal {G : GL (Fin n) 𝕜 → ℂ} (h : TyN ek G) {a b : Fin n} (hab : a < b) (t : Fin n → 𝕜ˣ) :
    ‖elementaryLieDerivative (J 𝕜 n) a b G (dg t)‖ = (if a.val + 1 = b.val then 2 * Real.pi * ‖(t a * (t b)⁻¹).val‖ else 0) * ‖G (dg t)‖ := by
  have e : elementaryLieDerivative (J 𝕜 n) a b G (dg t) = (if a.val + 1 = b.val then 2 * Real.pi * I * cc (t a * (t b)⁻¹).val else 0) * G (dg t) := by
    rw [elementaryLieDerivative, lieDerivative_single_diagonal h hab, lieDerivative_single_diagonal h hab]
    change _ / (dd 𝕜 : ℂ) = _
    rw [div_eq_iff realDegree_ne_zero]
    split_ifs
    · rw [mul_one, mul_comm _ (RCLike.I : 𝕜), RCLike.I_mul_re, cc]; push_cast; ring
    · simp
  rw [e, norm_mul]
  split_ifs
  · rw [norm_mul, ((RealOrComplexCharacters.main 𝕜).1 _ 0).2.2]
    simp [abs_of_pos Real.pi_pos]
  · simp

theorem tyN_wd {G : GL (Fin n) 𝕜 → ℂ} (h : TyN ek G) (L : List (Fin n × Fin n)) : TyN ek (AdaptedFunctions.wd L G) := by
  induction L with
  | nil => exact h
  | cons p L ih => exact tyN_dE ih _ _

theorem norm_dE_up_dg_eq {G : GL (Fin (m + 1)) 𝕜 → ℂ} (h : TyN ek G) (κ : Fin m) {a b : Fin (m + 1)} (ha : a.val ≤ κ.val) (hb : κ.val < b.val) (t : Fin m → 𝕜ˣ) :
    ‖elementaryLieDerivative (J 𝕜 (m + 1)) a b G (up m.le_succ (dg t))‖ = (if a.val + 1 = b.val then 2 * Real.pi * ‖(rt t κ).val‖ else 0) * ‖G (up m.le_succ (dg t))‖ := by
  rw [RankinSelbergPairLocalFactors.blockEmbedding_diagonal_eq_diagonal_pad, norm_elementaryDerivative_diagonal h (show a < b by rw [Fin.lt_def]; omega)]
  congr 1
  refine if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl
  obtain rfl : a = κ.castSucc := Fin.ext (by simp; omega)
  obtain rfl : b = κ.succ := Fin.ext (by simp at e ⊢; omega)
  simp [rt]

theorem rep_le {G : GL (Fin (m + 1)) 𝕜 → ℂ} (h : TyN ek G) (i : Fin m) (t : Fin m → 𝕜ˣ) (L : List (Fin (m + 1) × Fin (m + 1))) (N : ℕ) :
    ‖AdaptedFunctions.wd L G (up m.le_succ (dg t))‖ * ‖(rt t i).val‖ ^ N ≤ ‖AdaptedFunctions.wd (List.replicate N (i.castSucc, i.succ) ++ L) G (up m.le_succ (dg t))‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    change _ ≤ ‖elementaryLieDerivative _ i.castSucc i.succ (AdaptedFunctions.wd (List.replicate N (i.castSucc, i.succ) ++ L) G) _‖
    rw [norm_dE_up_dg_eq (tyN_wd h _) i (by simp) (by simp), if_pos (by simp), pow_succ, ← mul_assoc, mul_comm]
    refine mul_le_mul (le_mul_of_one_le_left (norm_nonneg _) ?_) ih (by positivity) (by positivity)
    linarith [Real.pi_gt_three]

theorem whittakerType_comp_blockEmbed {G : GL (Fin (m + 1)) 𝕜 → ℂ} (h : TyN ek G) : TyN ek fun x => G (up m.le_succ x) := by
  intro y g hy
  simp only [map_mul]
  rw [h _ _ fun a b hab => ?_, UnfoldingIntegrabilityBound.sup_up]
  rw [ColumnsBlocksConjugation.up_apply]
  split_ifs with e1 e2 e3
  · subst e2; rw [hy _ _ le_rfl, if_pos rfl]
  · rw [hy _ _ hab, if_neg fun e => e2 (Fin.ext (Fin.mk.inj e))]
  · rfl
  · rfl

theorem cont_up : Continuous (up (R := 𝕜) m.le_succ) := by
  unfold up
  apply Continuous.units_map
  show Continuous fun g : Matrix (Fin m) (Fin m) 𝕜 => (1 + inc 𝕜 (m + 1) m * (g - 1) * (inc 𝕜 (m + 1) m)ᵀ : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)
  fun_prop

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_gain
