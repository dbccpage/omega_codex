import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.UnfoldingFromIntegrability
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.TorusPushforward
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingMajorants
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory (ArchimedeanGL₃ IsSec adI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev RealOrComplexPlace (K : Type) [Field K] [NumberField K] := RP K ⊕ CP K
def dd (g : ArchimedeanGL₃ K n) : RealOrComplexPlace K → Fin n → ℝ
  | .inl w, a => LocalHarmonicAnalysis.Lr.dI (g.1 w) a
  | .inr w, a => LocalHarmonicAnalysis.Lr.dI (g.2 w) a
def rt (g : ArchimedeanGL₃ K n) (w : RealOrComplexPlace K) (a : Fin n) : ℝ :=
  (Fin.snoc (dd g w) 1 : Fin (n + 1) → ℝ) a.castSucc / (Fin.snoc (dd g w) 1 : Fin (n + 1) → ℝ) a.succ
def fA (A M : ℕ) (s : ℝ) (g : ArchimedeanGL₃ K n) : ℝ :=
  adI g ^ s * (∏ w, ∏ a, rt g w a ^ A * (1 + rt g w a) ^ M)⁻¹
def ArchimedeanMajorantIntegrable₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∃ (ν : Measure (ArchimedeanGL₃ K n)) (B : ℝ), IsSec ν ∧
  ∀ (A : ℕ) (s : ℝ), A + B ≤ s → ∃ M : ℕ, Continuous (fA A M s : ArchimedeanGL₃ K n → ℝ) ∧
    (∀ u, IsArchimedeanUnitriangular u → ∀ g : ArchimedeanGL₃ K n, fA A M s (u * g) = fA A M s g) ∧ Integrable (fun g : ArchimedeanGL₃ K n => (fA A M s g : ℂ)) ν
end UnitaryConverseTheorem.UnfoldingMajorants
end
end
section
open Matrix MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingMajorants.ArchimedeanIwasawaIntegral
open LocalHarmonicAnalysis.Lr (G MaximalCompactGL dI)
open SymplecticTransfer (UniT)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def E (y : Fin n → ℝ) (i : Fin (n + 1)) : ℝ := Real.exp (∑ b : Fin n, if i ≤ b.castSucc then y b else 0)
theorem E_pos (y : Fin n → ℝ) (i) : 0 < E y i := Real.exp_pos _
theorem E_last (y : Fin n → ℝ) : E y (Fin.last n) = 1 := by
  simp [E, Fin.last_le_iff, Fin.castSucc_ne_last]
theorem E_step (y : Fin n → ℝ) (a : Fin n) : E y a.castSucc = Real.exp (y a) * E y a.succ := by
  rw [E, E, ← Real.exp_add]
  congr 1
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · simp
  · intro b _ h
    have : a.castSucc ≤ b.castSucc ↔ a.succ ≤ b.castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      have : a.val ≠ b.val := fun e => h (Fin.ext e.symm)
      omega
    simp [this]
  · simp
theorem E_add (y z : Fin n → ℝ) (i) : E (y + z) i = E y i * E z i := by
  rw [E, E, E, ← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp
theorem E_zero (i : Fin (n + 1)) : E (0 : Fin n → ℝ) i = 1 := by simp [E]
def ee (y : Fin n → ℝ) (a : Fin n) : ℝ := E y a.castSucc
theorem expTorusCoordinate_pos (y : Fin n → ℝ) (a) : 0 < ee y a := E_pos _ _
theorem expTorusCoordinate_add (y z : Fin n → ℝ) (a) : ee (y + z) a = ee y a * ee z a := E_add _ _ _
theorem expTorusCoordinate_zero (a : Fin n) : ee (0 : Fin n → ℝ) a = 1 := E_zero _
theorem continuous_expTorusCoordinate (a : Fin n) : Continuous fun y : Fin n → ℝ => ee y a := by
  refine Real.continuous_exp.comp (continuous_finsetSum _ fun b _ => ?_)
  split_ifs
  · exact continuous_apply b
  · exact continuous_const
theorem snoc_expTorusCoordinate_one (y : Fin n → ℝ) : (Fin.snoc (ee y) 1 : Fin (n + 1) → ℝ) = E y := funext fun i =>
  Fin.lastCases (by simp [E_last]) (fun a => by simp [ee]) i
def rr (d : Fin n → ℝ) (a : Fin n) : ℝ :=
  (Fin.snoc d 1 : Fin (n + 1) → ℝ) a.castSucc / (Fin.snoc d 1 : Fin (n + 1) → ℝ) a.succ
theorem rr_ee_eq_exp (y : Fin n → ℝ) (a) : rr (ee y) a = Real.exp (y a) := by
  rw [rr, snoc_expTorusCoordinate_one, E_step, mul_div_assoc, div_self (E_pos _ _).ne', mul_one]
theorem rootRatio_expTorusCoordinate_mul (y d : Fin n → ℝ) (a) : rr (fun a => ee y a * d a) a = Real.exp (y a) * rr d a := by
  have e : (Fin.snoc (fun a => ee y a * d a) 1 : Fin (n + 1) → ℝ) = fun i => E y i * (Fin.snoc d 1 : Fin (n + 1) → ℝ) i :=
    funext fun i => Fin.lastCases (by simp [E_last]) (fun a => by simp [ee]) i
  rw [rr, rr, e]
  simp only
  rw [mul_div_mul_comm, E_step, mul_div_assoc, div_self (E_pos _ _).ne', mul_one]
theorem snoc_pos {d : Fin n → ℝ} (h : ∀ a, 0 < d a) (i) : 0 < (Fin.snoc d 1 : Fin (n + 1) → ℝ) i :=
  Fin.lastCases (by simp) (fun a => by simpa using h a) i
theorem rootRatio_pos {d : Fin n → ℝ} (h : ∀ a, 0 < d a) (a) : 0 < rr d a := div_pos (snoc_pos h _) (snoc_pos h _)
theorem eq_expTorusCoordinate_of_rootRatio {d y : Fin n → ℝ} (h : ∀ a, rr d a = Real.exp (y a)) : d = ee y := by
  have k : ∀ i, (Fin.snoc d 1 : Fin (n + 1) → ℝ) i = E y i := fun i => by
    refine Fin.reverseInduction (by simp [E_last]) (fun a ih => ?_) i
    have e := h a
    rw [rr, ih, div_eq_iff (E_pos _ _).ne'] at e
    rw [e, E_step]
  funext a
  simpa [ee] using k a.castSucc
def lg (d : Fin n → ℝ) (a : Fin n) : ℝ := Real.log (rr d a)
theorem expTorusCoordinate_logRootRatio {d : Fin n → ℝ} (h : ∀ a, 0 < d a) : ee (lg d) = d :=
  (eq_expTorusCoordinate_of_rootRatio fun a => by rw [lg, Real.exp_log (rootRatio_pos h a)]).symm
def tD (y : Fin n → ℝ) : G 𝕜 n :=
  ⟨diagonal fun a => ((ee y a : ℝ) : 𝕜), diagonal fun a => ((ee (-y) a : ℝ) : 𝕜),
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a
      rw [← RCLike.ofReal_mul, ← expTorusCoordinate_add]; simp [expTorusCoordinate_zero],
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a
      rw [← RCLike.ofReal_mul, ← expTorusCoordinate_add]; simp [expTorusCoordinate_zero]⟩
theorem val_positiveTorusElement (y : Fin n → ℝ) : (tD y : G 𝕜 n).val = diagonal fun a => ((ee y a : ℝ) : 𝕜) := rfl
theorem tD_add_eq_mul (y z : Fin n → ℝ) : (tD (y + z) : G 𝕜 n) = tD y * tD z := Units.ext (by
  rw [Units.val_mul, val_positiveTorusElement, val_positiveTorusElement, val_positiveTorusElement, diagonal_mul_diagonal]
  congr 1; funext a; rw [expTorusCoordinate_add]; simp)
theorem tD_zero_eq_one : (tD 0 : G 𝕜 n) = 1 := Units.ext (by
  rw [val_positiveTorusElement, Units.val_one, ← diagonal_one]; congr 1; funext a; simp [expTorusCoordinate_zero])
theorem tD_neg_eq_inv (y : Fin n → ℝ) : (tD (-y) : G 𝕜 n) = (tD y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← tD_add_eq_mul]; simp [tD_zero_eq_one])
theorem continuous_tD : Continuous (tD : (Fin n → ℝ) → G 𝕜 n) := by
  have c : Continuous fun y : Fin n → ℝ => (diagonal fun a => ((ee y a : ℝ) : 𝕜) : Matrix (Fin n) (Fin n) 𝕜) :=
    Continuous.matrix_diagonal (continuous_pi fun a => RCLike.continuous_ofReal.comp (continuous_expTorusCoordinate a))
  refine Units.continuous_iff.2 ⟨c, ?_⟩
  simp only [← tD_neg_eq_inv]
  exact c.comp continuous_neg
theorem blockTriangular_tD (y : Fin n → ℝ) : (tD y : G 𝕜 n).val.BlockTriangular id := blockTriangular_diagonal _
theorem dI_tD_mul (y : Fin n → ℝ) (g : G 𝕜 n) (a) : dI (tD y * g) a = ee y a * dI g a := by
  rw [LocalHarmonicAnalysis.Lr.F.dI_triangular_mul_eq LocalHarmonicAnalysis.Lr.ext (blockTriangular_tD y), val_positiveTorusElement, diagonal_apply_eq, RCLike.norm_ofReal, abs_of_pos (expTorusCoordinate_pos _ _)]
theorem uni_tri {u : G 𝕜 n} (h : UniT u) : u.val.BlockTriangular id := fun i j e => by
  have e' : j < i := e
  rw [h i j e'.le, one_apply_ne e'.ne']
theorem iwasawaDiagonal_unipotent_mul₃ {u : G 𝕜 n} (h : UniT u) (g : G 𝕜 n) : dI (u * g) = dI g := funext fun a => by
  rw [LocalHarmonicAnalysis.Lr.F.dI_triangular_mul_eq LocalHarmonicAnalysis.Lr.ext (uni_tri h), h a a le_rfl]; simp
theorem uni_conj {u : G 𝕜 n} (h : UniT u) (y : Fin n → ℝ) : UniT (tD y * u * tD (-y)) := fun i j e => by
  have e1 : (tD y * u * tD (-y) : G 𝕜 n).val i j = ((ee y i : ℝ) : 𝕜) * u.val i j * ((ee (-y) j : ℝ) : 𝕜) := by
    rw [Units.val_mul, Units.val_mul, val_positiveTorusElement, val_positiveTorusElement, mul_diagonal, diagonal_mul]
  rw [e1, h i j e]
  rcases eq_or_lt_of_le e with rfl | e
  · rw [one_apply_eq, mul_one, ← RCLike.ofReal_mul, ← expTorusCoordinate_add]; simp [expTorusCoordinate_zero]
  · rw [one_apply_ne (ne_of_gt e)]; simp
theorem iwasawa_decomposition_rclike (g : G 𝕜 n) : ∃ u : G 𝕜 n, UniT u ∧ ∃ k ∈ MaximalCompactGL 𝕜 n, g = u * tD (lg (dI g)) * k := by
  have hd := LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos (𝕜 := 𝕜) (n := n) g
  refine ⟨LocalHarmonicAnalysis.Lr.B.bP g * tD (-lg (dI g)), fun i j e => ?_, LocalHarmonicAnalysis.Lr.B.iwasawaCompactPart g, LocalHarmonicAnalysis.Lr.B.kP_mem_KK g, ?_⟩
  · rw [Units.val_mul, val_positiveTorusElement, mul_diagonal]
    rcases eq_or_lt_of_le e with rfl | e
    · rw [LocalHarmonicAnalysis.Lr.B.bP_diag_eq_dI, one_apply_eq, ← RCLike.ofReal_mul]
      have : dI g j = ee (lg (dI g)) j := (congrFun (expTorusCoordinate_logRootRatio hd) j).symm
      rw [this, ← expTorusCoordinate_add]; simp [expTorusCoordinate_zero]
    · rw [LocalHarmonicAnalysis.Lr.B.bP_blockTriangular g e, one_apply_ne (ne_of_gt e)]; simp
  · rw [tD_neg_eq_inv, inv_mul_cancel_right]; exact LocalHarmonicAnalysis.Lr.B.eq_bP_mul_kP g
theorem norm_det_positiveTorusElement (y : Fin n → ℝ) : ‖(tD y : G 𝕜 n).val.det‖ = Real.exp (∑ b, ((b.val : ℝ) + 1) * y b) := by
  rw [val_positiveTorusElement, det_diagonal, norm_prod]
  simp only [RCLike.norm_ofReal, abs_of_pos (expTorusCoordinate_pos _ _)]
  simp only [ee, E]
  rw [← Real.exp_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.castSucc_le_castSucc_iff]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.univ.filter fun a : Fin n => a ≤ b) = Finset.Iic b := by ext; simp
  rw [this, Fin.card_Iic]; push_cast; rfl
end UnitaryConverseTheorem.UnfoldingMajorants.ArchimedeanIwasawaIntegral
end
end
