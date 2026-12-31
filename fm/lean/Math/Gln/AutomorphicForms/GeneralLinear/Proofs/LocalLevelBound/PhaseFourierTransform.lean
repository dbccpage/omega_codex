import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.CharactersOnBoxes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PhaseFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.LocalFourierIndicator (orth nle um norm_add_le_iff_of_norm_le)
open GeneralLinearForms.Proofs₂.FourierFinitePlace (pr matrixPairing_add matrixPairing_sub_right matrixPairing_single vol_pos tp fb_eq chi_neg)
open GeneralLinearForms.Proofs₂.UnipotentMeanFiniteSum (norm_psi)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded uniformlyLocallyConstant_of_aux isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

def cc (t δ : v.adicCompletion k) (b : Fin (m + 1)) : v.adicCompletion k := if b = Fin.last m then δ / t else δ
def E1 : Mx (m + 1) (v.adicCompletion k) := fun a b => if a = Fin.last m ∧ b = Fin.last m then 1 else 0
def rI (t : v.adicCompletion k) (a _b : Fin (m + 1)) : ℝ := if a = Fin.last m then ‖t‖ else 1

theorem E1_le (a b : Fin (m + 1)) : ‖(E1 a b : v.adicCompletion k)‖ ≤ 1 := by
  unfold E1; split_ifs <;> simp

theorem pr_E1_eq_last_last (x : Mx (m + 1) (v.adicCompletion k)) : pr x E1 = x (Fin.last m) (Fin.last m) := by
  unfold pr E1
  rw [Finset.sum_eq_single (Fin.last m) (fun a _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (Fin.last m) (fun a _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

theorem phaseFunction_eq (t δ : v.adicCompletion k) : TruncatedCornerCharacter (m := m) v t ‖δ‖ = fun y => if InMatrixBox 0 (fun _ b => ‖cc t δ b‖) y then psi (ev v (y (Fin.last m) (Fin.last m))) else 0 := by
  funext y
  have e : (∀ a b, ‖y a b‖ ≤ if b = Fin.last m then ‖δ‖ / ‖t‖ else ‖δ‖) ↔ InMatrixBox 0 (fun _ b => ‖cc t δ b‖) y := by
    rw [bx0]
    refine forall_congr' fun a => forall_congr' fun b => ?_
    unfold cc
    split_ifs <;> simp [norm_div]
  unfold TruncatedCornerCharacter
  simp only [e]

theorem norm_le_one_and_Row_iff_Bx (Bs : AdeleComponentProperties k) {t : v.adicCompletion k} (ht1 : ‖t‖ < 1) (y : Mx (m + 1) (v.adicCompletion k)) : (‖y‖ ≤ 1 ∧ Row v t y) ↔ InMatrixBox E1 (rI t) y := by
  constructor
  · rintro ⟨h1, h2⟩ a b
    by_cases ha : a = Fin.last m
    · subst ha
      simpa [E1, rI] using h2 b
    · simpa [E1, rI, ha] using (nle y zero_le_one).1 h1 a b
  · intro h
    refine ⟨(nle y zero_le_one).2 fun a b => ?_, fun b => by simpa [E1, rI] using h (Fin.last m) b⟩
    have h1 : ‖y a b - E1 a b‖ ≤ 1 := (h a b).trans (by unfold rI; split_ifs; exacts [ht1.le, le_rfl])
    simpa using norm_add_le_of_le₈ Bs h1 (E1_le a b)

theorem IR_eq_of_norm_lt_one (Bs : AdeleComponentProperties k) {t : v.adicCompletion k} (ht1 : ‖t‖ < 1) : IR (m := m) v t = fun y => if InMatrixBox E1 (rI t) y then 1 else 0 := by
  funext y
  unfold IR
  simp only [norm_le_one_and_Row_iff_Bx Bs ht1]

theorem ent {t δ : v.adicCompletion k} (ht : t ≠ 0) (hδ : δ ≠ 0) (y : Mx (m + 1) (v.adicCompletion k)) (a b : Fin (m + 1)) :
    ‖cc t δ b * (tp y - E1 : Mx (m + 1) (v.adicCompletion k)) a b‖ ≤ ‖δ‖ ↔ ‖y b a - E1 b a‖ ≤ rI t b a := by
  have tp' := norm_pos_iff.2 ht
  have dp := norm_pos_iff.2 hδ
  have e : (tp y - E1 : Mx (m + 1) (v.adicCompletion k)) a b = y b a - E1 b a := by
    simp only [Pi.sub_apply, tp, E1, and_comm]
  rw [e, norm_mul]
  unfold cc rI
  split_ifs
  · rw [norm_div, div_mul_eq_mul_div, div_le_iff₀ tp', mul_le_mul_iff_right₀ dp]
  · rw [mul_le_iff_le_one_right dp]

theorem cc_lo {t : v.adicCompletion k} (ht : t ≠ 0) (ht1 : ‖t‖ < 1) (δ : v.adicCompletion k) (b : Fin (m + 1)) : ‖δ‖ ≤ ‖cc t δ b‖ := by
  unfold cc
  split_ifs
  · rw [norm_div, le_div_iff₀ (norm_pos_iff.2 ht)]
    exact mul_le_of_le_one_right (norm_nonneg _) ht1.le
  · exact le_rfl
theorem cc_hi {t : v.adicCompletion k} (ht : t ≠ 0) (ht1 : ‖t‖ < 1) (δ : v.adicCompletion k) (b : Fin (m + 1)) : ‖cc t δ b‖ ≤ ‖δ‖ / ‖t‖ := by
  unfold cc
  split_ifs
  · rw [norm_div]
  · rw [le_div_iff₀ (norm_pos_iff.2 ht)]
    exact mul_le_of_le_one_right (norm_nonneg _) ht1.le
theorem cc_prod (t δ : v.adicCompletion k) : ∏ b : Fin (m + 1), cc t δ b = δ ^ (m + 1) / t := by
  rw [Fin.prod_univ_castSucc]
  simp only [cc, Fin.castSucc_ne_last, if_false, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_succ]; ring

theorem fourier_phaseFunction (Bs : AdeleComponentProperties k) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {t δ : v.adicCompletion k}
    (h : Chr (fun x : v.adicCompletion k => psi (ev v x)) ‖δ‖) (ht : t ≠ 0) (ht1 : ‖t‖ < 1) :
    ConjTransposeFourierTransform v μ (TruncatedCornerCharacter (m := m) v t ‖δ‖) = fun x => (((muM μ (m + 1) (m + 1)).real {x | InMatrixBox 0 (fun _ b => ‖cc t δ b‖) x} : ℝ) : ℂ) * IR v t x := by
  have hδ : δ ≠ 0 := norm_pos_iff.1 h.pos
  funext y
  rw [fb_eq, IR_eq_of_norm_lt_one Bs ht1]
  have e : ∀ x : Mx (m + 1) (v.adicCompletion k), conj (TruncatedCornerCharacter (m := m) v t ‖δ‖ x) * psi (ev v (pr x (tp y))) =
      (if InMatrixBox 0 (fun _ b => ‖cc t δ b‖) x then (1 : ℂ) else 0) * (fun s : v.adicCompletion k => psi (ev v s)) (pr x (tp y - E1)) := by
    intro x
    rw [phaseFunction_eq]
    by_cases hx : InMatrixBox 0 (fun _ b => ‖cc t δ b‖) x
    · simp only [hx, if_true, one_mul]
      rw [matrixPairing_sub_right, pr_E1_eq_last_last, sub_eq_add_neg, h.add, ← chi_neg h (fun s => norm_psi _), mul_comm]
    · simp [hx]
  simp only [e]
  rw [integral_character_on_matrixBox Bs μ h, crit Bs h]
  have e2 : (∀ a b, ‖cc t δ b * (tp y - E1 : Mx (m + 1) (v.adicCompletion k)) a b‖ ≤ ‖δ‖) ↔ InMatrixBox E1 (rI t) y :=
    ⟨fun H a b => (ent ht hδ y b a).1 (H b a), fun H a b => (ent ht hδ y a b).2 (H b a)⟩
  simp only [e2]
  split_ifs <;> simp

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalLevelBound.LevelTestFunctionTransforms := by
  intro hb _ lcF _ _ k _ _ v μ _ m t δ h ht ht1
  have Bs := hb k
  have pp : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have tp' := norm_pos_iff.2 ht
  have um : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((Bs.nrm v x).2.2 y).2
  refine ⟨?_, ?_, ⟨_, ?_, fourier_phaseFunction Bs μ h ht ht1⟩, fun e he => ?_⟩
  · rw [IR_eq_of_norm_lt_one Bs ht1]
    refine isLocallyConstant_and_hasCompactSupport_of_ul (ulB Bs E1 (rI t) (ε := ‖t‖) (R := 2) tp' (fun a b => ?_) zero_le_two (fun a b => ?_) (fun _ => 1) fun _ _ _ => rfl)
    · unfold rI; split_ifs; exacts [le_rfl, ht1.le]
    · have : rI t a b ≤ 1 := by unfold rI; split_ifs; exacts [ht1.le, le_rfl]
      linarith [E1_le (v := v) a b]
  · rw [phaseFunction_eq]
    refine isLocallyConstant_and_hasCompactSupport_of_ul (ulB Bs 0 _ (ε := ‖δ‖) (R := ‖δ‖ / ‖t‖) h.pos (fun a b => cc_lo ht ht1 δ b) (div_nonneg h.pos.le tp'.le) (fun a b => ?_) _ fun x x' hd => ?_)
    · simpa using cc_hi ht ht1 δ b
    · have e : x (Fin.last m) (Fin.last m) = x' (Fin.last m) (Fin.last m) + (x - x') (Fin.last m) (Fin.last m) := by simp
      rw [e]
      refine (h.add _ _).trans ?_
      rw [h.one _ (((nle (x - x') (norm_nonneg _)).1 le_rfl _ _).trans ((dist_eq_norm x x') ▸ hd).le), mul_one]
  · exact measureReal_matrixBox_pos μ _ h.pos (fun a b => cc_lo ht ht1 δ b) (div_nonneg h.pos.le tp'.le) fun a b => cc_hi ht ht1 δ b
  · funext x
    unfold restrictToDetValuation
    split_ifs with hv
    · rw [phaseFunction_eq]
      refine if_neg fun hB => ?_
      have d := norm_det_le_prod_column_bounds (of x) (fun b => ‖cc t δ b‖) (bx0.1 hB)
      rw [← norm_prod, cc_prod] at d
      have d2 := ((Bs.nrm v _).2.2 _).1.1 d
      rw [hv] at d2
      exact absurd he (not_lt.2 d2)
    · rfl

end GeneralLinearForms.Proofs₂.PhaseFourierTransform
