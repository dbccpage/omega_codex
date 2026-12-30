import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.CongruenceIndicator
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.CompactMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PhaseFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalFourierIndicator (orth nle um norm_add_le_iff_of_norm_le)
open GeneralLinearForms.Proofs₂.FourierFinitePlace (pr matrixPairing_add matrixPairing_single vol_pos)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded uniformlyLocallyConstant_of_aux isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem norm_add_le_of_le₈ (Bs : AdeleComponentProperties k) {x z : v.adicCompletion k} {r : ℝ} (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r) : ‖x + z‖ ≤ r :=
  (((Bs.nrm v x).2.2 z).2).trans (max_le hx hz)

def InMatrixBox (w : Mx n (v.adicCompletion k)) (r : Fin n → Fin n → ℝ) (x : Mx n (v.adicCompletion k)) : Prop := ∀ a b, ‖x a b - w a b‖ ≤ r a b

theorem inMatrixBox_add_iff (Bs : AdeleComponentProperties k) {w : Mx n (v.adicCompletion k)} {r : Fin n → Fin n → ℝ} {x z : Mx n (v.adicCompletion k)} (hz : ∀ a b, ‖z a b‖ ≤ r a b) :
    InMatrixBox w r (x + z) ↔ InMatrixBox w r x := by
  constructor
  · intro h a b
    have := norm_add_le_of_le₈ Bs (h a b) (by rw [norm_neg]; exact hz a b : ‖-(z a b)‖ ≤ r a b)
    convert this using 2
    simp only [Pi.add_apply]; ring
  · intro h a b
    have := norm_add_le_of_le₈ Bs (h a b) (hz a b)
    convert this using 2
    simp only [Pi.add_apply]; ring

theorem bx0 {r : Fin n → Fin n → ℝ} {x : Mx n (v.adicCompletion k)} : InMatrixBox 0 r x ↔ ∀ a b, ‖x a b‖ ≤ r a b := by
  simp [InMatrixBox]

theorem isClosed_inMatrixBox (w : Mx n (v.adicCompletion k)) (r : Fin n → Fin n → ℝ) : IsClosed {x | InMatrixBox w r x} := by
  simp only [InMatrixBox, Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le (by fun_prop) continuous_const

variable {χ : v.adicCompletion k → ℂ} {ρ : ℝ}

theorem integral_character_on_matrixBox (Bs : AdeleComponentProperties k) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (h : Chr χ ρ) (r : Fin n → Fin n → ℝ) (y : Mx n (v.adicCompletion k)) :
    ∫ x, (if InMatrixBox 0 r x then (1 : ℂ) else 0) * χ (pr x y) ∂muM μ n n = if ∀ x : Mx n (v.adicCompletion k), InMatrixBox 0 r x → χ (pr x y) = 1 then (((muM μ n n).real {x | InMatrixBox 0 r x} : ℝ) : ℂ) else 0 := by
  have i0 : (Measure.pi fun _ : Fin n => μ).IsAddLeftInvariant := inferInstance
  have i2 : (muM μ n n).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant (fun _ : Fin n => Measure.pi fun _ : Fin n => μ)
  split_ifs with hc
  · have e : (fun x : Mx n (v.adicCompletion k) => (if InMatrixBox 0 r x then (1 : ℂ) else 0) * χ (pr x y)) = {x | InMatrixBox 0 r x}.indicator (fun _ => (1 : ℂ)) := by
      funext x
      by_cases hx : InMatrixBox 0 r x
      · simp [hx, hc x hx, Set.indicator]
      · simp [hx, Set.indicator]
    rw [e, integral_indicator_const _ (isClosed_inMatrixBox _ _).measurableSet, Complex.real_smul, mul_one]
  · push Not at hc
    obtain ⟨z, hz, hne⟩ := hc
    refine orth _ _ z _ hne fun x => ?_
    rw [matrixPairing_add, h.add]
    simp only [inMatrixBox_add_iff Bs (bx0.1 hz)]
    ring

theorem crit (Bs : AdeleComponentProperties k) (h : Chr χ ρ) (c : Fin n → v.adicCompletion k) (z : Mx n (v.adicCompletion k)) :
    (∀ x : Mx n (v.adicCompletion k), InMatrixBox 0 (fun _ b => ‖c b‖) x → χ (pr x z) = 1) ↔ ∀ a b, ‖c b * z a b‖ ≤ ρ := by
  haveI : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((Bs.nrm v x).2.2 y).2
  constructor
  · intro hx
    by_contra hc
    push Not at hc
    obtain ⟨a, b, hab⟩ := hc
    obtain ⟨s, hs, hne⟩ := h.non _ hab
    refine hne ?_
    have := hx (Pi.single a (Pi.single b (c b * s))) (bx0.2 fun a' b' => ?_)
    · rw [matrixPairing_single] at this
      rwa [mul_right_comm]
    · by_cases ha : a' = a
      · subst ha
        by_cases hb : b' = b
        · subst hb
          simp only [Pi.single_eq_same, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) hs
        · simp [Pi.single_eq_of_ne hb]
      · simp [Pi.single_eq_of_ne ha]
  · intro hz x hx
    refine h.one _ ?_
    unfold pr
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h.pos.le fun a _ => ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h.pos.le fun b _ => ?_
    refine le_trans ?_ (hz a b)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (bx0.1 hx a b) (norm_nonneg _)

theorem ulB (Bs : AdeleComponentProperties k) (w : Mx n (v.adicCompletion k)) (r : Fin n → Fin n → ℝ) {ε R : ℝ} (hε : 0 < ε) (hr : ∀ a b, ε ≤ r a b) (hR0 : 0 ≤ R)
    (hR : ∀ a b, r a b + ‖w a b‖ ≤ R) (g : Mx n (v.adicCompletion k) → ℂ) (hg : ∀ x x', dist x x' < ε → g x = g x') : IsUniformlyLocallyConstantBounded (fun x => if InMatrixBox w r x then g x else 0) := by
  refine ⟨⟨ε, hε, fun x x' hd => ?_⟩, R, hR0, fun x hx => ?_⟩
  · have e := inMatrixBox_add_iff Bs (w := w) (r := r) (x := x') (z := x - x') fun a b =>
      ((nle (x - x') (norm_nonneg _)).1 le_rfl a b).trans (((dist_eq_norm x x') ▸ hd).le.trans (hr a b))
    rw [add_sub_cancel] at e
    simp only [e, hg x x' hd]
  · by_cases hB : InMatrixBox w r x
    · refine (nle _ hR0).2 fun a b => ?_
      calc ‖x a b‖ = ‖(x a b - w a b) + w a b‖ := by rw [sub_add_cancel]
        _ ≤ ‖x a b - w a b‖ + ‖w a b‖ := norm_add_le _ _
        _ ≤ R := (add_le_add_left (hB a b) _).trans (hR a b)
    · simp [hB] at hx

theorem measureReal_matrixBox_pos [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (r : Fin n → Fin n → ℝ) {ε R : ℝ} (hε : 0 < ε)
    (hr : ∀ a b, ε ≤ r a b) (hR0 : 0 ≤ R) (hR : ∀ a b, r a b ≤ R) : 0 < (muM μ n n).real {x : Mx n (v.adicCompletion k) | InMatrixBox 0 r x} := by
  have j1 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have i3 : IsFiniteMeasureOnCompacts (muM μ n n) := by unfold muM; infer_instance
  refine (vol_pos μ hε).trans_le (measureReal_mono (fun x hx => bx0.2 fun a b => ?_) ?_)
  · exact ((nle x hε.le).1 (by simpa using hx) a b).trans (hr a b)
  · refine ((measure_mono (t := Metric.closedBall 0 R) fun x hx => ?_).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
    rw [mem_closedBall_zero_iff]
    exact (nle x hR0).2 fun a b => (bx0.1 hx a b).trans (hR a b)

theorem norm_det_le_prod_column_bounds {K : Type} [NormedField K] [IsUltrametricDist K] (x : Matrix (Fin n) (Fin n) K) (r : Fin n → ℝ) (hx : ∀ a b, ‖x a b‖ ≤ r b) : ‖x.det‖ ≤ ∏ b, r b := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Finset.prod_nonneg fun b _ => (norm_nonneg _).trans (hx b b)) fun σ _ => ?_
  have h1 : ‖Equiv.Perm.sign σ • ∏ i, x (σ i) i‖ = ‖∏ i, x (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h1, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hx _ _

end GeneralLinearForms.Proofs₂.PhaseFourierTransform
