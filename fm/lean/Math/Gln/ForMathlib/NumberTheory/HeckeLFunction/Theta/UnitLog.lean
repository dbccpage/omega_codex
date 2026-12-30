import Gln.ForMathlib.Analysis.Fourier.CubeUnfolding

noncomputable section
namespace HeckeLFunction
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory Set
open scoped Classical AnalyticNumberTheory

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

def placeLog (a : K) (w : InfinitePlace K) : ℝ := Real.log (w a)

def unitLog (K : Type) [Field K] [NumberField K] (v : Fin (Units.rank K) → ℝ) (w : InfinitePlace K) : ℝ :=
  ∑ i, v i * Real.log (w ((Units.fundSystem K i : 𝓞 K) : K))

def unitCube (K : Type) [Field K] [NumberField K] : Set (Fin (Units.rank K) → ℝ) := Set.Icc 0 1

theorem sum_mult_mul_unitLog (v : Fin (Units.rank K) → ℝ) : ∑ w : InfinitePlace K, (w.mult : ℝ) * unitLog K v w = 0 := by
  simp only [unitLog, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_congr rfl fun w _ => mul_left_comm _ _ _, ← Finset.mul_sum,
    sum_mult_mul_log, mul_zero]

def unitLatticeRealBasis (K : Type) [Field K] [NumberField K] : Module.Basis (Fin (Units.rank K)) ℝ (logSpace K) :=
  (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)

def toLogSpace (h : InfinitePlace K → ℝ) : logSpace K := fun w => (w.1.mult : ℝ) * h w.1

theorem sum_smul_unitLatticeRealBasis (v : Fin (Units.rank K) → ℝ) : ∑ i, v i • unitLatticeRealBasis K i = toLogSpace (unitLog K v) := by
  funext w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitLatticeRealBasis, Module.Basis.ofZLatticeBasis_apply,
    ← logEmbedding_fundSystem, logEmbedding_component, toLogSpace, unitLog, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem existsUnique_unitLog_eq (h : InfinitePlace K → ℝ) (h0 : ∑ w : InfinitePlace K, (w.mult : ℝ) * h w = 0) :
    ∃! v, unitLog K v = h := by
  refine ⟨fun i => (unitLatticeRealBasis K).repr (toLogSpace h) i, ?_, fun v hv => ?_⟩
  · have h1 := sum_smul_unitLatticeRealBasis (K := K) (fun i => (unitLatticeRealBasis K).repr (toLogSpace h) i)
    rw [(unitLatticeRealBasis K).sum_repr] at h1
    have h2 : ∀ w, w ≠ w₀ → unitLog K (fun i => (unitLatticeRealBasis K).repr (toLogSpace h) i) w = h w := fun w hw => by
      have h3 := congrFun h1 ⟨w, hw⟩
      exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (InfinitePlace.mult_ne_zero (w := w))) h3).symm
    funext w
    by_cases hw : w = w₀
    · subst hw
      have h4 : ∑ w : InfinitePlace K, ((w.mult : ℝ) * unitLog K (fun i => (unitLatticeRealBasis K).repr (toLogSpace h) i) w - w.mult * h w) = 0 := by
        rw [Finset.sum_sub_distrib, sum_mult_mul_unitLog, h0, sub_zero]
      rw [Finset.sum_eq_single w₀ (fun w _ hw => by rw [h2 w hw, sub_self]) (by simp), sub_eq_zero] at h4
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (InfinitePlace.mult_ne_zero (w := w₀))) h4
    · exact h2 w hw
  · funext i
    rw [← hv, ← sum_smul_unitLatticeRealBasis, (unitLatticeRealBasis K).repr_sum_self]

theorem unitLog_add (v v' : Fin (Units.rank K) → ℝ) (w : InfinitePlace K) :
    unitLog K (v + v') w = unitLog K v w + unitLog K v' w := by
  simp [unitLog, add_mul, Finset.sum_add_distrib]

theorem unitLog_sub (v v' : Fin (Units.rank K) → ℝ) (w : InfinitePlace K) :
    unitLog K (v - v') w = unitLog K v w - unitLog K v' w := by
  simp [unitLog, sub_mul, Finset.sum_sub_distrib]

theorem unitLog_single (i : Fin (Units.rank K)) (w : InfinitePlace K) :
    unitLog K (Pi.single i 1) w = placeLog ((fundSystem K i : 𝓞 K) : K) w := by
  simp [unitLog, placeLog, Pi.single_apply, ite_mul]

theorem continuous_unitLog : Continuous (unitLog K) := by
  refine continuous_pi fun w => ?_
  unfold unitLog; fun_prop

def logCoords (K : Type) [Field K] [NumberField K] :
    ((Fin (Units.rank K) → ℝ) × ℝ) →ₗ[ℝ] (InfinitePlace K → ℝ) where
  toFun p := fun w => unitLog K p.1 w + p.2 / Module.finrank ℚ K
  map_add' p q := by
    funext w; simp [unitLog, add_mul, Finset.sum_add_distrib, add_div]; ring
  map_smul' c p := by
    funext w; simp [unitLog, mul_add, Finset.mul_sum, mul_assoc, mul_div_assoc]

theorem logCoords_apply (p : (Fin (Units.rank K) → ℝ) × ℝ) (w : InfinitePlace K) :
    logCoords K p w = unitLog K p.1 w + p.2 / Module.finrank ℚ K := rfl

theorem sum_mult_mul_logCoords (p : (Fin (Units.rank K) → ℝ) × ℝ) : ∑ w : InfinitePlace K, (w.mult : ℝ) * logCoords K p w = p.2 := by
  simp only [logCoords_apply, mul_add, Finset.sum_add_distrib, sum_mult_mul_unitLog, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  field_simp [Module.finrank_pos.ne']
  ring

theorem logCoords_bijective : Function.Bijective (logCoords K) := by
  constructor
  · intro p q h
    have h2 : p.2 = q.2 := by rw [← sum_mult_mul_logCoords p, ← sum_mult_mul_logCoords q, h]
    have h1 : unitLog K p.1 = unitLog K q.1 := by
      funext w
      have := congrFun h w
      rw [logCoords_apply, logCoords_apply, h2] at this
      linarith
    exact Prod.ext ((existsUnique_unitLog_eq _ (sum_mult_mul_unitLog q.1)).unique h1 rfl) h2
  · intro u
    set y := ∑ w : InfinitePlace K, (w.mult : ℝ) * u w with hy
    obtain ⟨v, hv, -⟩ := existsUnique_unitLog_eq (K := K) (fun w => u w - y / Module.finrank ℚ K) (by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← hy]
      field_simp [Module.finrank_pos.ne']
      ring)
    refine ⟨(v, y), funext fun w => ?_⟩
    rw [logCoords_apply]
    simp [hv]

theorem exists_integral_comp_logCoords : ∃ c : ℝ, 0 < c ∧ (∀ f : (InfinitePlace K → ℝ) → ℂ, Integrable f →
    Integrable (fun p => f (logCoords K p)) ∧ ∫ p, f (logCoords K p) = c * ∫ u, f u) ∧
    (∀ f : (InfinitePlace K → ℝ) → ℝ, ∫ p, f (logCoords K p) = c * ∫ u, f u) := by
  let e := (LinearEquiv.ofBijective (logCoords K) logCoords_bijective).toContinuousLinearEquiv
  let e' := e.toHomeomorph.toMeasurableEquiv
  have he : ∀ p, e' p = logCoords K p := fun p => rfl
  haveI : (volume : Measure ((Fin (Units.rank K) → ℝ) × ℝ)).IsAddHaarMeasure := inferInstance
  haveI : (Measure.map e' volume).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul (Measure.map e' volume) volume
  set c := Measure.addHaarScalarFactor (Measure.map e' volume) volume
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨c, hc, fun f hf => ⟨?_, ?_⟩, fun f => ?_⟩
  · have : Integrable f (Measure.map e' volume) := by rw [h]; exact hf.smul_measure_nnreal
    exact (integrable_map_equiv e' f).1 this
  · simp only [← he]
    rw [← integral_map_equiv e' f, h, integral_smul_nnreal_measure]
    simp [NNReal.smul_def]
  · simp only [← he]
    rw [← integral_map_equiv e' f, h, integral_smul_nnreal_measure]
    simp [NNReal.smul_def]

def logCoordsJacobian (K : Type) [Field K] [NumberField K] : ℝ := (exists_integral_comp_logCoords (K := K)).choose

theorem logCoordsJacobian_pos : 0 < logCoordsJacobian K := (exists_integral_comp_logCoords (K := K)).choose_spec.1

theorem integral_comp_logCoords_add (f : (InfinitePlace K → ℝ) → ℂ) (hf : Integrable f) (l : InfinitePlace K → ℝ) :
    Integrable (fun p => f (logCoords K p + l)) ∧ ∫ p, f (logCoords K p + l) = logCoordsJacobian K * ∫ u, f u := by
  have := (exists_integral_comp_logCoords (K := K)).choose_spec.2.1 (fun u => f (u + l)) (hf.comp_add_right l)
  rwa [integral_add_right_eq_self] at this

theorem integral_norm_comp_logCoords_add (f : (InfinitePlace K → ℝ) → ℂ) (l : InfinitePlace K → ℝ) :
    ∫ p, ‖f (logCoords K p + l)‖ = logCoordsJacobian K * ∫ u, ‖f u‖ := by
  have := (exists_integral_comp_logCoords (K := K)).choose_spec.2.2 (fun u => ‖f (u + l)‖)
  rwa [integral_add_right_eq_self (fun u => ‖f u‖)] at this

end HeckeLFunction
