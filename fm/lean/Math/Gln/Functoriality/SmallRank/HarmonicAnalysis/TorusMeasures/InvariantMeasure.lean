import Gln.Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
open MeasureTheory Equiv
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts
namespace InvariantAveragedMeasure
variable {n : ℕ}

def rho (s : Perm (Fin n)) : T n → T n := fun t => t ∘ s

theorem meas_rho (s : Perm (Fin n)) : Measurable (rho s) :=
  CompatibilityTheory.measurable_pi_lambda _ fun i => measurable_pi_apply (s i)

theorem rho_rho (r s : Perm (Fin n)) : rho s ∘ rho r = rho (r * s) := rfl

def avg (G : Subgroup (Perm (Fin n))) (μ : Measure (T n)) : Measure (T n) :=
  (Nat.card G : ℝ≥0∞)⁻¹ • ∑ s : G, μ.map (rho (s : Perm (Fin n)))

theorem avg_apply (G : Subgroup (Perm (Fin n))) (μ : Measure (T n)) {A : Set (T n)} (hA : MeasurableSet A) :
    avg G μ A = (Nat.card G : ℝ≥0∞)⁻¹ * ∑ s : G, μ (rho (s : Perm (Fin n)) ⁻¹' A) := by
  simp [avg, Measure.finsetSum_apply, Measure.map_apply (meas_rho _) hA]

theorem avg_prob (G : Subgroup (Perm (Fin n))) (μ : Measure (T n)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (avg G μ) := by
  refine ⟨?_⟩
  rw [avg_apply G μ MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem avg_inv (G : Subgroup (Perm (Fin n))) (μ : Measure (T n)) {s : Perm (Fin n)} (hs : s ∈ G) :
    MeasurePreserving (fun t : T n => (t ∘ s : T n)) (avg G μ) (avg G μ) := by
  refine ⟨meas_rho s, Measure.ext fun A hA => ?_⟩
  change Measure.map (rho s) (avg G μ) A = _
  rw [Measure.map_apply (meas_rho s) hA, avg_apply G μ (meas_rho s hA), avg_apply G μ hA]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (⟨s, hs⟩ : G)) _ _ fun r => ?_
  rfl

theorem integral_avg (G : Subgroup (Perm (Fin n))) (μ : Measure (T n)) [IsProbabilityMeasure μ]
    {f : T n → ℂ} (hf : Continuous f) :
    ∫ t, f t ∂(avg G μ) = ((Nat.card G : ℝ≥0∞)⁻¹).toReal • ∑ s : G, ∫ t, f (rho (s : Perm (Fin n)) t) ∂μ := by
  have hI : ∀ s : G, Integrable f (μ.map (rho (s : Perm (Fin n)))) := fun s => by
    have : IsFiniteMeasure (μ.map (rho (s : Perm (Fin n)))) := Measure.isFiniteMeasure_map _ _
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [avg, integral_smul_measure, integral_finsetSum_measure fun s _ => hI s]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_map (meas_rho _).aemeasurable hf.aestronglyMeasurable

end InvariantAveragedMeasure

theorem symMu : SymMu := by
  intro R B _ D n g _ ⟨μ, hp, hr⟩
  refine ⟨InvariantAveragedMeasure.avg g.G μ, InvariantAveragedMeasure.avg_prob _ _, fun x => ?_, fun s hs => InvariantAveragedMeasure.avg_inv _ _ hs⟩
  rw [InvariantAveragedMeasure.integral_avg _ _ (continuous_ev _)]
  have h1 : ∀ s : g.G, ∫ t, ev (InvariantAveragedMeasure.rho (s : Perm (Fin n)) t) (g.k x) ∂μ = (D.b.repr x D.o : ℂ) := fun s => by
    rw [hr x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change ev (t ∘ (s : Perm (Fin n))) (g.k x) = ev t (g.k x)
    rw [← ev_act, g.inv _ s.2]
  simp only [h1, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, nsmul_eq_mul, Complex.real_smul]
  have hc : (Nat.card g.G : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := g.G)).ne'
  push_cast
  field_simp

end SchurFunctorLifts
