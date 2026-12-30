import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.Parseval
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Mirabolic.PoissonSiegelBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)

namespace PoissonSiegelParseval
theorem determinantBand_eq (n : ℕ) (t : ℝ) : determinantBand n t = {g | lnd g ∈ Set.Icc (-t - 1) (-t - 1 + 1)} := by
  ext g
  simp only [determinantBand, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
theorem rowBump_eq {n : ℕ} (M : (Ad ℚ)ˣ) (b : (Fin n → EE ℚ) → ℝ) : rowBump M b = rb M b := by
  funext x
  have : (fun i => pinf (x i - lastRow₄ (1 : G ℚ n) i)) = pinf ∘ x - pinf ∘ lastRow₄ (1 : G ℚ n) := funext fun i => map_sub _ _ _
  unfold rowBump rb
  rw [this]
  exact if_congr (cut_norm M x).symm rfl rfl
end PoissonSiegelParseval

theorem s_poisson : St_poisson := by
  intro n hn
  obtain ⟨C, C0, H⟩ := PoissonSiegelParseval.main ℚ (m := n) (by omega)
  refine ⟨C, C0, fun M hM ε hε => ?_⟩
  obtain ⟨b, b0, bs, c, s, I, h⟩ := H M hM ε hε
  refine ⟨b, b0, bs, ?_⟩
  rw [PoissonSiegelParseval.rowBump_eq]
  refine ⟨c, s, I, fun t ht => ?_⟩
  rw [PoissonSiegelParseval.determinantBand_eq]
  have me : Measurable fun g => eis (PoissonSiegelParseval.rb M b) g - 1 :=
    ((Real.measurable_exp.comp (reduction_theory_aux_two ℚ n).lnd.1.measurable).mul (Measurable.tsum fun ξ =>
      (c.comp (continuous_const.matrix_vecMul Units.continuous_val)).measurable)).sub_const 1
  have i : IntegrableOn (fun g => eis (PoissonSiegelParseval.rb M b) g - 1) {g | lnd g ∈ Set.Icc (-t - 1) (-t - 1 + 1)} (qm ℚ n n) :=
    ⟨me.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 (lt_of_le_of_lt (h t ht) ENNReal.ofReal_lt_top)⟩
  have h0 := hε.1
  refine ⟨(Integrable.add i (integrableOn_const (C := (1 : ℝ)) (MirabolicParseval.qm_lnd_mem_Icc_lt_top (by omega) _).ne)).congr (.of_forall fun g => sub_add_cancel _ _), ?_⟩
  simp only [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm me.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h t ht)

theorem parseval_holds : ParsevalFormula := by
  intro r hr φ φ' t a c a' c'
  obtain ⟨C, hC⟩ := a.bdd
  obtain ⟨C', hC'⟩ := a'.bdd
  have ms : MeasurableSet (determinantBand r t) := (reduction_theory_aux_two ℚ r).lnd.1.measurable.neg measurableSet_Icc
  have e (F : G ℚ r → ℂ) : (fun h => F h * (Set.Icc t (t + 1)).indicator (1 : ℝ → ℂ) (-lnd h)) = (determinantBand r t).indicator F := by
    funext h
    by_cases hh : -lnd h ∈ Set.Icc t (t + 1)
    · rw [Set.indicator_of_mem hh, Set.indicator_of_mem (show h ∈ determinantBand r t from hh), Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem (show h ∉ determinantBand r t from hh), mul_zero]
  have fin : qm ℚ r r (determinantBand r t) < ⊤ := PoissonSiegelParseval.determinantBand_eq r t ▸ MirabolicParseval.qm_lnd_mem_Icc_lt_top hr _
  have i1 : Integrable (fun h : G ℚ r => (1 : ℂ) * (Set.Icc t (t + 1)).indicator (1 : ℝ → ℂ) (-lnd h)) (qm ℚ r r) := by
    rw [e fun _ => 1, integrable_indicator_iff ms]; exact integrableOn_const fin.ne
  simp only [one_mul] at i1
  have := MirabolicParseval.main hr (.ofNormedAddCommGroup φ a.cont C hC) (.ofNormedAddCommGroup φ' a'.cont C' hC') c c'
    (fun x => (Set.Icc t (t + 1)).indicator 1 (-x)) ((measurable_one.indicator measurableSet_Icc).comp measurable_neg)
    (hasFiniteIntegral_iff_enorm.1 i1.2)
  rw [e, e, integrable_indicator_iff ms, integral_indicator ms, integral_indicator ms] at this
  exact this

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
