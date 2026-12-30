import Gln.ArtinConjecture.GaloisFields.Statements.Periods.ProductMeasureFubini
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.GeneralLinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.ConjugatePlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.ConvolutionEigenfunction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalFubiniFactorization
open ArtinGalois.PW

section conj
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem conjPl_conjOf (w : RamanujanSelberg.Pl k) : UnitaryTraceFormula.IsConjugatePlace w (conjOf w) := by
  have h := ArtinGaloisProofs.B3low.conj_exists w
  simp only [conjOf, dif_pos h]
  exact h.choose_spec

theorem conjOf_conjOf (w : RamanujanSelberg.Pl k) : conjOf (conjOf w) = w :=
  ArtinGaloisProofs.B3low.conj_unique (conjPl_conjOf (conjOf w)) (ArtinGaloisProofs.B3low.conj_symm (conjPl_conjOf w))

theorem pair_disj {v u : (places k).V} (h : v ≠ u) {w : RamanujanSelberg.Pl k} (hv : w = v.1 ∨ w = conjOf v.1)
    (hu : w = u.1 ∨ w = conjOf u.1) : False := by
  have cv : ¬ WellOrderingRel (conjOf v.1) v.1 := v.2
  have cu : ¬ WellOrderingRel (conjOf u.1) u.1 := u.2
  have eq : v.1 = u.1 → False := fun e => h (Subtype.ext e)
  rcases hv with rfl | rfl <;> rcases hu with hu | hu
  · exact eq hu
  ·
    have hu' : conjOf v.1 = u.1 := by rw [hu, conjOf_conjOf]
    rw [hu'] at cv
    rw [← hu] at cu
    rcases trichotomous_of WellOrderingRel u.1 v.1 with t | t | t
    · exact cv t
    · exact eq t.symm
    · exact cu t
  · have hv' : conjOf u.1 = v.1 := by rw [← hu, conjOf_conjOf]
    rw [hv'] at cu
    rw [hu] at cv
    rcases trichotomous_of WellOrderingRel u.1 v.1 with t | t | t
    · exact cv t
    · exact eq t.symm
    · exact cu t
  · exact eq (by rw [← conjOf_conjOf v.1, hu, conjOf_conjOf])

end conj

section haar
theorem haar_gen {H A B : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H]
    [Group A] [TopologicalSpace A] [MeasurableSpace A] [SimpleTraceFormula.LG A]
    [Group B] [TopologicalSpace B] [MeasurableSpace B] [SimpleTraceFormula.LG B]
    (e : H ≃ₜ* A × B) (μ : Measure H) [μ.IsHaarMeasure] (mA : Measure A) [mA.IsHaarMeasure]
    (mB : Measure B) [mB.IsHaarMeasure] :
    ∃ c : NNReal, ∀ Φ : H → ℂ, ∫ x, Φ x ∂μ = (c : ℂ) * ∫ z, Φ (e.symm z) ∂(mA.prod mB) := by
  have : (μ.map e).IsHaarMeasure := MulEquiv.isHaarMeasure_map μ e.toMulEquiv e.continuous e.symm.continuous
  have : SimpleTraceFormula.LG (A × B) := { toBorelSpace := inferInstance }
  have : (mA.prod mB).IsHaarMeasure := inferInstance
  obtain ⟨c, eq⟩ : ∃ c : NNReal, μ.map e = c • (mA.prod mB) :=
    ⟨_, Measure.isMulLeftInvariant_eq_smul (μ.map e) (mA.prod mB)⟩
  refine ⟨c, fun Φ => ?_⟩
  have h1 : ∫ z, Φ (e.symm z) ∂(μ.map e) = ∫ x, Φ x ∂μ :=
    (integral_map_equiv (μ := μ) e.toHomeomorph.toMeasurableEquiv (fun z => Φ (e.symm z))).trans
      (integral_congr_ae (.of_forall fun x => congrArg Φ (e.symm_apply_apply x)))
  rw [← h1, eq, integral_smul_nnreal_measure]
  simp [NNReal.smul_def]
end haar

end ArtinGaloisProofs.GlobalFubiniFactorization
