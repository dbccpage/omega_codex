import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.ParsevalUnfolding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaPreparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → MirabolicExpansion.St_co1 → MirabolicExpansion.St_base → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed →
    St_smoothV → UnramifiedSmoothVectorExists := by
  intro _ _ _ hchar hcusp hco hbase hrt hsp hsm k _ _ _ f v a D hS hD
  obtain ⟨η, hη, descentField1, hch⟩ := (hchar k).1 f
  have ha : a.prod ≠ 0 := fun h => by
    have := (hch v a hS).2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨C, hC⟩ := f.cusp.bdd
  let φ0 : AdelicBoundedContinuous k f.n := BoundedContinuousFunction.ofNormedAddCommGroup f.φ f.cusp.cont C hC
  have h0 : (⇑φ0 : G k f.n → ℂ) = f.φ := rfl
  have hIn : In η {v}ᶜ (fun _ => a) φ0 := by
    refine ⟨(hcusp k f.n f.φ).1 f.cusp, descentField1, fun w hw => ?_⟩
    have : w = v := by simpa using hw
    subst this; exact hS
  have hne : φ0 ≠ 0 := fun h => f.cusp.ne (by rw [← h0, h]; rfl)
  obtain ⟨⟨t, ht1, ht2⟩, hb⟩ := hbase k f.n 1 D {v}ᶜ one_ne_zero hD
  have hB : Base 1 D {v}ᶜ t := ht2 _ subset_rfl (fun w h1 h2 => absurd h1 h2)
  obtain ⟨g, hg, hgn⟩ := hb η (fun _ => a) t φ0 hIn (fun _ _ => ha) hne hB
  have hIn1 : In η {v}ᶜ (fun _ => a) (RightTranslationOperator₂ g φ0) :=
    ((hsp k f.n η {v}ᶜ {v}ᶜ (fun _ => a) 1 (fun _ _ => hS.1)).2 φ0).1 g hg hIn
  have hn1 : co 1 0 (RightTranslationOperator₂ g φ0) (dg t) ≠ 0 := by
    have e : (⇑(RightTranslationOperator₂ g φ0) : G k f.n → ℂ) = fun x => φ0 (x * g) := funext fun x => (hrt k f.n).app g x φ0
    rw [e, (hco k f.n 1).rt]; exact hgn
  obtain ⟨M, φ', hM, hI', hL, hSm, hn'⟩ := hsm k f.n 1 η {v}ᶜ (fun _ => a) (RightTranslationOperator₂ g φ0) (dg t) hIn1 hn1
  exact ⟨η, t, M, φ', hη, hI', hSm, hM, hL, hB, ht1, hn', ha⟩

end GeneralLinearForms.Proofs₂.JacquetShalikaPreparation
