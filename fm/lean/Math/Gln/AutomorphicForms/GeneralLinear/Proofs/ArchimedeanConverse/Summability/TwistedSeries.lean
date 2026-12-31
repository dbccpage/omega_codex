import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.CentreAndTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Translation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistedSeriesSummability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.WhittakerSeriesGluing

theorem main : ConverseTheoremPreliminaries.St_base → ArchimedeanConverse.WhittakerSeriesConvergence → TwistedWeightSeriesSummable := by
  intro hb hsm k _ _ _ _ m S u u' a sh shT ω a₁ m₀ x₀ h₁ b w hU _ _ _ hS ha hw _ _ _ g
  have C := hb.cmp k (m + 1)
  have O := hb.om k (m + 1)
  have hwl : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules := GeneralLinearForms.Proofs₂.LongWeylElement.main hb.mat
  have ha' : IsWhittakerTypeWeight S 1 fun h => a₁ (h * (h₁ * x₀)) := wt_tr hb hwl ha _
  have s1 : ∀ t : G k (m + 1), Summable fun γ : RationalUnipotentCosets k m => ArchimedeanConverse.WhittakerProduct₂ w sh (uh (rat γ.out) * t) * a₁ (rat γ.out * (h₁ * x₀)) := fun t => by
    refine summable_of_tsum_iSup_ne_top (fun (γ : RationalUnipotentCosets k m) g => ArchimedeanConverse.WhittakerProduct₂ w sh (uh (rat γ.out) * g) * a₁ (rat γ.out * (h₁ * x₀))) (BoundedEntriesSet₂ 2) (mem_of_mem_nhds O.nhd) t ?_
    simpa only [mul_assoc] using hsm k m S a sh w _ hU hS.hs hw ha' t
  have s3 : Summable fun γ : RationalUnipotentCosets k m => ArchimedeanConverse.WhittakerProduct₂ w shT (uh (rat γ.out) * g) * aT a₁ ω m₀ (h₁ * x₀) (rat γ.out) := by
    have e : (fun γ : RationalUnipotentCosets k m => ArchimedeanConverse.WhittakerProduct₂ w shT (uh (rat γ.out) * g) * aT a₁ ω m₀ (h₁ * x₀) (rat γ.out)) =
        fun γ : RationalUnipotentCosets k m => ∑ y ∈ m₀.support, m₀ y * (ArchimedeanConverse.WhittakerProduct₂ w sh (uh (rat γ.out) * tt C u u' g (h₁ * x₀ * y)) * a₁ (rat γ.out * (h₁ * x₀))) :=
      funext fun γ => termA hS w a₁ m₀ (h₁ * x₀) g _ (fun y => tt_spec C u u' g (h₁ * x₀ * y)) _
    rw [e]
    exact summable_sum fun y _ => (s1 _).mul_left _
  refine Summable.of_norm_bounded s3.norm fun γ => le_of_eq ?_
  have e : aT a₁ ω m₀ x₀ (rat γ.out * h₁) = aT a₁ ω m₀ (h₁ * x₀) (rat γ.out) := by
    simp only [aT, mul_assoc]
  rw [mirabolicTwistedWeight, e, norm_mul, norm_mul, norm_mul, (hb.psi k).2.1, one_mul]

end GeneralLinearForms.Proofs₂.TwistedSeriesSummability
