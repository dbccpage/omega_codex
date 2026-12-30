import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.WeilFormulaCutoff
import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.CapelliHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Wl
def AdelicFubini : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι]
  [MeasurableSpace (ι → RamanujanSelberg.Ad K)] [BorelSpace (ι → RamanujanSelberg.Ad K)] [MeasurableSpace (ι → InfiniteAdeleRing K)] [BorelSpace (ι → InfiniteAdeleRing K)]
  [∀ w : RamanujanSelberg.Pl K, MeasurableSpace (ι → w.adicCompletion K)] [∀ w : RamanujanSelberg.Pl K, BorelSpace (ι → w.adicCompletion K)]
  (μ : Measure (ι → RamanujanSelberg.Ad K)) (μi : Measure (ι → InfiniteAdeleRing K)) (μw : ∀ w : RamanujanSelberg.Pl K, Measure (ι → w.adicCompletion K)),
  μ.IsAddHaarMeasure → μi.IsAddHaarMeasure → (∀ w, (μw w).IsAddHaarMeasure ∧ μw w {x | ∀ a, Valued.v (x a) ≤ 1} = 1) →
  ∃ κ : NNReal, 0 < κ ∧ ∀ T : Finset (RamanujanSelberg.Pl K),
    (μ.restrict {x | ∀ w ∉ T, ∀ a, Valued.v ((x a).2 w) ≤ 1}).map
      (fun x => ((fun a => (x a).1, fun (w : T) a => (x a).2 w.1) : (ι → InfiniteAdeleRing K) × ∀ w : T, ι → w.1.adicCompletion K)) =
      κ • μi.prod (Measure.pi fun w : T => μw w.1) ∧
    Measurable (fun x : ι → RamanujanSelberg.Ad K =>
      ((fun a => (x a).1, fun (w : T) a => (x a).2 w.1) : (ι → InfiniteAdeleRing K) × ∀ w : T, ι → w.1.adicCompletion K))
def AdelicFubiniClaim : Prop := AdelicFubini
end ArtinGalois.AutomorphicHeckeAnalysis.Wl
