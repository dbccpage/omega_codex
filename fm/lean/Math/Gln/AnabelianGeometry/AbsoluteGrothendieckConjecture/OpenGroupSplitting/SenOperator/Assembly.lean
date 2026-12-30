import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PullbackJets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.CocycleContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.DerivationKernel

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBase
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements MvPowerSeries Filter Topology

noncomputable section

section Conv

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G}

end Conv

theorem openImageLeafDecomposition_of_leaf_bundles (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (d e : ℕ)
    (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (hHT : openActionHodgeTateData p d e act c up)
    (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (O : openImageBaseOver d e act c up S)
    (hW : W4Norm S) (hD : S.sDom) (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ)
    (hC0 : LeafDerivationBound S L Y C0) (hLB : ∀ N : leafBundle S L Y, leafBundleDecomposes N) :
    openImageLeafDecomposition p d e act c up F S O L Y := by
  refine ⟨hLB, ?_⟩
  intro R H0 U hG
  obtain ⟨H1, T0, n1, c', hSen⟩ := galoisDataGivesSenOperator_powerSeries p hp3 d e act c up hHT R H0 U hG
  have hle : H1 ≤ H0 := hSen.2.1
  obtain ⟨hHo, hTm, hTs, n2, c'', hn2, hTb⟩ :=
    senOperatorOnLeafOverBase_holds p hp3 d e act c up F S O L Y hHT hW hD R H0 H1 U T0 n1 c' hG hSen
  obtain ⟨n5, -, hJ5⟩ :=
    jets_on_leaf_over_base p hp3 d e act c up F S O L Y hHT hW hD R H0 H1 U T0 n1 c' hG hSen
  let D : senModuleData S L Y :=
    { R := R
      H := H1.comap O.res
      H_open := hHo
      T := T0.map (iwasawaPullbackCp O Y)
      T_mem := hTm
      U := fun σ => (U (O.res σ)).map (iwasawaPullback O Y)
      U_int := fun σ hσ i j =>
        pulledCocycleIntegral_holds₂ p hp3 d e act c up F S O L Y hHT hW hD R H0 U hG σ (hle hσ) i j
      U_one := pulled_cocycle_one₂ p hp3 d e act c up F S O L Y hHT hW hD R H0 U hG
      U_mul := fun σ hσ τ hτ =>
        pulledCocycleMul_holds₂ p hp3 d e act c up F S O L Y hHT hW hD R H0 U hG σ (hle hσ) τ
          (hle hτ)
      U_cont := by
        intro r hr ε hε
        filter_upwards [pulledCocycleContinuous_holds₂ p hp3 d e act c up F S O L Y hHT hW hD R H0 U
          hG r hr ε hε] with σ hσ hσH
        exact hσ (hle hσH)
      U_sen := hTs
      n1 := max n2 n5
      n1_le := hn2.trans (le_max_left _ _)
      c := c''
      T_bound := fun n hn i j => hTb n (le_of_max_le_left hn) i j
      J := fun n hn χ hχ => hJ5 n (le_of_max_le_right hn) χ hχ
      C0 := C0
      dA_snorm_le := fun n hn x hx => hC0 n (hn2.trans ((le_max_left _ _).trans hn)) x hx }
  obtain ⟨C, C', -, -, -, N, hR⟩ := AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂.senModuleBundleExists_holds p F.Cp F.G S hW L Y D
  exact ⟨D, ⟨rfl, H1, T0, n1, c', hSen, rfl, fun σ _ i j => rfl, fun i j => rfl⟩, C, C', N, hR,
    hLB N⟩

theorem openGroupSplitting_of_smallTranslation_of_base (hF2 : smallTranslationPreservesNorm) (hB : existsBaseOverOpenImage) : openGroupSplitting := by
  intro p _ hp3 d e act c up hHT
  refine ⟨?_, fun F S O hW hD => ?_⟩
  · obtain ⟨F, S, O, h1, h2, h3, -⟩ := hB p hp3 d e act c up hHT
    exact ⟨F, S, O, h1, h2, h3⟩
  have hTS : openSubgroupLatticeActionStatement S := tateBoundOpenGroup_holds p hp3 d e act c up F S O
  refine ⟨hTS, fun L Y C0 hC0 => ?_⟩
  exact openImageLeafDecomposition_of_leaf_bundles p hp3 d e act c up hHT F S O hW hD L Y C0 hC0 fun N =>
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem.leafBundleDecomposes_of_almostInvariantApproximation N hW hD
      (AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A.almostInvariantApproximation_of_smallTranslation hF2 hW L (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition_of_tateCondition S hTS))

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
