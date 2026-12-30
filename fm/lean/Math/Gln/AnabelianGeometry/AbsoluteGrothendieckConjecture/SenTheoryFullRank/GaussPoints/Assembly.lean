import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.TateBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.SenOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Cocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.JetMain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Decomposition.Invariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.RestrictionKernel.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheorem.LatticeCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Main

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBase

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements MvPowerSeries Filter Topology

noncomputable section

section Conv

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G}

def openImageOfSurjective (O : baseLyingOverHodgeTateDatum d e act c up S) : liesOverOpenImage d e act c up S where
  io := O.io
  io_norm := O.io_norm
  memIffMemRangeEmbedding := O.memIffMemRangeEmbedding
  res := O.res
  res_cont := O.res_cont
  res_open := by
    rw [MonoidHom.range_eq_top.2 O.res_onto]
    exact isOpen_univ
  io_equiv := O.io_equiv
  chi_eq := O.chi_eq
  ι_eq := O.ι_eq
  hd := O.hd
  he := O.he
  hh := O.hh
  act_eq := O.act_eq
  c_eq := O.c_eq
  up_eq := O.up_eq
  smul_parameter_eq := O.smul_parameter_eq
  De_of := O.De_of

end Conv

theorem openImageLeafConclusion_of_bundleDecomposes (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (hHT : isHodgeTateDatum p d e act c up)
    (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (O : liesOverOpenImage d e act c up S)
    (hW : W4Norm S) (hD : S.sDom) (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ)
    (hC0 : LeafDerivationBound S L Y C0) (hLB : ∀ N : leafBundle S L Y, leafBundleDecomposes N) :
    openImageLeafConclusion p d e act c up F S O L Y := by
  refine ⟨hLB, ?_⟩
  intro R H0 U hG
  obtain ⟨H1, T0, n1, c', hSen⟩ := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.existsSenOperatorOnPowerSeries_holds p hp3 d e act c up hHT R H0 U hG
  have hle : H1 ≤ H0 := hSen.2.1
  obtain ⟨hHo, hTm, hTs, n2, c'', hn2, hTb⟩ :=
    AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.openImageSenOperatorPullback_holds p hp3 d e act c up F S O L Y hHT hW hD R H0 H1 U T0 n1 c' hG hSen
  obtain ⟨n5, -, hJ5⟩ :=
    AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.openImage_jet_eigenvectors p hp3 d e act c up F S O L Y hHT hW hD R H0 H1 U T0 n1 c' hG hSen
  let D : senModuleData S L Y :=
    { R := R
      H := H1.comap O.res
      H_open := hHo
      T := T0.map (openImagePadicComplexPullback O Y)
      T_mem := hTm
      U := fun σ => (U (O.res σ)).map (openImagePadicIntPullback O Y)
      U_int := fun σ hσ i j =>
        AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.openImagePulledCocycleIntegral_holds p hp3 d e act c up F S O L Y hHT hW hD R H0 U hG σ (hle hσ) i j
      U_one := AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.openImage_pulled_cocycle_one p hp3 d e act c up F S O L Y hHT hW hD R H0 U hG
      U_mul := fun σ hσ τ hτ =>
        AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.openImagePulledCocycleMul_holds p hp3 d e act c up F S O L Y hHT hW hD R H0 U hG σ (hle hσ) τ
          (hle hτ)
      U_cont := by
        intro r hr ε hε
        filter_upwards [AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.openImagePulledCocycleContinuous_holds p hp3 d e act c up F S O L Y hHT hW hD R H0 U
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

theorem fullRankGaussPointTheorem_of_smallTranslation (hF2 : smallTranslationPreservesNorm) : fullRankGaussPointTheorem := by
  intro p _ hp3 d e act c up hHT hNo
  refine ⟨?_, fun F S O hW hD => ?_⟩
  · obtain ⟨F, S, O, h1, h2, h3, -⟩ := AbsoluteGrothendieck.GaussPointSenTheory.G.existsGaussPointBase_holds p hp3 d e act c up hHT hNo
    exact ⟨F, S, O, h1, h2, h3⟩
  have hTS : openSubgroupLatticeActionStatement S := AbsoluteGrothendieck.GaussPointSenTheory.T.tateBoundOnBasesOver_holds p hp3 d e act c up F S O
  refine ⟨hTS, fun L Y C0 hC0 => ?_⟩
  exact openImageLeafConclusion_of_bundleDecomposes p hp3 d e act c up hHT F S (openImageOfSurjective O) hW hD L Y C0 hC0 fun N =>
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem.leafBundleDecomposes_of_almostInvariantApproximation N hW hD
      (AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A.almostInvariantApproximation_of_smallTranslation hF2 hW L (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition_of_tateCondition S hTS))

theorem ramifiedBaseTheorem_of_existsRamifiedBase (hB : existsRamifiedBase) : ramifiedBaseTheorem := by
  intro p _ hp3 d e act c up hHT
  refine ⟨hB p hp3 d e act c up hHT, fun F S O hW hD hTa => ?_⟩
  have hTS : openSubgroupLatticeActionStatement S := AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.tateBoundOpenImage_holds p hp3 d e act c up F S O
  refine ⟨hTS, fun L Y C0 hC0 => ?_⟩
  exact openImageLeafConclusion_of_bundleDecomposes p hp3 d e act c up hHT F S O hW hD L Y C0 hC0 fun N =>
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem.top_LB p F.Cp F.G S hW hD hTa L Y (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition_of_tateCondition S hTS) N

theorem openImageGaussPointTheorem_of_translation_of_ramifiedBase (hF2 : smallTranslationPreservesNorm) (hB : existsRamifiedBase) : openImageGaussPointTheorem := by
  intro p _ hp3 d e act c up hHT
  refine ⟨?_, fun F S O hW hD => ?_⟩
  · obtain ⟨F, S, O, h1, h2, h3, -⟩ := hB p hp3 d e act c up hHT
    exact ⟨F, S, O, h1, h2, h3⟩
  have hTS : openSubgroupLatticeActionStatement S := AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.tateBoundOpenImage_holds p hp3 d e act c up F S O
  refine ⟨hTS, fun L Y C0 hC0 => ?_⟩
  exact openImageLeafConclusion_of_bundleDecomposes p hp3 d e act c up hHT F S O hW hD L Y C0 hC0 fun N =>
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem.leafBundleDecomposes_of_almostInvariantApproximation N hW hD
      (AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.A.almostInvariantApproximation_of_smallTranslation hF2 hW L (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition_of_tateCondition S hTS))

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBase
