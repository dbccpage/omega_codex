import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Components
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.FrobeniusPrimePowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.TaylorSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.FixedFieldCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.AxLemmaDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerSpectralNormMultiplicative

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem almostInvariantApproximation_main {S : W4Base p Cp G} (N : W4Norm S) (hmono : S.taAreMonomialVariables) (D : LeafData S)
    (hT : openSubgroupLatticeActionStatement S) (hDec : gaussFieldComponentBound S) :
    ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation D H := by
  have hsn := supNormProperties_thm D
  have apply_eq_root_pow_mul : kummerExtensionStructure S := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.Kum_thm S
  have hKA : KummerSupNormMultiplicative S := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S
  have hR : gaussFieldCharacterEstimate S := AbsoluteGrothendieck.PadicPeriodAnalysis.R.gaussFieldCharacterEstimate_of_tateCondition S hT
  have hfix := fixedFieldFinite_thm S
  have hDesc : almostInvariantDescent D := descentOfDensityAndAx_thm p Cp G S D apply_eq_root_pow_mul hKA hsn hfix (algebraicCoeffDensity_thm S)
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxStep.axLemmaFiniteGaloisStep_thm D)
  have hComp : invariantComponentsBound D := invariantComponentsBound_thm hDesc hDec hR hKA hfix hsn (componentNormalForm_thm S)
    (gaussNormMulExpEq_thm S) (galoisPreservesSmallSubgroup_thm S) (actionPreservesGaussNorm_thm S) (subgroupPreservesFixedAlgebra_thm S D)
    (orderModSmallSubgroup_thm S) (lowOrderMemLattice_thm S)
  exact invarianceOfSteps_thm p Cp G S N hmono D (fun H _ => almostInvariantPowerScaling_thm D H) hsn hKA hComp (taylorSeriesLimitBound_thm D)

theorem almostInvariantTheoremMonomial_of
    (hyp : ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
      [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
      (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MulSemiringAction G Cp] (S : W4Base p Cp G),
      W4Norm S → S.taAreMonomialVariables → openSubgroupLatticeActionStatement S →
      gaussFieldComponentBound S) :
    almostInvariantTheoremMonomial := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S N hmono D hT
  exact almostInvariantApproximation_main N hmono D hT (hyp p Cp G S N hmono hT)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
