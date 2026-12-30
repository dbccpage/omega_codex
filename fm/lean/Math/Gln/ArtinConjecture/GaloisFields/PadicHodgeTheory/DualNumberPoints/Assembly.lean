import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.DualExponential
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.BaseChangeInjective
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.AllPrimes
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.DualNumberFamilyDerivative
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements ArtinGalois.TriangularDeRhamStatements ArtinGalois.DualNumberDeRhamStep

def DualExpKernelNullOfInjective : Prop := @ExpInjS p _ → @HomDualExpKernelCriterion p _ → @TestKillsDualCoboundariesTri p _ → @DeRhamRestrictOpenSubgroup p _ → @TriRed p _ → @LamExt p _ →
  @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality p _ → @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist p _ → @ArtinGalois.TateSenFontaineInputs.TateWeightUnique p _ → @TriangularDeRhamBaseHypotheses p _ → @AnchoredTestStandardTri p _ → @FamilyFibreDualNumbers p _ →
  @Hol93D2 p _ → @TangentDerivativeVanishing p _ → @DualExpKernelAnnihilationTri p _ → @DualExpKernelAnnihilationDual p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i) →
      ∀ H' ≤ D.H, IsOpen (H' : Set (Γ p)) → ∀ c ∈ Z1 H' (rW (ρ := ρ) W' (D.ψ i)⁻¹),
        KerExpStar H' (rW (ρ := ρ) W' (D.ψ i)⁻¹) (idem p f (D.top i)) c →
          IsNull 𝒴 H' (D.ψ i)⁻¹ (D.top i) (fun g => (c g : Fin N → A))

def DeRhamCriterionOfInjective : Prop := (∀ (q : ℕ) [Fact q.Prime], @TriangularDeRhamBaseHypotheses q _ ∧ @ExtensionDeRhamAtBaseEmbeddingTri q _ ∧ @DualExpKernelNullOfInjective q _ ∧ @ExtensionTestsStandardTri q _ ∧
    @ExtensionDeRhamEverywhereTri q _ ∧ @NullClassKilledByDualExpTri q _ ∧ @AnchoredTestStandardTri q _ ∧ @DualExpKernelAnnihilationTri q _ ∧ @TestKillsExpImageTri q _ ∧ @DualExpKernelAnnihilationDual q _ ∧ @DeRhamExtensionNegativeWeights q _ ∧ @CrystallineExtensionPositiveWeights q _ ∧
    @DeRhamSuccessiveExtCrystallineChars q _ ∧ @FamilyFibreDualNumbers q _ ∧ @Hol93D2 q _ ∧ @TangentDerivativeVanishing q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist q _ ∧
    @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _ ∧ @TestKillsDualCoboundariesTri q _ ∧ @DeRhamRestrictOpenSubgroup q _ ∧ @TriRed q _ ∧ @LamExt q _ ∧ @ExpInjS q _ ∧ @HomDualExpKernelCriterion q _) → DeRhamFamilyPropositionC
end
end ArtinGalois.DualNumberFamilyDerivative

namespace ArtinGalois.PadicHodgeTateDualityStatements
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements ArtinGalois.TriangularDeRhamStatements ArtinGalois.DualNumberDeRhamStep ArtinGalois.DualNumberFamilyDerivative
def DualExpKernelNullOfInjectiveAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.DualExpKernelNullOfInjective q _
def FamFibreC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DeRhamFamilies.FamFibre q _
def TriangularDeRhamBaseAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @TriangularDeRhamBaseHypotheses q _
def DeRhamEveryEmbeddingAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ExtensionDeRhamEverywhereTri q _
def NullClassDualExpAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @NullClassKilledByDualExpTri q _
def SuccExtDeRhamTwistAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @DualExpKernelAnnihilationTri q _
def ExtNegativeWeightsAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @DeRhamExtensionNegativeWeights q _
def ExtPositiveWeightsAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @CrystallineExtensionPositiveWeights q _
def DeRhamSuccessiveExtAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @DeRhamSuccessiveExtCrystallineChars q _
def DeRhamCriterionAllPrimesAssembly : Prop := ArtinGalois.DualNumberFamilyDerivative.DeRhamCriterionOfInjective → TriangularDeRhamBaseAllPrimes → DeRhamAtBaseEmbeddingAllPrimes → DualExpKernelNullOfInjectiveAllPrimes → EveryTestStandardAllPrimes → DeRhamEveryEmbeddingAllPrimes → NullClassDualExpAllPrimes → AnchoredTestStandardAllPrimes →
  SuccExtDeRhamTwistAllPrimes → TestKillsExpImageAllPrimes → DualExpKernelDualAllPrimes → ExtNegativeWeightsAllPrimes → ExtPositiveWeightsAllPrimes → DeRhamSuccessiveExtAllPrimes → FamilyFibreDualNumbersAllPrimes → HolomorphyDualNumbersAllPrimes → TangentDirectionAllPrimes → TateEulerCharacteristicDualityAllPrimes → TateSenSemilinearTwistAllPrimes →
  TateWeightUniqueAllPrimes → KillsDualCoboundariesTriAllPrimes → DeRhamRestrictAllPrimes → TriRedC → LamExtC → ExpInjectiveDualAllPrimes → HomDualExpKernelCriterionAllPrimes → ArtinGalois.DeRhamFamilies.DeRhamFamilyPropositionC
end ArtinGalois.PadicHodgeTateDualityStatements
