import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.ConstantWeights
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.Derivatives
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.DualNumberFamilyDerivative
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements ArtinGalois.TriangularDeRhamStatements ArtinGalois.DualNumberDeRhamStep

def TestKillsDualCoboundaries : Prop :=
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C] (B : Boundary p C)
    (D : Seed p f N) (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (V : Submodule (Qp p) (Fin N → A)) (τ : ZMod f),
    Stable t.L.H (ofMatrix ρ) V → ∀ χ ∈ t.L.X τ, ∀ lam, Tangent t.L τ lam →
    ∀ (k : ℕ) (cs : Fin k → Chars p t.σ → Γ p → V) (cs' : Fin k → Γ p → V) (s s' : Fin k → Qp p)
      (v' : Fin k → A ⊗[Qp p] C),
      (∀ j, IsFamily t.L.H (t.L.π t.L.w₀) (rW (ρ := ρ) V t.L.μ₀) (cs j)) →
      (∀ j, DerFamE t.L.H lam (cs j) χ (cs' j)) →
      (∀ j, IsTestDerivativeAlong t τ (fun χ' g => (cs j χ' g : Fin N → A)) lam χ (v' j)) →
      (fun g => (∑ j, s j • cs j χ g, ∑ j, (s' j • cs j χ g + s j • cs' j g))) ∈
        B1 t.L.H (dn (rW (ρ := ρ) V 1) (t.L.μ χ) (lamHom (t.L.π t.L.w₀) lam)) →
      ∑ j, s j • t.y τ χ (fun g => (cs j χ g : Fin N → A)) = 0 ∧
        ∑ j, (s' j • t.y τ χ (fun g => (cs j χ g : Fin N → A)) + s j • v' j) = 0

def DeRhamRestrictOpenSubgroup : Prop :=
  ∀ (f : ℕ) (H H' : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U) (τ : ZMod f),
    0 < f → IsExt f H → IsExt f H' → H' ≤ H → IsRep H ρ → DeRhamAt f H ρ τ → DeRhamAt f H' ρ τ

def TriRed : Prop :=
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (H' : Subgroup (Γ p))
    (W : Submodule (Qp p) (Fin N → A)),
    Setting r ρ 𝒴 → H' ≤ D.H → IsOpen (H' : Set (Γ p)) → Stable H' (ofMatrix ρ) W →
      ∃ (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ), Tri H' (rW (ρ := ρ) W 1) η ∧ ∀ i, ∃ j, ∀ g ∈ H', η i g = D.ψ j g

def LamExt : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (τ : ZMod f) (l : Γ p → Qp p),
    0 < f → IsHom L.H l → (∀ s, Over f s τ → HasWt l s 0) →
    ∃ lam : σ → Qp p, Tangent L τ lam ∧ (∀ g ∈ L.H, lamHom (L.π L.w₀) lam g = l g) ∧
      ∀ w, w ≠ L.w₀ → ∀ g ∈ L.G w, lamHom (L.π w) lam g = 0

def ExtensionTangentStepOfInputs : Prop := @TestKillsDualCoboundaries p _ → @DeRhamRestrictOpenSubgroup p _ → @TriRed p _ → @LamExt p _ → @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality p _ → @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist p _ → @ArtinGalois.TateSenFontaineInputs.TateWeightUnique p _ → @TriangularDeRhamBaseHypotheses p _ → @AnchoredTestStandardTri p _ → @FamilyFibreDualNumbers p _ → @Hol93D2 p _ → @TangentDerivativeVanishing p _ → @DualExpKernelAnnihilationTri p _ → @DualExpKernelAnnihilationDual p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i) →
      ∀ H' ≤ D.H, IsOpen (H' : Set (Γ p)) → ∀ c ∈ Z1 H' (rW (ρ := ρ) W' (D.ψ i)⁻¹),
        KerExpStar H' (rW (ρ := ρ) W' (D.ψ i)⁻¹) (idem p f (D.top i)) c →
          IsNull 𝒴 H' (D.ψ i)⁻¹ (D.top i) (fun g => (c g : Fin N → A))

def DeRhamTheoremOfTangentInputs : Prop := (∀ (q : ℕ) [Fact q.Prime], @TriangularDeRhamBaseHypotheses q _ ∧ @ExtensionDeRhamAtBaseEmbeddingTri q _ ∧ @ExtensionTangentStepOfInputs q _ ∧ @ExtensionTestsStandardTri q _ ∧
    @ExtensionDeRhamEverywhereTri q _ ∧ @NullClassKilledByDualExpTri q _ ∧ @AnchoredTestStandardTri q _ ∧ @DualExpKernelAnnihilationTri q _ ∧ @TestKillsExpImageTri q _ ∧ @DualExpKernelAnnihilationDual q _ ∧ @DeRhamExtensionNegativeWeights q _ ∧ @CrystallineExtensionPositiveWeights q _ ∧
    @DeRhamSuccessiveExtCrystallineChars q _ ∧ @FamilyFibreDualNumbers q _ ∧ @Hol93D2 q _ ∧ @TangentDerivativeVanishing q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist q _ ∧
    @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _ ∧ @TestKillsDualCoboundaries q _ ∧ @DeRhamRestrictOpenSubgroup q _ ∧ @TriRed q _ ∧ @LamExt q _) → DeRhamFamilyPropositionC
end
end ArtinGalois.DualNumberFamilyDerivative
namespace ArtinGalois.PadicHodgeTateDualityStatements
def TestKillsDualCoboundariesAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.TestKillsDualCoboundaries q _
def DeRhamRestrictAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.DeRhamRestrictOpenSubgroup q _
def TriRedC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.TriRed q _
def LamExtC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.LamExt q _
def TangentStepOfInputsAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.ExtensionTangentStepOfInputs q _
end ArtinGalois.PadicHodgeTateDualityStatements
