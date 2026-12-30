import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.Statement
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TateCohomology
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.DualNumberFamilyDerivative
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements ArtinGalois.TriangularDeRhamStatements ArtinGalois.DualNumberDeRhamStep

def DerFamE {U : Type} [AddCommGroup U] [Module (Qp p) U] {σ : Type} (H : Subgroup (Γ p)) (lam : σ → Qp p)
    (c : Chars p σ → Γ p → U) (χ : Chars p σ) (c' : Γ p → U) : Prop :=
  ∀ g ∈ H, ∀ (φ : Module.Dual (Qp p) U) (a : MvPowerSeries σ (Qp p)), Bdd a →
    (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ m, a m ∈ E) →
    (∀ χ', φ (c χ' g) = ev a χ') → φ (c' g) = ev (logDirectionalDerivative lam a) χ

def FamilyFibreDualNumbers : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ)
    (χ : Chars p σ) (lam : σ → Qp p), 0 < f → IsRep L.H ρ → Tri L.H ρ η →
    (∀ i, ∃ g ∈ L.H, (η i * L.μ χ) g ≠ epsL g) →
      ∀ b ∈ Z1 L.H (dn ρ (L.μ χ) (lamHom (L.π L.w₀) lam)), ∃ (k : ℕ) (cs : Fin k → Chars p σ → Γ p → U)
        (cs' : Fin k → Γ p → U) (s s' : Fin k → Qp p),
        (∀ j, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) (cs j)) ∧ (∀ j, DerFamE L.H lam (cs j) χ (cs' j)) ∧
        b - (fun g => (∑ j, s j • cs j χ g, ∑ j, (s' j • cs j χ g + s j • cs' j g))) ∈
          B1 L.H (dn ρ (L.μ χ) (lamHom (L.π L.w₀) lam))

section
variable {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {f N : ℕ} {A : Type} [CommRing A] [Algebra (Qp p) A]
  {B : Boundary p C} {D : Seed p f N} {ρ : Γ p → Matrix (Fin N) (Fin N) A}
def IsTestDerivativeAlong (t : Test B D ρ) (τ : ZMod f) (c : Chars p t.σ → Γ p → Fin N → A) (lam : t.σ → Qp p) (χ : Chars p t.σ)
    (v' : A ⊗[Qp p] C) : Prop :=
  ∀ (φ : Module.Dual (Qp p) A) (r : ℝ) (a : MvPowerSeries t.σ C), 0 < r → r < 1 → ConvOn r a → χ ∈ ball r →
    (∀ χ' ∈ t.L.X τ ∩ ball r, comp φ (t.y τ χ' (c χ')) = ev a χ') →
      comp φ v' = ev (logDirectionalDerivative (fun i => algebraMap (Qp p) C (lam i)) a) χ
end

def Hol93D2 : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (τ : ZMod f) (χ₀ : Chars p σ) (r : ℝ)
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ), 0 < f → IsRep L.H ρ → Tri L.H ρ η → 0 < r → r < 1 →
    ∃ (M : ℕ) (q : Chars p σ → (Γ p → U) →ₗ[Qp p] Fin M → Qp p),
      (∀ χ ∈ L.coset {τ} χ₀ ∩ ball r, ∀ c ∈ Z1 L.H (twist ρ (L.μ χ)),
        (q χ c = 0 ↔ KerExpStar L.H (twist ρ (L.μ χ)) (idem p f τ) c)) ∧
      (∀ c, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) c → ∀ i, ∃ a : MvPowerSeries σ (Qp p), ConvOn r a ∧
        (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ m, a m ∈ E) ∧
        ∀ χ ∈ L.coset {τ} χ₀ ∩ ball r, q χ (c χ) i = ev a χ) ∧
      ∀ χ ∈ L.coset {τ} χ₀ ∩ ball r, ∀ lam, Tangent L τ lam → ∀ (k : ℕ) (cs : Fin k → Chars p σ → Γ p → U)
        (cs' : Fin k → Γ p → U) (s s' : Fin k → Qp p) (a : Fin k → Fin M → MvPowerSeries σ (Qp p)),
        (∀ j, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) (cs j)) → (∀ j, DerFamE L.H lam (cs j) χ (cs' j)) →
        (∀ j i, ConvOn r (a j i) ∧ (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ m, (a j i) m ∈ E) ∧ ∀ χ' ∈ L.coset {τ} χ₀ ∩ ball r, q χ' (cs j χ') i = ev (a j i) χ') →
        (KerExpStar L.H (dn ρ (L.μ χ) (lamHom (L.π L.w₀) lam)) (idem p f τ)
            (fun g => (∑ j, s j • cs j χ g, ∑ j, (s' j • cs j χ g + s j • cs' j g))) ↔
          (∑ j, s j • q χ (cs j χ) = 0 ∧ ∀ i, ∑ j, (s' j * q χ (cs j χ) i + s j * ev (logDirectionalDerivative lam (a j i)) χ) = 0))

def TangentDerivativeVanishing : Prop :=
  ∀ (f : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C] (σ : Type) [Fintype σ]
    (L : Layer p f σ) (τ : ZMod f) (r : ℝ) (a : MvPowerSeries σ C) (lam : σ → Qp p), 0 < f → 0 < r → r < 1 →
    ConvOn r a → Tangent L τ lam → (∀ χ ∈ L.X τ ∩ ball r, ev a χ = 0) →
      ∀ χ ∈ L.X τ ∩ ball r, ev (logDirectionalDerivative (fun i => algebraMap (Qp p) C (lam i)) a) χ = 0

def DualExpKernelAnnihilationDual : Prop := @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality p _ → @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist p _ → @ArtinGalois.TateSenFontaineInputs.TateWeightUnique p _ → @TriangularDeRhamBaseHypotheses p _ → @FamilyFibreDualNumbers p _ → @Hol93D2 p _ → @TangentDerivativeVanishing p _ → @ArtinGalois.TriangularDeRhamStatements.DualExpKernelAnnihilationTri p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A))
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ) (τ : ZMod f),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Std t W →
    Tri t.L.H (rW (ρ := ρ) W 1) η → DeRhamAt f t.L.H (rW (ρ := ρ) W 1) τ →
    ∀ χ ∈ t.L.X τ, (∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) → (∀ i, Generic t.L.H (ofChar (η i * t.L.μ χ))) →
    ∀ lam, Tangent t.L τ lam → ∀ (k : ℕ) (cs : Fin k → Chars p t.σ → Γ p → W) (cs' : Fin k → Γ p → W)
      (s s' : Fin k → Qp p) (v' : Fin k → A ⊗[Qp p] C),
      (∀ j, IsFamily t.L.H (t.L.π t.L.w₀) (rW (ρ := ρ) W t.L.μ₀) (cs j)) →
      (∀ j, DerFamE t.L.H lam (cs j) χ (cs' j)) →
      (∀ j, IsTestDerivativeAlong t τ (fun χ' g => (cs j χ' g : Fin N → A)) lam χ (v' j)) →
      KerExpStar t.L.H (dn (rW (ρ := ρ) W 1) (t.L.μ χ) (lamHom (t.L.π t.L.w₀) lam)) (idem p f τ)
        (fun g => (∑ j, s j • cs j χ g, ∑ j, (s' j • cs j χ g + s j • cs' j g))) →
      ∑ j, s j • t.y τ χ (fun g => (cs j χ g : Fin N → A)) = 0 ∧
        ∑ j, (s' j • t.y τ χ (fun g => (cs j χ g : Fin N → A)) + s j • v' j) = 0
def ExtensionTangentStepDual : Prop := @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality p _ → @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist p _ → @ArtinGalois.TateSenFontaineInputs.TateWeightUnique p _ → @TriangularDeRhamBaseHypotheses p _ → @AnchoredTestStandardTri p _ → @FamilyFibreDualNumbers p _ → @Hol93D2 p _ → @TangentDerivativeVanishing p _ → @DualExpKernelAnnihilationTri p _ → @DualExpKernelAnnihilationDual p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i) →
      ∀ H' ≤ D.H, IsOpen (H' : Set (Γ p)) → ∀ c ∈ Z1 H' (rW (ρ := ρ) W' (D.ψ i)⁻¹),
        KerExpStar H' (rW (ρ := ρ) W' (D.ψ i)⁻¹) (idem p f (D.top i)) c →
          IsNull 𝒴 H' (D.ψ i)⁻¹ (D.top i) (fun g => (c g : Fin N → A))

def DeRhamTheoremOfExtensionSteps : Prop := (∀ (q : ℕ) [Fact q.Prime], @TriangularDeRhamBaseHypotheses q _ ∧ @ExtensionDeRhamAtBaseEmbeddingTri q _ ∧ @ExtensionTangentStepDual q _ ∧ @ExtensionTestsStandardTri q _ ∧
    @ExtensionDeRhamEverywhereTri q _ ∧ @NullClassKilledByDualExpTri q _ ∧ @AnchoredTestStandardTri q _ ∧ @DualExpKernelAnnihilationTri q _ ∧ @TestKillsExpImageTri q _ ∧ @DualExpKernelAnnihilationDual q _ ∧ @DeRhamExtensionNegativeWeights q _ ∧ @CrystallineExtensionPositiveWeights q _ ∧
    @DeRhamSuccessiveExtCrystallineChars q _ ∧ @FamilyFibreDualNumbers q _ ∧ @Hol93D2 q _ ∧ @TangentDerivativeVanishing q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist q _ ∧
    @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _) → DeRhamFamilyPropositionC
end
end ArtinGalois.DualNumberFamilyDerivative
namespace ArtinGalois.PadicHodgeTateDualityStatements
def DualExpKernelDualAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.DualExpKernelAnnihilationDual q _
def HolomorphyDualNumbersAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.Hol93D2 q _
def TangentDirectionAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.TangentDerivativeVanishing q _
def ExtensionTangentStepAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.ExtensionTangentStepDual q _
def FamilyFibreDualNumbersAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.FamilyFibreDualNumbers q _
def HolomorphyOfTateInputsAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality q _ → @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist q _ → @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _ → @ArtinGalois.TateSenFontaineInputs.FundamentalExactSequenceAlgebraic q _ → @ArtinGalois.DeRhamExtensionStatements.FamFibreM q _ → @ArtinGalois.DeRhamExtensionStatements.Hol93m q _
end ArtinGalois.PadicHodgeTateDualityStatements
