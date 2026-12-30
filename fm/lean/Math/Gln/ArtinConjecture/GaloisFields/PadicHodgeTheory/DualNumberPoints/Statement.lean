import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.Tangent
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TrivialSubspace
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.DualNumberDeRhamStep
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements ArtinGalois.TriangularDeRhamStatements

section
variable {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {f N : ℕ} {A : Type} [CommRing A] [Algebra (Qp p) A]
  {B : Boundary p C} {D : Seed p f N} {ρ : Γ p → Matrix (Fin N) (Fin N) A}

def IsDirectionalDerivativeAtCharacter (t : Test B D ρ) (τ : ZMod f) (c : Chars p t.σ → Γ p → Fin N → A) (lam : t.σ → Qp p) (χ : Chars p t.σ)
    (v' : A ⊗[Qp p] C) : Prop :=
  ∀ (φ : Module.Dual (Qp p) A) (r : ℝ) (a : MvPowerSeries t.σ C), ConvOn r a → χ ∈ ball r →
    (∀ χ' ∈ t.L.X τ ∩ ball r, comp φ (t.y τ χ' (c χ')) = ev a χ') →
      comp φ v' = ev (logDirectionalDerivative (fun i => algebraMap (Qp p) C (lam i)) a) χ
end

def SuccessiveExtTwistDualNumbers : Prop := @TriangularDeRhamBaseHypotheses p _ → @FamFibreD p _ → @Hol93D p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A))
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ) (τ : ZMod f),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Std t W →
    Tri t.L.H (rW (ρ := ρ) W 1) η → DeRhamAt f t.L.H (rW (ρ := ρ) W 1) τ →
    ∀ χ ∈ t.L.X τ, (∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) → (∀ i, Generic t.L.H (ofChar (η i * t.L.μ χ))) →
    ∀ lam, Tangent t.L τ lam → ∀ (k : ℕ) (cs : Fin k → Chars p t.σ → Γ p → W) (cs' : Fin k → Γ p → W)
      (s s' : Fin k → Qp p) (v' : Fin k → A ⊗[Qp p] C),
      (∀ j, IsFamily t.L.H (t.L.π t.L.w₀) (rW (ρ := ρ) W t.L.μ₀) (cs j)) →
      (∀ j, DerFam t.L.H lam (cs j) χ (cs' j)) →
      (∀ j, IsDirectionalDerivativeAtCharacter t τ (fun χ' g => (cs j χ' g : Fin N → A)) lam χ (v' j)) →
      KerExpStar t.L.H (dn (rW (ρ := ρ) W 1) (t.L.μ χ) (lamHom (t.L.π t.L.w₀) lam)) (idem p f τ)
        (fun g => (∑ j, s j • cs j χ g, ∑ j, (s' j • cs j χ g + s j • cs' j g))) →
      ∑ j, s j • t.y τ χ (fun g => (cs j χ g : Fin N → A)) = 0 ∧
        ∑ j, (s' j • t.y τ χ (fun g => (cs j χ g : Fin N → A)) + s j • v' j) = 0

def DualExpKernelNullDualNumbers : Prop := @TriangularDeRhamBaseHypotheses p _ → @AnchoredTestStandardTri p _ → @FamFibreD p _ → @Hol93D p _ → @SuccessiveExtTwistDualNumbers p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i) →
      ∀ H' ≤ D.H, IsOpen (H' : Set (Γ p)) → ∀ c ∈ Z1 H' (rW (ρ := ρ) W' (D.ψ i)⁻¹),
        KerExpStar H' (rW (ρ := ρ) W' (D.ψ i)⁻¹) (idem p f (D.top i)) c →
          IsNull 𝒴 H' (D.ψ i)⁻¹ (D.top i) (fun g => (c g : Fin N → A))

def DualNumberExtensionHypotheses : Prop := (∀ (q : ℕ) [Fact q.Prime], @TriangularDeRhamBaseHypotheses q _ ∧ @ExtensionDeRhamAtBaseEmbeddingTri q _ ∧ @DualExpKernelNullDualNumbers q _ ∧ @ExtensionTestsStandardTri q _ ∧
    @ExtensionDeRhamEverywhereTri q _ ∧ @NullClassKilledByDualExpTri q _ ∧ @AnchoredTestStandardTri q _ ∧ @DualExpKernelAnnihilationTri q _ ∧ @TestKillsExpImageTri q _ ∧ @SuccessiveExtTwistDualNumbers q _ ∧ @DeRhamExtensionNegativeWeights q _ ∧ @CrystallineExtensionPositiveWeights q _ ∧
    @DeRhamSuccessiveExtCrystallineChars q _ ∧ @FamFibreD q _ ∧ @Hol93D q _) → DeRhamFamilyPropositionC
end
end ArtinGalois.DualNumberDeRhamStep
