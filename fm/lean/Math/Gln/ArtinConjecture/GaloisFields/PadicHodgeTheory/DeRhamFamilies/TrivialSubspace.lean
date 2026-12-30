import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.FamilyFibres
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.TriangularDeRhamStatements
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DeRhamExtensionStatements

def DeRhamCriterionTriangular : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 7 ≤ q → ∀ f, 0 < f → ∀ (C : Type) [NormedField C] [NormedAlgebra (Qp q) C]
    (B : Boundary q C) (H : Subgroup (Γ q)) (σ : Type) [Fintype σ] (π : Γ q → σ → ℤ_[q]) (ℓ : σ → ℚ_[q])
    (U : Type) [AddCommGroup U] [Module (Qp q) U] [Module.Finite (Qp q) U] (ρ : Γ q → Module.End (Qp q) U)
    (r n : ℕ) (η : Fin n → Γ q → (Qp q)ˣ),
    IsExt f H → IsHom H π → (∀ g ∈ H, ∑ i, ℓ i * π g i = logEps g) → IsRep H ρ → Tri H ρ η →
    f * r = H.index * Module.finrank (Qp q) U →
    ∃ h : (Chars q σ → Γ q → U) → ZMod f → Fin r → MvPowerSeries σ B.F, (∀ c ν i, Bdd (h c ν i)) ∧
      ∀ χ, ∃ (g : ZMod f → GL (Fin r) B.F) (κ : ℕ → (Γ q → U) →ₗ[Qp q] ZMod f → Fin r → Qp q),
        (∀ᶠ n in atTop, IsGraded H (twist ρ (along π (B.θ ℓ n * χ))) n (κ n)) ∧
        ∀ c, IsFamily H π ρ c → ∀ ν i, B.Takes atTop (∑ j, g ν i j * ev (h c ν j) χ) fun n =>
          algebraMap _ C (κ n (c (B.θ ℓ n * χ)) ν i)

def TriangularDeRhamBaseHypotheses : Prop := DeRhamCriterionTriangular ∧ DeRhamFamilyPropositionB ∧ @ZeroLocusCosetIdentity p _ ∧ DeRhamFamilyPropositionA ∧ @Hol93m p _ ∧ @FamFibreM p _ ∧ @ExpRank p _

section P11
def AnchoredTestStandardTri : Prop := @TriangularDeRhamBaseHypotheses p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A))
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Tri t.L.H (rW (ρ := ρ) W 1) η →
    (∀ τ, ∀ χ ∈ t.L.X τ, ∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) → Anchored t W → Std t W

def DualExpKernelAnnihilationTri : Prop := @TriangularDeRhamBaseHypotheses p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A))
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ) (τ : ZMod f),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Std t W →
    Tri t.L.H (rW (ρ := ρ) W 1) η → DeRhamAt f t.L.H (rW (ρ := ρ) W 1) τ →
    ∀ χ ∈ t.L.X τ, (∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) → (∀ i, Generic t.L.H (ofChar (η i * t.L.μ χ))) →
      ∀ c ∈ Z1 t.L.H (rW (ρ := ρ) W (t.L.μ χ)), KerExpStar t.L.H (rW (ρ := ρ) W (t.L.μ χ)) (idem p f τ) c →
        t.y τ χ (fun g => (c g : Fin N → A)) = 0

def TestKillsExpImageTri : Prop := @TriangularDeRhamBaseHypotheses p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A)) (τ σ' : ZMod f)
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Std t W → σ' ≠ τ →
    Tri t.L.H (rW (ρ := ρ) W 1) η →
    ∀ χ ∈ t.L.X τ, (∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) → ∀ c ∈ Z1 t.L.H (rW (ρ := ρ) W (t.L.μ χ)),
      ImExp t.L.H (rW (ρ := ρ) W (t.L.μ χ)) (idem p f σ') c → t.y τ χ (fun g => (c g : Fin N → A)) = 0
end P11

def NullClassKilledByDualExpTri : Prop := @TriangularDeRhamBaseHypotheses p _ → @DualExpKernelAnnihilationTri p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W : Submodule (Qp p) (Fin N → A))
    (i : Fin N) (τ : ZMod f) (μ : Γ p → (Qp p)ˣ),
    Setting r ρ 𝒴 → Good 𝒴 W → i ∈ D.up → D.IsSpecial i τ μ →
      ∀ b ∈ Z1 D.H (rW (ρ := ρ) W μ), IsNull 𝒴 D.H μ τ (fun g => (b g : Fin N → A)) →
        KerExpStar D.H (rW (ρ := ρ) W μ) (idem p f τ) b

section P122

def ExtensionDeRhamAtBaseEmbeddingTri : Prop := @TriangularDeRhamBaseHypotheses p _ → @DualExpKernelAnnihilationTri p _ → @NullClassKilledByDualExpTri p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i)

def ExtensionTestsStandardTri : Prop := @TriangularDeRhamBaseHypotheses p _ → @AnchoredTestStandardTri p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i) →
    (∀ H' ≤ D.H, IsOpen (H' : Set (Γ p)) → ∀ c ∈ Z1 H' (rW (ρ := ρ) W' (D.ψ i)⁻¹),
        KerExpStar H' (rW (ρ := ρ) W' (D.ψ i)⁻¹) (idem p f (D.top i)) c →
          IsNull 𝒴 H' (D.ψ i)⁻¹ (D.top i) (fun g => (c g : Fin N → A))) →
      ∀ t ∈ 𝒴, Std t W'

def ExtensionDeRhamEverywhereTri : Prop := @TriangularDeRhamBaseHypotheses p _ → @DualExpKernelAnnihilationTri p _ → @TestKillsExpImageTri p _ → @NullClassKilledByDualExpTri p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i) → (∀ t ∈ 𝒴, Std t W') →
      IsDeRham f D.H (rW (ρ := ρ) W' 1)
end P122

end
end ArtinGalois.TriangularDeRhamStatements
