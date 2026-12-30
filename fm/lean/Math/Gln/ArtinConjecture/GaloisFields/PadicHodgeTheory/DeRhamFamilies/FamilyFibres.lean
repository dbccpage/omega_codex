import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.DeRhamExtensionStatements
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies

def FamFibreM : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    0 < f → IsRep L.H ρ → Tri L.H ρ η →
    ∃ (k : ℕ) (cs : Fin k → Chars p σ → Γ p → U), (∀ j, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) (cs j)) ∧
      ∀ χ, (∀ i, ∃ g ∈ L.H, (η i * L.μ χ) g ≠ epsL g) → ∀ c ∈ Z1 L.H (twist ρ (L.μ χ)),
        ∃ a : Fin k → Qp p, c - ∑ j, a j • cs j χ ∈ B1 L.H (twist ρ (L.μ χ))

def ZeroLocusCosetIdentity : Prop :=
  ∀ (f : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C]
    (σ : Type) [Fintype σ] (L : Layer p f σ) (J : Set (ZMod f)) (χ₀ : Chars p σ) (V : Set (Chars p σ)),
    0 < f → J ≠ .univ → V ⊆ L.coset J χ₀ →
    (∀ r : ℝ, 0 < r → r < 1 → ∃ (M : ℕ) (a : Fin M → MvPowerSeries σ C), (∀ i, ConvOn r (a i)) ∧
      ∀ χ ∈ L.coset J χ₀ ∩ ball r, (χ ∈ V ↔ ∀ i, ev (a i) χ = 0)) →
    (∀ χ ∈ L.coset J χ₀, ∃ θ : Chars p σ, IsOfFinOrder θ ∧ θ * χ ∈ V) → V = L.coset J χ₀

def Hol93m : Prop :=
  ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (U : Type) [AddCommGroup U] [Module (Qp p) U]
    [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (J : Set (ZMod f)) (χ₀ : Chars p σ) (r : ℝ)
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    0 < f → IsRep L.H ρ → Tri L.H ρ η →
    (∀ χ ∈ L.coset J χ₀, ∀ i, ∃ g ∈ L.H, (η i * L.μ χ) g ≠ epsL g) → 0 < r → r < 1 →
    (∀ τ ∈ J, ∃ (M : ℕ) (q : Chars p σ → (Γ p → U) →ₗ[Qp p] Fin M → Qp p),
      (∀ χ ∈ L.coset J χ₀ ∩ ball r, ∀ c ∈ Z1 L.H (twist ρ (L.μ χ)),
        (q χ c = 0 ↔ KerExpStar L.H (twist ρ (L.μ χ)) (idem p f τ) c)) ∧
      ∀ c, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) c → ∀ j, ∃ a : MvPowerSeries σ (Qp p), ConvOn r a ∧
        (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ m, a.coeff m ∈ E) ∧
        ∀ χ ∈ L.coset J χ₀ ∩ ball r, q χ (c χ) j = ev a χ) ∧
    (∀ τ ∈ J, ∃ (m m' : ℕ) (cs : Fin m → Chars p σ → Γ p → U) (hs : Fin m' → Fin m → MvPowerSeries σ (Qp p)),
      (∀ l, IsFamily L.H (L.π L.w₀) (twist ρ L.μ₀) (cs l)) ∧ (∀ k l, ConvOn r (hs k l)) ∧
      (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ k l m, (hs k l).coeff m ∈ E) ∧
      ∀ χ ∈ L.coset J χ₀ ∩ ball r,
        (∀ k, ImExp L.H (twist ρ (L.μ χ)) (idem p f τ) (∑ l, ev (hs k l) χ • cs l χ)) ∧
        ∀ c ∈ Z1 L.H (twist ρ (L.μ χ)), ImExp L.H (twist ρ (L.μ χ)) (idem p f τ) c →
          ∃ a : Fin m' → Qp p, c - ∑ k, a k • ∑ l, ev (hs k l) χ • cs l χ ∈ B1 L.H (twist ρ (L.μ χ)))

def DeRhamBaseHypotheses : Prop := DeRhamFamilyTheorem ∧ DeRhamFamilyPropositionB ∧ @ZeroLocusCosetIdentity p _ ∧ DeRhamFamilyPropositionA ∧ @Hol93m p _ ∧ @FamFibreM p _ ∧ @ExpRank p _

section P11
def AnchoredTestStandard : Prop := @DeRhamBaseHypotheses p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A))
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Tri t.L.H (rW (ρ := ρ) W 1) η →
    (∀ τ, ∀ χ ∈ t.L.X τ, ∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) → Anchored t W → Std t W

def DualExpKernelAnnihilation : Prop := @DeRhamBaseHypotheses p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A))
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ) (τ : ZMod f),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Std t W →
    Tri t.L.H (rW (ρ := ρ) W 1) η → DeRhamAt f t.L.H (rW (ρ := ρ) W 1) τ →
    ∀ χ ∈ t.L.X τ, (∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) → (∀ i, Generic t.L.H (ofChar (η i * t.L.μ χ))) →
      ∀ c ∈ Z1 t.L.H (rW (ρ := ρ) W (t.L.μ χ)), KerExpStar t.L.H (rW (ρ := ρ) W (t.L.μ χ)) (idem p f τ) c →
        t.y τ χ (fun g => (c g : Fin N → A)) = 0

def TestKillsExpImage : Prop := @DeRhamBaseHypotheses p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A)) (τ σ' : ZMod f)
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Std t W → σ' ≠ τ →
    Tri t.L.H (rW (ρ := ρ) W 1) η →
    ∀ χ ∈ t.L.X τ, (∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) → ∀ c ∈ Z1 t.L.H (rW (ρ := ρ) W (t.L.μ χ)),
      ImExp t.L.H (rW (ρ := ρ) W (t.L.μ χ)) (idem p f σ') c → t.y τ χ (fun g => (c g : Fin N → A)) = 0
end P11

def NullClassKilledByDualExp : Prop := @DeRhamBaseHypotheses p _ → @DualExpKernelAnnihilation p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W : Submodule (Qp p) (Fin N → A))
    (i : Fin N) (τ : ZMod f) (μ : Γ p → (Qp p)ˣ),
    Setting r ρ 𝒴 → Good 𝒴 W → i ∈ D.up → D.IsSpecial i τ μ →
      ∀ b ∈ Z1 D.H (rW (ρ := ρ) W μ), IsNull 𝒴 D.H μ τ (fun g => (b g : Fin N → A)) →
        KerExpStar D.H (rW (ρ := ρ) W μ) (idem p f τ) b

section P122

def ExtensionDeRhamAtBaseEmbedding : Prop := @DeRhamBaseHypotheses p _ → @DualExpKernelAnnihilation p _ → @NullClassKilledByDualExp p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i)

def ExtensionTestsStandard : Prop := @DeRhamBaseHypotheses p _ → @AnchoredTestStandard p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i) →
    (∀ H' ≤ D.H, IsOpen (H' : Set (Γ p)) → ∀ c ∈ Z1 H' (rW (ρ := ρ) W' (D.ψ i)⁻¹),
        KerExpStar H' (rW (ρ := ρ) W' (D.ψ i)⁻¹) (idem p f (D.top i)) c →
          IsNull 𝒴 H' (D.ψ i)⁻¹ (D.top i) (fun g => (c g : Fin N → A))) →
      ∀ t ∈ 𝒴, Std t W'

def ExtensionDeRhamEverywhere : Prop := @DeRhamBaseHypotheses p _ → @DualExpKernelAnnihilation p _ → @TestKillsExpImage p _ → @NullClassKilledByDualExp p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) (D : Seed p f N)
    (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A] (r : A →ₐ[Qp p] Qp p)
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (𝒴 : Set (Test B D ρ)) (W W' : Submodule (Qp p) (Fin N → A)) (i : Fin N),
    StepHyp r ρ 𝒴 W W' i → DeRhamAt f D.H (rW (ρ := ρ) W' 1) (D.top i) → (∀ t ∈ 𝒴, Std t W') →
      IsDeRham f D.H (rW (ρ := ρ) W' 1)
end P122

end
end ArtinGalois.DeRhamExtensionStatements
