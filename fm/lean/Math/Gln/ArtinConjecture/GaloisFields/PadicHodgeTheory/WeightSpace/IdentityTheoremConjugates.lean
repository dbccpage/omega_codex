import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.IdentityTheorem
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.PadicLogIdentityTheorem
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements

def IdentityTheoremCosetConjugates : Prop :=
  ∀ (f : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C]
    (σ : Type) [Fintype σ] (L : Layer p f σ) (J : Set (ZMod f)) (χ₀ : Chars p σ) (y : Chars p σ → C),
    0 < f → J ≠ .univ → HolOn (L.coset J χ₀) y →
    ∀ (E : IntermediateField ℚ_[p] (Qp p)), FiniteDimensional ℚ_[p] E → (∀ (w : L.W) (x : Qp p), (∀ g ∈ L.G w, g x = x) → ∀ s : Γ p, s x ∈ E) → ∀ χ₁ ∈ L.coset J χ₀, InE E χ₁ →
      (∃ ε : ℝ, 0 < ε ∧ ∀ χ ∈ L.coset J χ₀, InE E χ → (∀ i, ‖coord χ i - coord χ₁ i‖ < ε) → y χ = 0) →
        ∀ χ ∈ L.coset J χ₀, y χ = 0

def IdentityTheoremSubsetConjugates : Prop :=
  ∀ (f : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C]
    (σ : Type) [Fintype σ] (L : Layer p f σ) (J : Set (ZMod f)) (χ₀ : Chars p σ) (V : Set (Chars p σ)),
    0 < f → J ≠ .univ → V ⊆ L.coset J χ₀ →
    (∀ r : ℝ, 0 < r → r < 1 → ∃ (M : ℕ) (a : Fin M → MvPowerSeries σ C), (∀ i, ConvOn r (a i)) ∧
      ∀ χ ∈ L.coset J χ₀ ∩ ball r, (χ ∈ V ↔ ∀ i, ev (a i) χ = 0)) →
    ∀ (E : IntermediateField ℚ_[p] (Qp p)), FiniteDimensional ℚ_[p] E → (∀ (w : L.W) (x : Qp p), (∀ g ∈ L.G w, g x = x) → ∀ s : Γ p, s x ∈ E) → ∀ χ₁ ∈ L.coset J χ₀, InE E χ₁ →
      (∃ ε : ℝ, 0 < ε ∧ ∀ χ ∈ L.coset J χ₀, InE E χ → (∀ i, ‖coord χ i - coord χ₁ i‖ < ε) → χ ∈ V) →
        V = L.coset J χ₀

def ConjIdentityTheoremOfPadicLog : Prop := (∀ (q : ℕ) [Fact q.Prime], @PadicLogMulPrincipalUnits q _ ∧ @PadicLogPow q _ ∧ @WtZero q _ ∧ @Kummer6 q _ ∧
    @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _) → ∀ (q : ℕ) [Fact q.Prime], @IdentityTheoremCosetConjugates q _ ∧ @IdentityTheoremSubsetConjugates q _

def CosetIdentityOfConjIdentity : Prop := (∀ (q : ℕ) [Fact q.Prime], @IdentityTheoremCosetConjugates q _ ∧ @PadicLogMulPrincipalUnits q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _) → DeRhamFamilyPropositionB

def ZeroLocusIdentityOfConjIdentity : Prop := (∀ (q : ℕ) [Fact q.Prime], @IdentityTheoremSubsetConjugates q _ ∧ @PadicLogMulPrincipalUnits q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _) →
  ∀ (q : ℕ) [Fact q.Prime], @ZeroLocusCosetIdentity q _
end
end ArtinGalois.PadicLogIdentityTheorem
