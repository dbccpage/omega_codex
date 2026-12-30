import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.PadicLogarithm
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TateCohomology
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.PadicLogIdentityTheorem
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements

def PadicLogPow : Prop :=
  ∀ (χ : Multiplicative ℤ_[p] →ₜ* (Qp p)ˣ) (a : ℤ_[p]),
    padicLogarithm ((χ (.ofAdd a) : (Qp p)ˣ) : Qp p) = ((a : ℚ_[p]) : Qp p) * padicLogarithm ((χ (.ofAdd 1) : (Qp p)ˣ) : Qp p)

def InE {σ : Type} (E : IntermediateField ℚ_[p] (Qp p)) (χ : Chars p σ) : Prop := ∀ i, coord χ i ∈ E

def IdZ : Prop :=
  ∀ (f : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C]
    (σ : Type) [Fintype σ] (L : Layer p f σ) (J : Set (ZMod f)) (χ₀ : Chars p σ) (y : Chars p σ → C),
    0 < f → J ≠ .univ → HolOn (L.coset J χ₀) y →
    ∀ (E : IntermediateField ℚ_[p] (Qp p)), FiniteDimensional ℚ_[p] E → ∀ χ₁ ∈ L.coset J χ₀, InE E χ₁ →
      (∃ ε : ℝ, 0 < ε ∧ ∀ χ ∈ L.coset J χ₀, InE E χ → (∀ i, ‖coord χ i - coord χ₁ i‖ < ε) → y χ = 0) →
        ∀ χ ∈ L.coset J χ₀, y χ = 0

def IdentityTheoremAnalyticSubset : Prop :=
  ∀ (f : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C]
    (σ : Type) [Fintype σ] (L : Layer p f σ) (J : Set (ZMod f)) (χ₀ : Chars p σ) (V : Set (Chars p σ)),
    0 < f → J ≠ .univ → V ⊆ L.coset J χ₀ →
    (∀ r : ℝ, 0 < r → r < 1 → ∃ (M : ℕ) (a : Fin M → MvPowerSeries σ C), (∀ i, ConvOn r (a i)) ∧
      ∀ χ ∈ L.coset J χ₀ ∩ ball r, (χ ∈ V ↔ ∀ i, ev (a i) χ = 0)) →
    ∀ (E : IntermediateField ℚ_[p] (Qp p)), FiniteDimensional ℚ_[p] E → ∀ χ₁ ∈ L.coset J χ₀, InE E χ₁ →
      (∃ ε : ℝ, 0 < ε ∧ ∀ χ ∈ L.coset J χ₀, InE E χ → (∀ i, ‖coord χ i - coord χ₁ i‖ < ε) → χ ∈ V) →
        V = L.coset J χ₀

def IdentityTheoremOfPadicLog : Prop := (∀ (q : ℕ) [Fact q.Prime], @PadicLogMulPrincipalUnits q _ ∧ @PadicLogPow q _ ∧ @WtZero q _ ∧ @Kummer6 q _ ∧
    @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _) → ∀ (q : ℕ) [Fact q.Prime], @IdZ q _ ∧ @IdentityTheoremAnalyticSubset q _

def CosetIdentityOfIdentityTheorem : Prop := (∀ (q : ℕ) [Fact q.Prime], @IdZ q _ ∧ @PadicLogMulPrincipalUnits q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _) → DeRhamFamilyPropositionB

def ZeroLocusIdentityOfIdentityThm : Prop := (∀ (q : ℕ) [Fact q.Prime], @IdentityTheoremAnalyticSubset q _ ∧ @PadicLogMulPrincipalUnits q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _) →
  ∀ (q : ℕ) [Fact q.Prime], @ZeroLocusCosetIdentity q _
end
end ArtinGalois.PadicLogIdentityTheorem
namespace ArtinGalois.PadicHodgeTateDualityStatements
def PadicLogPowAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.PadicLogIdentityTheorem.PadicLogPow q _
end ArtinGalois.PadicHodgeTateDualityStatements
