import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.Assembly
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.PadicLogIdentityTheorem
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements

def WtLog : Prop := ∀ (σ : Type) [Fintype σ] (π : Γ p → σ → ℤ_[p]) (H : Subgroup (Γ p)) (χ : Chars p σ) (s : Γ p),
  IsOpen (H : Set (Γ p)) → IsHom H π →
    wt (along π χ) s = wtHom (lamHom π fun i => padicLogarithm (coord χ i + 1)) s

def LocId : Prop := ∀ (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C] (σ : Type) [Fintype σ]
  (r : ℝ) (a : MvPowerSeries σ C) (E : IntermediateField ℚ_[p] (Qp p)) (χ₁ : Chars p σ), 0 < r → r < 1 →
  FiniteDimensional ℚ_[p] E → ConvOn r a → χ₁ ∈ ball r → InE E χ₁ →
  (∃ ε : ℝ, 0 < ε ∧ ∀ χ : Chars p σ, InE E χ → (∀ i, ‖coord χ i - coord χ₁ i‖ < ε) → ev a χ = 0) → ∀ m, a m = 0

def WeightSpaceBallConnected : Prop := ∀ (f : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C]
  (σ : Type) [Fintype σ] (L : Layer p f σ) (J : Set (ZMod f)) (χ₀ : Chars p σ) (E : IntermediateField ℚ_[p] (Qp p)),
  0 < f → J ≠ .univ → FiniteDimensional ℚ_[p] E →
  (∀ (w : L.W) (x : Qp p), (∀ g ∈ L.G w, g x = x) → ∀ s : Γ p, s x ∈ E) →
  ∀ χ₁ ∈ L.coset J χ₀, InE E χ₁ → ∀ r : ℝ, 0 < r → r < 1 → χ₁ ∈ ball r →
    ∃ r' : ℝ, r ≤ r' ∧ r' < 1 ∧ ∀ a : MvPowerSeries σ C, ConvOn r' a →
      (∃ ε : ℝ, 0 < ε ∧ ∀ χ ∈ L.coset J χ₀, InE E χ → (∀ i, ‖coord χ i - coord χ₁ i‖ < ε) → ev a χ = 0) →
        ∀ χ ∈ L.coset J χ₀ ∩ ball r, ev a χ = 0

def ConnectednessOfWeightLog : Prop := (∀ (q : ℕ) [Fact q.Prime], @WtLog q _ ∧ @LocId q _ ∧ @WtZero q _ ∧ @Kummer6 q _ ∧
    @PadicLogMulPrincipalUnits q _ ∧ @PadicLogPow q _ ∧ @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _) → ∀ (q : ℕ) [Fact q.Prime], @WeightSpaceBallConnected q _

def IdentityTheoremOfConnectedness : Prop := (∀ (q : ℕ) [Fact q.Prime], @WeightSpaceBallConnected q _) → ∀ (q : ℕ) [Fact q.Prime], @IdentityTheoremCosetConjugates q _ ∧ @IdentityTheoremSubsetConjugates q _
end
end ArtinGalois.PadicLogIdentityTheorem
namespace ArtinGalois.PadicHodgeTateDualityStatements
def WtLogC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.PadicLogIdentityTheorem.WtLog q _
def LocIdC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.PadicLogIdentityTheorem.LocId q _
end ArtinGalois.PadicHodgeTateDualityStatements
