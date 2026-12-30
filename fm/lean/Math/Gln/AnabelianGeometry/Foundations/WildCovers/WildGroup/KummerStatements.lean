import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.Characters
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.PadicAnalysis.CanonicalCurveBranches

namespace PadicSections
namespace Y

open PadicSections.B

section S7Kum
variable {q : ℕ} [Fact q.Prime]

def KummerTrivialProductIsPower {P M : Type} [Group P] [CommGroup M] {d : ℕ} (N : ℕ) (κ : Fin d → P →* M)
    (b : Fin d → ℂ_[q]) (Em : Subfield ℂ_[q]) : Prop :=
  ∀ n : Fin d → ℤ, (∀ σ, CharacterPowerProduct κ n σ = 1) → ∃ β ∈ Em, β ^ N = ∏ i, b i ^ n i

def ReciprocityAtZeros {d : ℕ} (N M0 : ℕ) (b a : Fin d → ℂ_[q]) (K2 Em : Subfield ℂ_[q]) : Prop :=
  ∀ i, b i ≠ 0 ∧ a i ∈ K2 ∧ ‖a i - 1‖ < 1 ∧ ∃ β ∈ Em, b i ^ M0 = a i * β ^ N

def KummerClassOfPowerAnnihilated (N D : ℕ) (ψ : ℂ_[q] ≃+* ℂ_[q]) (r : Fin D → ℤ) (K2μ Em : Subfield ℂ_[q]) :
    Prop :=
  ∀ α ∈ K2μ, α ≠ 0 → (∃ β ∈ Em, β ^ N = α) →
    ∃ β ∈ K2μ, β ^ N = ∏ s : Fin D, (ψ ^ (s : ℕ)) α ^ r s

def PrincipalUnitCohomologyBound (N c0 : ℕ) (K2 K2μ : Subfield ℂ_[q]) : Prop :=
  ∀ α ∈ K2, ‖α - 1‖ < 1 → (∃ β ∈ K2μ, β ^ N = α) →
    ∃ γ ∈ K2, ‖γ - 1‖ < 1 ∧ γ ^ N = α ^ (q ^ c0)

def IsBoundedEquivariantLog (Lg : ℂ_[q] → ℂ_[q]) (ψ : ℂ_[q] ≃+* ℂ_[q]) (K2 : Subfield ℂ_[q]) (c3 : ℤ) : Prop :=
  (∀ a b : ℂ_[q], ‖a - 1‖ < 1 → ‖b - 1‖ < 1 → Lg (a * b) = Lg a + Lg b) ∧
  (∀ a : ℂ_[q], ‖a - 1‖ < 1 → Lg (ψ a) = ψ (Lg a)) ∧
  (∀ γ ∈ K2, ‖γ - 1‖ < 1 → ‖Lg γ‖ ≤ (q : ℝ) ^ c3)

end S7Kum

def KummerBoundFromReciprocity : Prop :=
  ∀ (P M : Type) [Group P] [CommGroup M] (q : ℕ) [Fact q.Prime] (d m M0 v D c0 : ℕ) (c3 : ℤ)
    (κ : Fin d → P →* M) (b a la x : Fin d → ℂ_[q]) (K2 K2μ Em : Subfield ℂ_[q])
    (ψ : ℂ_[q] ≃+* ℂ_[q]) (r : Fin D → ℤ) (rq : Fin D → ℤ_[q]) (Lg : ℂ_[q] → ℂ_[q]),
    K2 ≤ K2μ → K2μ ≤ Em → (∀ z, ‖ψ z‖ = ‖z‖) → (∀ z ∈ K2, ψ z ∈ K2) →
    ‖(M0 : ℂ_[q])‖ = (q : ℝ) ^ (-(v : ℤ)) →
    KummerTrivialProductIsPower (q ^ m) κ b Em → ReciprocityAtZeros (q ^ m) M0 b a K2 Em →
    KummerClassOfPowerAnnihilated (q ^ m) D ψ r K2μ Em → PrincipalUnitCohomologyBound (q ^ m) c0 K2 K2μ → IsBoundedEquivariantLog Lg ψ K2 c3 →
    (∀ i, Lg (a i) = (M0 : ℂ_[q]) * la i) →
    (∀ s, ((r s : ℤ_[q]) - rq s) ∈ Ideal.span {(q : ℤ_[q]) ^ m}) →
    (∀ i, x i = ∑ s : Fin D, PadicIntToPadicComplex₇ (rq s) * (ψ ^ (s : ℕ)) (la i)) →
    CharacterKummerBound q κ x ((m : ℤ) - ((c0 : ℤ) + c3 + v))

end Y
end PadicSections
