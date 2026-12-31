import Gln.Functoriality.Statements.Statements.CompletedLFunctions.PolesConductorsRootNumbers
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
noncomputable section
namespace CompletedLFunctionResults
open RamanujanSelberg hiding HasInfinitesimalCharacter
open AutomorphicRepresentation
variable (F : Type) [Field F] [NumberField F] (rec : LocalCorrespondence.Rec) (K : Type) [Field K] [NumberField K] [Algebra F K]
def Quotient : Prop := ∀ n (π : Rep F n) a φ (ψ : Fam K n) (A : Aux F) (B : Aux K), π.IsUnitaryCuspidalWithSatake a → π.Rec rec φ → φ.Res ψ →
  ∃ (T : Multiset ℝ) (g : ℂ → ℂ), Differentiable ℂ g ∧ Growth g 0 ∧ (∀ s : ℂ, s.re ≤ 0 ∨ 1 ≤ s.re → g s ≠ 0) ∧
    (∀ s : ℂ, 1 < s.re → ∃ x y, HasCompletedEulerProduct A φ s x ∧ HasCompletedEulerProduct B ψ s y ∧ x ≠ 0 ∧ pol (edge T) s * y = g s * x) ∧
    ∀ t m, m ≤ T.count t ↔ OccursWithMultiplicity m (contra t a) fun v => (TransferCuspidality.zeta F K v).erase 1
def Dedekind : Prop := ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * dedekindZeta F s
def ArtinPole : Prop := ∀ (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (φ : Fam F N) (A : Aux F) (Λ : ℂ → ℂ),
  Continuous ρ → φ.Gal ρ → Meromorphic Λ → (∀ s : ℂ, 1 < s.re → HasCompletedEulerProduct A φ s (Λ s)) →
  meromorphicOrderAt Λ 1 = (-(Module.finrank ℂ (ArtinSatoTate.rep ρ).invariants : ℤ) : ℤ)
def AdjointSymSquareExist : Prop := (∀ n (φ : Fam F n), 0 < n → ∃ ψ : Fam F (n * n - 1), IsAdjointFamily φ ψ) ∧ ∀ φ : Fam F 3, ∃ ψ : Fam F 6, IsSymmetricSquare φ ψ
def ArtinPoleAndDedekindConjecture : Prop := ∀ (F : Type) [Field F] [NumberField F], ArtinPole F ∧ AdjointSymSquareExist F ∧ (SolubleTowers.Admissible F →
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K → Dedekind F K ∧
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → Quotient F rec K)
end CompletedLFunctionResults
end
