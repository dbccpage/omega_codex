import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.FiniteFreeResolution
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped Classical
namespace ArtinGalois.ArithmeticCellResolution
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
def CellRes (G : Type) [Group G] (q : ℕ) : Prop :=
  ∃ (C : Type) (_ : MulAction G C) (dim : C → ℕ) (B : Finset C) (d : C → (C →₀ ℂ)),
    (∀ (γ : G) (c : C), γ • c = c → γ = 1) ∧
    (∀ (γ : G) (c : C), dim (γ • c) = dim c) ∧
    (∀ c : C, dim c ≤ q + 1 → ∃ γ : G, ∃ b ∈ B, c = γ • b) ∧
    (∀ (γ : G) (c : C), d (γ • c) = (d c).mapDomain (γ • ·)) ∧
    (∀ c : C, ∀ c' ∈ (d c).support, dim c' + 1 = dim c) ∧
    (∀ c : C, Finsupp.linearCombination ℂ d (d c) = 0) ∧
    (∀ c : C, dim c = 1 → ((d c).sum fun _ a => a) = 0) ∧
    (∃ c : C, dim c = 0) ∧
    (∀ z : C →₀ ℂ, (∀ c ∈ z.support, dim c = 0) → (z.sum fun _ a => a) = 0 →
      ∃ w : C →₀ ℂ, (∀ c ∈ w.support, dim c = 1) ∧ Finsupp.linearCombination ℂ d w = z) ∧
    (∀ n, 1 ≤ n → n ≤ q → ∀ z : C →₀ ℂ, (∀ c ∈ z.support, dim c = n) → Finsupp.linearCombination ℂ d z = 0 →
      ∃ w : C →₀ ℂ, (∀ c ∈ w.support, dim c = n + 1) ∧ Finsupp.linearCombination ℂ d w = z)
def ArithCells : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∀ (a : FiniteAdelicGeneralLinear₂ K N) (q : ℕ), CellRes (ArtinGalois.ArithmeticCohomologyFiniteness.Gam X.U a) q
def ArithCellsJ : Prop := ArithCells → ArtinGalois.ArithmeticFiniteResolution.ArithRes
end ArtinGalois.ArithmeticCellResolution
