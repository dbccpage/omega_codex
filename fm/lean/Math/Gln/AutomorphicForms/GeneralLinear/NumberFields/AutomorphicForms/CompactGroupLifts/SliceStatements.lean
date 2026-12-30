import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.ExistenceOfPlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame

open NumberField Filter Complex RamanujanSelberg
open GaussianFoundations GaussianFoundations.Integers QuaternionForms LanglandsGroupTheory

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

def St_one : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ X : Slices (WeilGroup p × Lie.S3), (∀ k : ℕ+, X.T k = {g | WeilGroup.deg g.1 = (k : ℕ)}) ∧ (∀ k, X.E k 1 = 1) ∧
  ∀ (χ : C(WeilGroup p × Lie.S3, ℂ)) (M : ℂ → ℂ), FactorOf (WeilGroup.Basic p) χ M → ∃ A B : Multiset ℂ, (∀ z ∈ A + B, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧
    (∀ s : ℂ, 0 < s.re → M s = eulerFactorPolynomial B ((p : ℂ) ^ (-s)) / eulerFactorPolynomial A ((p : ℂ) ^ (-s))) ∧ ∀ k : ℕ+, X.E k χ = ps k A - ps k B
def SlicesOverRationals : Prop := ∀ (L : Lin) [World L] [Large L] (Z : Flow) (Θ : Theta L) (N : Cover Θ Z), Equipped L → IsAbsolute N →
  ∃ X : Nat.Primes → Slices Z, ∀ φ : C(Z, ℂ), (∃ d, Automorphic.IsChar d φ) →
    IsLogDerivTerms (fun p j => (X p).E j φ) ∧ ∀ᶠ p in cofinite, ∀ j : ℕ+, (X p).E j φ = φ (frob N p ^ (j : ℕ))
def SlicesOverRationalsImplication : Prop := St_one → SlicesOverRationals
def Sub : Prop := ∀ (L : Lin) [World L] [Large L] (Z : Flow) (Θ : Theta L) (N : Cover Θ Z), Equipped L → ∀ (hA : IsAbsolute N)
  (K : Type) [Field K] [NumberField K] (Λ : Labels N K), ∃ X, Sliced (Link.level hA Λ) X
def St_sub : Prop := SlicesOverRationals → Sub

end GeneralLinearForms.Local
