import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.GrowthDefs
import Gln.GaussianModel.Foundations.Statement.EllipticCurves
import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCovers

open NumberField Filter Complex RamanujanSelberg
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
noncomputable section

namespace GeneralLinearForms.RankTwo
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank)
open GaussianFoundations.EllipticCurves (IsGood angle trace)

variable {K : Type} [Field K] [NumberField K] in
def curveSys (E : WeierstrassCurve K) : Sys K := fun v => {exp (angle E v * I), exp (-(angle E v * I))}

variable (K : Type) [Field K] [NumberField K]
def St_low : Prop := ∀ (L : Lin) [World L] [Large L] (Θ : Theta L), Equipped L → ∀ n : ℕ, (∀ S (τ : Sys K), ∀ m ≤ n, IsCuspidalSystemOfRank S m τ → LanglandsGroupTheory.Represents Θ τ) →
  ∀ γ : Sys K, LanglandsGroupTheory.Represents Θ γ → (∀ᶠ v in cofinite, (γ v).card ≤ n) → IsWeaklyAutomorphic γ
structure St_two : Prop where
  iff : ∀ (L : Lin) [World L] [Large L] (Θ : Theta L), Equipped L → ∀ γ : Sys K, (∀ᶠ v in cofinite, (γ v).card = 2) → (IsWeaklyAutomorphic γ ↔ LanglandsGroupTheory.Represents Θ γ)
  curve : ∀ (E : WeierstrassCurve K) [E.IsElliptic], IsWeaklyAutomorphic (curveSys E) ∧ ∀ᶠ v in cofinite, IsGood E v ∧ (√(q v) : ℂ) * (curveSys E v).sum = trace E v
  artin : ∀ r : GaloisGroup K →ₜ* GL (Fin 2) ℂ, (Set.range r).Finite → ∃ α : Sys K, IsWeaklyAutomorphic α ∧ ∀ᶠ v in cofinite, HasPolynomial r v (pol (α v))
  up : ∀ S (γ : Sys ℚ), IsCuspidalSystemOfRank S 2 γ → IsWeaklyAutomorphic (res K γ)
  down : ∀ S (γ : Sys K), IsCuspidalSystemOfRank S 2 γ → IsWeaklyAutomorphic (inductionToRat γ)

end GeneralLinearForms.RankTwo
