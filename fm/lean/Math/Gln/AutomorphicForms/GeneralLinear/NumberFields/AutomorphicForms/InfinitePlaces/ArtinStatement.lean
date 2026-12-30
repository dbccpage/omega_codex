import Gln.GaussianModel.FormsAsCovers.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCovers
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statement.NumberFields

open Filter

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

section
variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {K : Type} [Field K] [NumberField K]
  (Λ : LanglandsGroupTheory.Labels N K) (ι : QuaternionForms.WeilReal →ₜ* Z.carrier)
def InfinitePlacesLabelled : Prop := ∃ b : Z.carrier ⧸ Λ.group ≃ (K →+* ℂ), ∀ (d : ℕ) (ρ : Param Λ.group d) α l, FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α → HasIsobaricInfinitesimalCharacter₂ α l →
  ∀ (g : Z.carrier) (ζ : ℂ) (x : Λ.group), x.val = g⁻¹ * ι (FiniteCoverTheory.toWeil (expUnit₃ ζ)) * g → (ρ x).val.charpoly.roots = (l (b g)).map (ex · ζ)
def WeightsMatch : Prop := ∀ (α : Sys K) (d a : ℕ), (∃ ρ : Param Λ.group d, FiniteCoverTheory.Statement.HasWeight ι ρ a ∧ FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α) ↔
  ∃ Y : RealIsobaricSum K, Y.Unitary ∧ Y.rank = d ∧ (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (α v)) ∧ ∀ τ, ∃ l, Y.HasIsobaricInfinitesimalCharacter τ l ∧ OfWeight a l
end

def JoinInf : Prop :=
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → ∀ (K : Type) [Field K] [NumberField K],
      (WeakInduction ℚ K → WeakBaseChange ℚ K →
        (FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, InfinitePlacesLabelled Λ ι ∧ WeightsMatch Λ ι) ∧ LiftsAtInfinity K ∧ ArtinIrreducible K) ∧
      (AllWeakTransfers → ArtinEverywhere K)

end GeneralLinearForms.Link
