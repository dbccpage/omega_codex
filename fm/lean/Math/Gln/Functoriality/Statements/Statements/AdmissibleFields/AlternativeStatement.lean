import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField IsDedekindDomain
noncomputable section
namespace AdmissibleFieldTheorem

def Adm (K : Type) [Field K] : Prop :=
  Group.IsSolvable (IntermediateField.normalClosure (maximalRealSubfield K) K (AlgebraicClosure K) ≃ₐ[maximalRealSubfield K]
    IntermediateField.normalClosure (maximalRealSubfield K) K (AlgebraicClosure K))

def Thm : Prop := ∀ (K : Type) [Field K] [NumberField K], Adm K →
  (∀ (K' : Type) [Field K'] [NumberField K'] [Algebra K K'], Adm K' → RamanujanSelberg.C1 K K' ∧ RamanujanSelberg.BaseChangeExists K K') ∧
  (RamanujanSelberg.C2 K ∧ RamanujanSelberg.TemperednessOfUnitarySupport K ∧ RamanujanSelberg.SymmetricPowerLifts K) ∧
  (∀ f : RamanujanSelberg.Form K, f.n ≤ 6 → f.Tempered) ∧
  ∀ (N : ℕ) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ), Continuous ρ → (ArtinSatoTate.rep ρ).IsIrreducible →
    Adm (IntermediateField.fixedField ρ.ker) →
    (∃ f : RamanujanSelberg.Form K, f.n = N ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v),
        (∀ s : Gal(AlgebraicClosure K/K), (∀ x : 𝓞 (AlgebraicClosure K), s • x - x ∈ Φ.P) → ρ s = 1) →
        RamanujanSelberg.Sat v f.φ (ρ Φ.σ).val.charpoly.roots) ∧
    (ρ ≠ 1 → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ)

end AdmissibleFieldTheorem
