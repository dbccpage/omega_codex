import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField IsDedekindDomain
noncomputable section
namespace SolubleTransferAdmissible

def SolClosure (k E : Type) [Field k] [Field E] [Algebra k E] : Prop :=
  Group.IsSolvable Gal(IntermediateField.normalClosure k E (AlgebraicClosure E)/k)

def Admissible (K : Type) [Field K] : Prop :=
  ∃ F : Subfield K, IsTotallyReal F ∧ SolClosure F K

def Transfers : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'],
  Admissible K → SolClosure K K' → RamanujanSelberg.C1 K K' ∧ RamanujanSelberg.BaseChangeExists K K'

def SolubleArtin : Prop := ∀ (K : Type) [Field K] [NumberField K], Admissible K →
  ∀ (N : ℕ) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ), Continuous ρ → (ArtinSatoTate.rep ρ).IsIrreducible →
    Group.IsSolvable ρ.range →
  ∃ f : RamanujanSelberg.Form K, f.n = N ∧
    (∀ (v : HeightOneSpectrum (𝓞 K)) (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v),
      (∀ s : Gal(AlgebraicClosure K/K), (∀ x : 𝓞 (AlgebraicClosure K), s • x - x ∈ Φ.P) → ρ s = 1) →
      RamanujanSelberg.Sat v f.φ (ρ Φ.σ).val.charpoly.roots) ∧
    (ρ ≠ 1 → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ)

end SolubleTransferAdmissible
