import Mathlib
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix Pointwise
noncomputable section
namespace ArtinGalois.Head
def ArtinAll : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L]
  (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ), Continuous ρ → (ArtinSatoTate.rep ρ).IsIrreducible → ρ ≠ 1 →
  ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ
def DedekindAll : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * dedekindZeta F s
abbrev M : AutomorphicRepresentation.Match := fun rec _ _ _ _ => AutomorphicRepresentation.Rep.Rec rec
def Main : Prop := LocalCorrespondence.LLC ∧ ArtinAll ∧ DedekindAll ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → AutomorphicRepresentation.WellDefined rec ∧
    (∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], AutomorphicRepresentation.StrongArtin F rec (fun _ _ => True)) ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois ℚ F] [IsGalois ℚ K],
      AutomorphicRepresentation.Induction F rec (AutomorphicRepresentation.Automorphic rec M) K ∧ AutomorphicRepresentation.BaseChange F rec (AutomorphicRepresentation.Automorphic rec M) K
end ArtinGalois.Head
