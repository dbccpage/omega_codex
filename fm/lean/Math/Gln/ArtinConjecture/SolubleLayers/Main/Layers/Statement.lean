import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.ArtinDedekind
open NumberField
namespace ArtinSoluble.Main.Wide

def IsLayer (F : Type) [Field F] : Prop :=
  ∃ (F₀ N : Type) (_ : Field F₀) (_ : NumberField F₀) (_ : Field N) (_ : NumberField N) (_ : Algebra F₀ F) (_ : Algebra F N) (_ : Algebra F₀ N),
    IsScalarTower F₀ F N ∧ IsTotallyReal F₀ ∧ IsGalois F₀ N ∧ Group.IsSolvable Gal(N/F)

def Head : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], IsLayer F →
  AutomorphicRepresentation.StrongArtin F rec (fun _ _ => True) ∧ ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], IsLayer K →
    AutomorphicRepresentation.Induction F rec (AutomorphicRepresentation.Automorphic rec ArtinGalois.Head.M) K ∧ AutomorphicRepresentation.BaseChange F rec (AutomorphicRepresentation.Automorphic rec ArtinGalois.Head.M) K

end ArtinSoluble.Main.Wide
