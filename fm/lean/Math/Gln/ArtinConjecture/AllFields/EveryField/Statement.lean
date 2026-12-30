import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.ArtinDedekind
namespace ArtinAllFields.EF

def Head : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F],
  AutomorphicRepresentation.StrongArtin F rec (fun _ _ => True) ∧ ∀ (K : Type) [Field K] [NumberField K] [Algebra F K],
    AutomorphicRepresentation.Induction F rec (AutomorphicRepresentation.Automorphic rec ArtinGalois.Head.M) K ∧ AutomorphicRepresentation.BaseChange F rec (AutomorphicRepresentation.Automorphic rec ArtinGalois.Head.M) K

end ArtinAllFields.EF
