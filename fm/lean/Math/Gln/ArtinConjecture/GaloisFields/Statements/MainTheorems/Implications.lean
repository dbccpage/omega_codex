import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.ExactReciprocity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Consistency
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.TopJ
open DworkFamily.St ArtinGalois.Top ArtinGalois.TopX
def InducibilityImplication : Prop := ArtinGalois.FieldTowers.InducibleOfHypothesisPrimeRank → ArtinGalois.BEnd.TheoremB0_3' → W
def StrongArtinGaloisOfInducible : Prop := ∀ rec : LocalCorrespondence.Rec, W → StrongArtinInductionBaseChangeInducible rec → ExactStrongArtinGalois rec
def BaseChangeInductionOfInducible : Prop := ∀ rec : LocalCorrespondence.Rec, W → StrongArtinInductionBaseChangeInducible rec → ExactBaseChangeInduction rec
def MainTheoremsAssembly : Prop := StrongArtinGaloisOfInducible → BaseChangeInductionOfInducible → LocalCorrespondence.LLC → (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → AutomorphicRepresentation.WellDefined rec) → W →
  (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → StrongArtinInductionBaseChangeInducible rec) → (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ArtinDedekindStrongArtinRankLeThree rec) → Head
def NHeadL : Prop := W → (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → StrongArtinInductionBaseChangeInducible rec) → ReciprocityOverLayers
def EmbeddingInAlgebraicClosure : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  ∃ (k k' : Fld) (_ : NumberField k) (_ : NumberField k') (_ : k ≤ k') (e : F ≃+* k) (e' : K ≃+* k'),
    (∀ x, ((e' (algebraMap F K x) : k') : Qb) = ((e x : k) : Qb)) ∧
    (IsGalois ℚ F → GalQ k) ∧ (IsGalois ℚ K → GalQ k')
def StrongArtinIsoInvariant : Prop := LocalCorrespondence.LLC → ∀ (F F' : Type) [Field F] [NumberField F] [Field F'] [NumberField F'] (_ : F ≃+* F')
  (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rec →
    AutomorphicRepresentation.StrongArtin F rec (fun _ _ => True) → AutomorphicRepresentation.StrongArtin F' rec (fun _ _ => True)
def InductionBaseChangeIsoInvariant : Prop := LocalCorrespondence.LLC → ∀ (F K F' K' : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [Field F'] [NumberField F'] [Field K'] [NumberField K'] [Algebra F' K'] (e : F ≃+* F') (e' : K ≃+* K'),
  (∀ x, e' (algebraMap F K x) = algebraMap F' K' (e x)) → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rec →
    AutomorphicRepresentation.Induction F rec (AutomorphicRepresentation.Automorphic rec M) K ∧ AutomorphicRepresentation.BaseChange F rec (AutomorphicRepresentation.Automorphic rec M) K →
    AutomorphicRepresentation.Induction F' rec (AutomorphicRepresentation.Automorphic rec M) K' ∧ AutomorphicRepresentation.BaseChange F' rec (AutomorphicRepresentation.Automorphic rec M) K'
def NHeadT : Prop := EmbeddingInAlgebraicClosure → StrongArtinIsoInvariant → InductionBaseChangeIsoInvariant → Head → MainTheoremsAbstractFields
def StrongArtinTransferOfExact : Prop := AutomorphicRepresentation.Checks → AutomorphicRepresentation.ParameterConsistency → LocalCorrespondence.LLC → (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → AutomorphicRepresentation.WellDefined rec) →
  ∀ (F : Type) [Field F] [NumberField F], (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → AutomorphicRepresentation.StrongArtin F rec (fun _ _ => True)) →
    C5all F
def CuspDecomp : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : RamanujanSelberg.Form F), ∃ π : AutomorphicRepresentation.Rep F f.n, π.Cuspidal ∧
  π.Unitary ∧ (∀ v a, RamanujanSelberg.Sat v f.φ a → π.HasSatakeParameters v a) ∧ ∀ (τ : F →+* ℂ) l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l →
    (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, π.InfAt (RamanujanSelberg.infinitePlaceEmbedding _ e) l) ∧
    ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ y : F, e (algebraMap F _ y) = τ y) →
      π.InfAt (RamanujanSelberg.infinitePlaceEmbedding _ e) l
def InductionBaseChangeTransferOfExact : Prop := CuspDecomp → AutomorphicRepresentation.Checks → AutomorphicRepresentation.ParameterConsistency → LocalCorrespondence.LLC → (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → AutomorphicRepresentation.WellDefined rec) →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
    (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → AutomorphicRepresentation.Induction F rec (AutomorphicRepresentation.Automorphic rec M) K ∧
      AutomorphicRepresentation.BaseChange F rec (AutomorphicRepresentation.Automorphic rec M) K) → RamanujanSelberg.C1 F K ∧ RamanujanSelberg.BaseChangeExists F K
def MainTheoremsOfTransfer : Prop := StrongArtinTransferOfExact → InductionBaseChangeTransferOfExact → CuspDecomp → AutomorphicRepresentation.Checks → AutomorphicRepresentation.ParameterConsistency → MainTheoremsAbstractFields → MainHead
end ArtinGalois.TopJ
