import Mathlib
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.StrongArtinDedekind
set_option autoImplicit false
open NumberField
open scoped Pointwise
noncomputable section
namespace ArtinGalois.TopX
open DworkFamily.St
abbrev M : AutomorphicRepresentation.Match := fun rec _ _ _ _ => AutomorphicRepresentation.Rep.Rec rec
def ExactStrongArtinGalois (rec : LocalCorrespondence.Rec) : Prop := ∀ (F : Fld) [NumberField F], ArtinGalois.Top.GalQ F → AutomorphicRepresentation.StrongArtin F rec (fun _ _ => True)
def ExactBaseChangeInduction (rec : LocalCorrespondence.Rec) : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), ArtinGalois.Top.GalQ F → ArtinGalois.Top.GalQ K →
  letI := ArtinGalois.Top.alg h
  AutomorphicRepresentation.Induction F rec (AutomorphicRepresentation.Automorphic rec M) K ∧ AutomorphicRepresentation.BaseChange F rec (AutomorphicRepresentation.Automorphic rec M) K
def Head : Prop := LocalCorrespondence.LLC ∧ ArtinGalois.Top.ArtinAll ∧ ArtinGalois.Top.DedekindAll ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → AutomorphicRepresentation.WellDefined rec ∧ ExactStrongArtinGalois rec ∧ ExactBaseChangeInduction rec
def ReciprocityOverLayers : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  (∀ (F : Fld) [NumberField F], ArtinGalois.Aut.Layer F → AutomorphicRepresentation.StrongArtin F rec (fun _ _ => True)) ∧
  ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), ArtinGalois.Aut.Layer F → ArtinGalois.Aut.Layer K →
    letI := ArtinGalois.Top.alg h
    AutomorphicRepresentation.Induction F rec (AutomorphicRepresentation.Automorphic rec M) K ∧ AutomorphicRepresentation.BaseChange F rec (AutomorphicRepresentation.Automorphic rec M) K
section E
variable (rec : LocalCorrespondence.Rec)
def InductionOfAllowedRank (P : ℕ → Prop) (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : Prop :=
  ∀ n (π : AutomorphicRepresentation.Rep K n) x, P n → π.Cuspidal → π.HasCentralExponent₃ x →
    ∃ (φ : AutomorphicRepresentation.Fam K n) (ψ : AutomorphicRepresentation.Fam F (n * Module.finrank F K)), π.Rec rec φ ∧ φ.Ind ψ ∧ AutomorphicRepresentation.Automorphic rec M ψ {x}
def BaseChangeOfCuspidalOfRank (P : ℕ → Prop) (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : Prop :=
  ∀ n (π : AutomorphicRepresentation.Rep F n) x, P n → π.Cuspidal → π.HasCentralExponent₃ x →
    ∃ (φ : AutomorphicRepresentation.Fam F n) (ψ : AutomorphicRepresentation.Fam K n), π.Rec rec φ ∧ φ.Res ψ ∧ AutomorphicRepresentation.Automorphic rec M ψ {x}
def ExactReciprocityConclusions (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) : Prop :=
  AutomorphicRepresentation.StrongArtin F rec (fun _ _ => True) ∧
  (ArtinGalois.Aut.Inducible K → letI := ArtinGalois.Top.alg h; InductionOfAllowedRank rec (fun _ => True) F K ∧ BaseChangeOfCuspidalOfRank rec (fun _ => True) F K) ∧
  (letI := ArtinGalois.Top.alg h; InductionOfAllowedRank rec (· = 1) F K ∧ BaseChangeOfCuspidalOfRank rec (· ≤ 3) F K)
def StrongArtinInductionBaseChangeInducible : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), ArtinGalois.Aut.Inducible F → ExactReciprocityConclusions rec F K h
def ArtinDedekindStrongArtinRankLeThree : Prop := ArtinGalois.Top.ArtinAll ∧ ArtinGalois.Top.DedekindAll ∧ ∀ (F : Fld) [NumberField F], AutomorphicRepresentation.StrongArtin F rec (fun N _ => N ≤ 3)
def StrongArtinInductionTotallyRealCM : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), IsTotallyReal F ∨ IsCMField F → ExactReciprocityConclusions rec F K h
def IsGaloisInvariantRep (F L : Fld) [NumberField L] {n : ℕ} (P : AutomorphicRepresentation.Rep L n) : Prop :=
  ∀ g ∈ Gal F, ∀ᶠ v in Filter.cofinite, ∀ (Q : Ideal Zb) (v' : RamanujanSelberg.Pl L) (a : Multiset ℂ), Q.IsMaximal →
    v.asIdeal = Q.under (𝓞 L) → v'.asIdeal = (g • Q).under (𝓞 L) → P.HasSatakeParameters v a → P.HasSatakeParameters v' a
def TwistIsBaseChange : Prop := ∀ (F L : Fld) [NumberField F] [NumberField L] (h : F ≤ L), ArtinGalois.Aut.Layer L → CharactersWithLocalConditions.GalOver F L →
  ArtinGalois.Aut.Inducible F → ∀ n (P : AutomorphicRepresentation.Rep L n), P.Cuspidal → P.Unitary → IsGaloisInvariantRep F L P →
    ∃ χ : AutomorphicRepresentation.Rep L 1, χ.Cuspidal ∧ χ.Unitary ∧ IsGaloisInvariantRep F L χ ∧ ∃ (π : AutomorphicRepresentation.Rep F n) (φ : AutomorphicRepresentation.Fam F n) (ψ ψP : AutomorphicRepresentation.Fam L n)
      (ψχ : AutomorphicRepresentation.Fam L 1), π.Cuspidal ∧ π.Unitary ∧ π.Rec rec φ ∧ P.Rec rec ψP ∧ χ.Rec rec ψχ ∧
      (letI := ArtinGalois.Top.alg h; φ.Res ψ) ∧ (∀ v, (ψP.fin v).IsTensorProductWD (ψχ.fin v) (ψ.fin v)) ∧
      ∀ τ, Nonempty ((ψ.inf τ).Equiv ((ψP.inf τ).tprod (ψχ.inf τ)))
end E
def MainTheoremsAbstractFields : Prop := LocalCorrespondence.LLC ∧ ArtinGalois.Top.ArtinAll ∧ ArtinGalois.Top.DedekindAll ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → AutomorphicRepresentation.WellDefined rec ∧
    (∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], AutomorphicRepresentation.StrongArtin F rec (fun _ _ => True)) ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois ℚ F] [IsGalois ℚ K],
      AutomorphicRepresentation.Induction F rec (AutomorphicRepresentation.Automorphic rec M) K ∧ AutomorphicRepresentation.BaseChange F rec (AutomorphicRepresentation.Automorphic rec M) K
end ArtinGalois.TopX
