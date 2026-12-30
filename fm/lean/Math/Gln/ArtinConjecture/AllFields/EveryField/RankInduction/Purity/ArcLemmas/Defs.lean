import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaDeformationDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.NegligibleStrata
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}

def incl [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (S) (l : (𝔷.zetaAlphabet true S).L) : (𝔷.zetaAlphabet false S).L := ⟨l.1, l.2.le, (Bool.noConfusion ·), l.2.letter⟩

variable (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (C : Cut n) (h : b + D.N ≤ n + 1)

def ordinaryFaceComplex (𝔈 : Set Bool) (f : OO ν.Λ →+* R) : OrdinaryComplexParts R ((𝔱.fr n S).Ops 𝔱.𝔫) :=
  ⟨𝔱.𝔫.patchedFlagComplex (f.comp (Sh.lim _)) (faces S 𝔱 C 𝔈) ν.y.st, fun T => 𝔱.𝔫.patchedOperatorEnd _ _ (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) T) _⟩

def blockFaceComplex (t : Test) (𝔈 : Set Bool) (f : OO ν.Λ →+* R) : OrdinaryComplexParts R ((𝔱.fr n S).Ops 𝔱.𝔫) :=
  ⟨(𝔱.𝔫.bcx (f.comp (Sh.lim _)) (faces S 𝔱 C 𝔈) ν.y.st (block 𝔱 h)).obj (ν.test b t), fun T => (𝔱.𝔫.blockPatchedOperator _ _ (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) T) _ _).app _⟩

def uu (a : S.H) : OO ν.Λ := Sh.lim _ (∏ i : Fin (C.k' + 1), (ν.y.st.δ (sh C.c' i) a).1) - 1

variable (b) in
structure IsFace (t : Test) (s : Bool) (F : OrdinaryComplexParts (OO ν.Λ) ((𝔱.fr n S).Ops 𝔱.𝔫)) : Prop where
  fin : ∀ {R : Type} [CommRing R] (f : OO ν.Λ →+* R), IsUnit (p * f (Sh.lim _ ν.y.st.disc)) → (F.bc f).IsFin
  nil : ∀ {R : Type} [CommRing R] [IsCNL R] (f : OO ν.Λ →+* R), IsUnit (p * f (Sh.lim _ ν.y.st.disc)) → ∀ a ∈ S.U, ∀ j, ∃ m : ℕ,
    ∀ x : (F.bc f).X.homology j, f (uu ν C a) ^ m • x = 0
  sub : ∀ (𝔞 : LevelAlphabet 𝔱 S) (M : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L) (f : OO ν.Λ →+* M.k), f.comp ν.oo = M.g.comp (𝔱.fr n S).ι → f (Sh.lim _ ν.y.st.disc) ≠ 0 →
    Sub (F.bc f).X (fun l => (F.bc f).op (𝔞.ops n l)) (M.full S) → ν.OnFace b 𝔞 C t s M f

structure Apart (f : OO ν.Λ →+* R) : Prop where
  char : (p : R) = 0
  disc : IsUnit (f (Sh.lim _ ν.y.st.disc))
  fam : ∀ J : S.Fam (n + 1), S.IsFamily J → (∃ s : Bool, ∀ v i, i ∈ J v ↔ (i.1 < C.edge + 1 ↔ s)) ∨
    𝔱.𝔫.Negligible (ν.y.st.map (f.comp (Sh.lim _))) (block 𝔱 h) J ∧ ∃ a ∈ S.U, IsUnit (f (Sh.lim _ (∏ i, (ν.y.st.δ i (S.torusElementOfFamily J a i)).1)) - 1)

structure Crossing {Ω : Type*} (X Y : OrdinaryComplexParts R Ω) (𝔐 : Set Ω) (θ : Ω → R) (j : ℤ) (J : Ideal R) (u k : R) : Prop where
  off : ∀ i ≠ j, ∃ z, Unital 𝔐 θ z ∧ HomologicalComplex.homologyMap (X.act z) i = 0
  top : ∃ (z : _) (c : X.X.homology j), Unital 𝔐 θ z ∧ (∀ r : R, r • c = 0 ↔ r ∈ J) ∧ (∀ x, ∃ r : R, (HomologicalComplex.homologyMap (X.act z) j).hom x = r • c) ∧
    ∀ T ∈ 𝔐, (HomologicalComplex.homologyMap (X.act z) j).hom ((HomologicalComplex.homologyMap (X.op T) j).hom c) = θ T • c
  kills : ∃ z, Unital 𝔐 θ z ∧ ∀ x, k • (HomologicalComplex.homologyMap (Y.act z) j).hom x = 0
  u_ne : u ∉ J.radical
  k_ne : k ∉ J
  depth : ∀ x, u * x ∈ J → k * x ∈ J → x ∈ J

structure Site (𝔞 : LevelAlphabet 𝔱 S) (𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)) where
  (B O O' : Type)
  [rB : CommRing B] [rO : CommRing O] [rO' : CommRing O'] [cB : IsCNL B] [cO : IsCNL O] [lO' : IsLocalRing O']
  f : OO ν.Λ →+* B
  γ : B →+* O
  π : O →+* O'
  s : 𝒰 (OO W) D.K n →+* ResidueField O
  apart : Apart ν C h ((residue B).comp f)
  ker_s : RingHom.ker s = 𝔦
  ov : ∀ a, residue O (γ (f (ν.oo a))) = s (data _ _ n ((𝔱.fr n S).ι a))
  splits : ν.Splits C ((residue O).comp (γ.comp f)) (s.comp (C.data₃ _ _).toRingHom)
  weightsLeKer : (𝔱.fr n S).weightIdeal₂ (blk D b) ≤ RingHom.ker ((γ.comp f).comp ν.oo)
  reg : IsSMulRegular O (γ (f (ν.oo (𝔱.fr n S).wInLimitRing)))
  surj : Surjective π
  ker_π : RingHom.ker π = .span {γ (f (ν.oo (𝔱.fr n S).wInLimitRing))}
  cross : ∃ (e : Bool) (θ : _ → O) (J : _) (k : _), ∃ a ∈ S.U, 𝔞.IsTheta 𝔶 s (residue O ∘ θ) ∧
    Crossing (ordinaryFaceComplex ν C {e} ((π.comp γ).comp f)) ((𝔱.fr n S).cxR ((𝔱.fr n S).ord 𝔱.𝔫) (((π.comp γ).comp f).comp ν.oo))
      ((𝔱.fr n S).polys (𝔞.set n)) (π ∘ θ) (Sh.top (n + 1) 𝔱.𝔫.K) J (π (γ (f (uu ν C a)))) k
attribute [instance] Site.rB Site.rO Site.rO' Site.cB Site.cO Site.lO'

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
