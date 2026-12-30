import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ProductFormula
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Correspondence
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishingDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
open CategoryTheory IsLocalRing Gal Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W W₀ R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀} {𝔶 𝔰 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)}

scoped instance isCNL_ultrapower_ring : IsCNL (OO ν.Λ) := ({} : IsCNL (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing ν.Λ)))
scoped instance (priority := low) alg₀ : Algebra W₀ ν.Λ := ((algebraMap W ν.Λ).comp (algebraMap W₀ W)).toAlgebra

def evalAt {B : Type} {κ H : Type*} [CommRing B] [Ring H] [Algebra R H] (φ : B →+* R) (t : κ → H) : FreeAlgebra B κ →+* H :=
  letI := Algebra.compHom H φ
  (FreeAlgebra.lift B t).toRingHom

def faceOp {N : ℕ} {Q : ℕ → Type} [∀ j, CommRing (Q j)] [∀ j, Algebra ℤ_[p] (Q j)] (𝔫 : Sh.Num D.K) (x : Sh.StageRingProduct Q →+* R) (y : Sh.Datum N (Sh.StageRingProduct Q) S) (m m' : ℕ) (c : Bool) (T : 𝔫.Ops N S Q) :
    Limits.kernel (𝔫.ordinaryRestriction x y (𝔫.faces m m' S {c}) (𝔫.faces m m' S ∅)) ⟶ Limits.kernel (𝔫.ordinaryRestriction x y (𝔫.faces m m' S {c}) (𝔫.faces m m' S ∅)) :=
  Limits.kernel.map _ _ _ _ (𝔫.carries_ores_operator (x := x) (y := y) (𝔫.faces_mono (n := m) (n' := m') (S := S) (Set.empty_subset {c})) (fun k => ⟨𝔫.faces_isSupp _ k, 𝔫.faces_isSupp _ k⟩) T).symm

variable (ν) in
def wOf : OO ν.Λ := ν.oo (ultraLimitHom _ fun _ => .X (𝔱.fr n S).w)
variable (ν) in
abbrev lift (T : (𝔱.fr n S).Ops 𝔱.𝔫) : 𝔱.𝔫.Ops (n + 1) S (Sh.TruncatedStageRing ν.Λ) := 𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) T

variable (𝒪 𝔰 ν) in
structure Site where
  (Z G B : Type)
  [ringZ : CommRing Z] [isCompleteNoetherianLocal_Z : IsCNL Z] [ringG : CommRing G] [cnlG : IsCNL G] [ringB : CommRing B] [completeNoetherianLocalRing : IsCNL B] [algG : Algebra Z G] [algB : Algebra (OO ν.Λ) B]
  j : 𝒰 (OO W) D.K n →+* Z
  z : OO ν.Λ →+* Z
  u : 𝒰 (OO W) D.K n →+* G
  γ : B →+* G
  δ : ArtinAllFields.Pt (OO W₀) (S.Tor (n + 1)) (OO ν.Λ)
  [loc_j : IsLocalHom j] [loc_z : IsLocalHom z] [loc_γ : IsLocalHom γ] [loc_δ : IsLocalHom δ] [closed : IsAlgClosed (ResidueField G)]
  inj : Function.Injective (algebraMap Z G)
  u_eq : (algebraMap Z G).comp j = u
  γ_eq : ∀ a, γ (algebraMap (OO ν.Λ) B a) = algebraMap Z G (z a)
  z_eq : ∀ a, z (ν.oo a) = j (data _ _ n ((𝔱.fr n S).ι a))
  ker : Cond.all (OO W) n {} S ≤ RingHom.ker u
  centre : (maximalIdeal G).comap u = 𝔰
  stalkG : ArtinAllFields.IsStalk p (Ideal.Quotient.lift _ u ker) (residue G)
  stalkB : ArtinAllFields.IsStalk p (algebraMap (OO ν.Λ) B) ((residue G).comp γ)
  flatG : (Ideal.Quotient.lift _ u ker).Flat
  flatB : (algebraMap (OO ν.Λ) B).Flat
  under : ν.y.st.Under (Sh.lim ν.Λ) δ
  disc : IsUnit (algebraMap (OO ν.Λ) B (Sh.lim _ ν.y.st.disc))
  numbers : ∃ ψ, Numbers S ((uS (OO W) D.K n).dat.map j) ψ ∧ ∀ i a, z (ultraLimitHom _ fun _ => (ν.y.δ i a).1) = ψ i a
  diag : ∀ (v : Sh.Tame S) i, γ (algebraMap (OO ν.Λ) B (ultraLimitHom _ fun _ => (ν.y.δ i v.φ).1)) - u (((uS _ _ n).x (frob v.1.1)).y i i) ∈ maximalIdeal G
  chain : EisensteinLadder.IsChainPt (δ.map (algebraMap _ B)).centre
  rep : ∃ P : GPt D.K n Z, P.t = ((uS _ _ n).map j).t ∧ P.x = ((uS _ _ n).map j).x ∧ Sh.IsRep S P ∧ Sh.SolutionCorrespondence.IsDat P ((uS _ _ n).dat.map j) ∧
    (P.map (algebraMap Z G)).Above ((δ.map (algebraMap _ B)).map γ)
  on : 𝒪.Th.sheet (δ.map (algebraMap _ B)) ≤ RingHom.ker γ
  hecke : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, γ ((𝒪.Th.hecke (δ.map (algebraMap _ B)) v.1).coeff i) = u (data _ _ n ((uT _ _ n).rev v i))
  const : ∀ I, S.IsFamily I → S.famIdeal (OO W₀) I ≤ (δ.map (algebraMap _ B)).centre → ∃ J, I = fun _ => J
  jump : ∀ J : Finset (Fin (n + 1)), ((S.famIdeal (OO W₀) fun _ => J).map (δ.map (algebraMap _ B))).map γ =
    .span ((fun j => u ((uS _ _ n).t j)) '' {j | ¬ (j.castSucc ∈ J ↔ j.succ ∈ J)})
attribute [instance] Site.ringZ Site.isCompleteNoetherianLocal_Z Site.ringG Site.cnlG Site.ringB Site.completeNoetherianLocalRing Site.algG Site.algB Site.loc_j Site.loc_z Site.loc_γ Site.loc_δ Site.closed

abbrev Site.f (σ : Site 𝒪 𝔰 ν) : OO ν.Λ →+* σ.B := algebraMap _ _
abbrev Site.x (σ : Site 𝒪 𝔰 ν) : ArtinAllFields.Pt (OO W₀) (S.Tor (n + 1)) σ.B := σ.δ.map (algebraMap _ _)
def Site.I (σ : Site 𝒪 𝔰 ν) (b : ℕ) (Z : Set ℕ) : Ideal σ.G := ((zer D b Z).all (OO W) n S).map σ.u

variable (S 𝔱 𝔦 C) in
structure Forced : Prop where
  ours : (𝔱.fr C.k S).IsLine 𝔱.𝔫 (RankInduction₂.hecke (𝔦.comap (C.constituentSubMap _ _)))
  other : (𝔱.fr C.k' S).IsLine 𝔱.𝔫 (RankInduction₂.hecke (𝔦.comap (C.other _ _)))
  eq : ∀ (k : Type) [Field k] (s : 𝒰 (OO W) D.K n →+* k) (g : C.𝕋₃ (OO W) D.K →+* k) j, RingHom.ker s = 𝔦 → C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g →
    (∀ a, g (C.in₀ _ _ a) = s (data _ _ n a)) → (∀ v i, v.1 ∈ S.primes → g (C.in₁ _ _ ((uT _ _ _).a v i)) = s (C.data₃ _ _ (C.in₁ _ _ ((uT _ _ _).a v i)))) →
    (𝔱.fr C.k' S).Occurs ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ _ _).toRingHom) j → g = s.comp (C.data₃ _ _).toRingHom

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
