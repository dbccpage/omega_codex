import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}
variable {D 𝒪} {y : Datum (n + 1 + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1 + 1)) A} {𝒯 : Set (D.Ops (n + 1 + 1) S R × C)} {𝔭 𝔦 : Ideal C} [𝔭.IsPrime] [𝔦.IsPrime]

theorem AtSeed.one {y : Datum 1 (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor 1) A} (h : AtSeed C x y δ) (𝒪 : OrdTh E W) {𝒯 : Set (D.Ops 1 S R × C)} (hk : HeckeLike D δ 𝒯)
    (h0 : (p : C) ∉ 𝔦) (o : OccursModPrime (D.patchedOperatorEnd x ⊥ · y) (top 1 D.K) 𝒯 𝔦) {T t s} (m : (T, t) ∈ 𝒯) (v : HasValue D s 0 [] y T) : t - algebraMap A C (x s) ∈ 𝔦 :=
  Lw.one D 𝒪.κ h hk h0 o m v.2

theorem AtSeed.occursModPrime_lower (h : AtSeed C x y δ) (𝒪 : OrdTh E W) (hk : HeckeLike D δ 𝒯) (h0 : (p : C) ∉ 𝔦) {b} (o : OccursModPrime (onFace D x b y) (top (n + 1 + 1) D.K) 𝒯 𝔦) :
    OccursModPrime (D.patchedOperatorEnd x ⊥ · (sub y Fin.castSucc)) (top (n + 1) D.K) (lower D b y 𝒯) 𝔦 := Lw.occursModPrime_lower_of_onFace D 𝒪.κ h hk h0 o

end ArtinAllFields.EF.MC.MainConjecturePropagation
