import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}
variable {D 𝒪} {y : Datum (n + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) A} {𝒯 : Set (D.Ops (n + 1) S R × C)} {𝔭 𝔯 : Ideal C} {L : Type} [Field L]

variable (D 𝒪 x y δ) in
def line (g : C →+* L) : Submodule L ((D.borelChartComplex ⊥ ((g.comp (algebraMap A C)).comp x) y).homology (top (n + 1) D.K)) :=
  D.heckePart (fixedPrimes F) (D.sop ⊥ _ y) (fun v => (𝒪.Th.hecke (δ.map (algebraMap A C)) v).map g) _

variable (D 𝒪 x y δ) in
def pairs (g : C →+* L) : Set (D.Ops (n + 1) S R × C) := {a | ActsBy (line D 𝒪 x y δ g) (D.sop ⊥ _ y a.1) (g a.2)}

end ArtinAllFields.EF.MC.MainConjecturePropagation
