import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ResidualFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.BoundedKoszulCones
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open ArtinAllFields.EF ArtinAllFields.EF.Sh CategoryTheory _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

theorem bdd {y : Datum N (StageRingProduct R) S} {u : ℕ} {V : Tower N D.K R} (h : D.IsFin y u V) (ok : y.Ok) {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x)
    {𝒜 : ℕ → Set (Pos D.K)} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) :
    (∃ b : ℤ, ∀ i > b, Subsingleton (((D.cx S x 𝒜).obj ((D.sharp y).obj V)).X i)) ∧
      ∃ b k : ℕ, ∀ i < -(b : ℤ), ArtinAllFields.OperatorCalculus.RankAt (RingHom.id A) ((p : A) ^ k • 𝟙 ((D.cx S x 𝒜).obj ((D.sharp y).obj V))) i 0 :=
  BoundedKoszulCones.main D h ok ae h𝒜

end ArtinAllFieldsProofs.InducedTowerSupport
