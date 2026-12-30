import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.IteratedBaseChange
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open ArtinAllFields.EF ArtinAllFields.EF.Sh CategoryTheory _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) (S : F.Lev) {A A' : Type} [CommRing A] [CommRing A']
  {R : ℕ → Type} [∀ j, CommRing (R j)]

theorem exists_iso_cx_comp_baseChange (x : StageRingProduct R →+* A) (f : A →+* A') (𝒜 : ℕ → Set (Pos D.K)) (V : Tower N D.K R) :
    ∃ e : (D.cx S (f.comp x) 𝒜).obj V ≅ (ArtinAllFields.OperatorCalculus.tens f).cx.obj ((D.cx S x 𝒜).obj V),
      ∀ T : D.Ops N S R, (D.op (f.comp x) 𝒜 T).app V ≫ e.hom = e.hom ≫ (ArtinAllFields.OperatorCalculus.tens f).cx.map ((D.op x 𝒜 T).app V) :=
  ⟨(BaseChangeComposite.baseChangeCompComplexIso x f).app _, fun _ => (BaseChangeComposite.baseChangeCompComplexIso x f).hom.naturality _⟩

end ArtinAllFieldsProofs.InducedTowerSupport
