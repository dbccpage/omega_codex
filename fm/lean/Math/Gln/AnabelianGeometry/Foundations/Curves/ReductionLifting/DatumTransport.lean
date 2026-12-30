import Mathlib
import Gln.AnabelianGeometry.Foundations.Parts.Transp

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def ReductionDatumMapResidueEquiv {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {Fb' : Type} [Field Fb'] [Algebra (IsLocalRing.ResidueField O) Fb'] {S : Set (HPlace E F)}
    (e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb') (R : GoodReductionWithPlaces E O F Fb S) : GoodReductionWithPlaces E O F Fb' S where
  Gr := GoodReductionCompEquiv R.Gr e
  nd := noDefect_goodReductionCompEquiv R.Gr e R.nd
  h := parts_lemma8 R.Gr e R.h
  hd D hD := by
    rw [parts_lemma6, div0_iff]; exact R.hd D hD
  hp D hD := by
    rw [parts_lemma6, divisorCongr_mem_Prin_iff]; exact R.hp D hD
  fin := R.fin
  inj P hP Q hQ W h1 h2 := by
    rw [parts_lemma4] at h1 h2
    exact R.inj P hP Q hQ _ h1 h2

theorem reduction_datum_transport_holds : ReductionDatumTransport := by
  intro E _ O F _ _ Fb _ _ Fb' _ _ S _ e R
  exact ⟨ReductionDatumMapResidueEquiv e R, rfl, fun a _ => goodReductionCompEquiv_red R.Gr e a⟩

end G
end PadicSections
