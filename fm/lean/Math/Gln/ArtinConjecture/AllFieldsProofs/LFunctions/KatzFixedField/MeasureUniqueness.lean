import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.MeasureStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.PoleLimits
set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.FixedFieldMeasureUniqueness
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Ultra Iwasawa ArtinAllFieldsProofs.C

variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {L : LimitField p} {π : ℕ → Form} {S : Set (Place p)}
  {f : L.toSubgroup → Ultra ℂ_[p]}

theorem hasKatz_unique (z : RankOneKatzMeasure B) (h : Seq1 B L π S) {y y' : Ultra ℂ_[p]} (hy : B.HasKatz star π S f y)
    (hy' : B.HasKatz star π S f y') : y = y' := by
  obtain ⟨S', f', a, b, c, d⟩ := hy
  exact d.unique (ArtinAllFieldsLemmas.RankOneKatzPole₂.hasLim_of_hasKatz z h hy' a b c)

end ArtinAllFieldsLemmas.FixedFieldMeasureUniqueness

open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Iwasawa System ArtinAllFieldsProofs.C in
theorem ArtinAllFieldsProofs.C.Fixed.measUnique_holds : ArtinAllFieldsProofs.C.Fixed.MeasUnique := by
  unfold ArtinAllFieldsProofs.C.Fixed.MeasUnique
  intro p _ B star K π S W _ x η z h hx hS _ θ θ' hθ hθ'
  exact ext_coeff fun U c => hx (ArtinAllFieldsLemmas.FixedFieldMeasureUniqueness.hasKatz_unique z
    ⟨h.le, h.field, hS, h.eventuallyIsPadicAvatar.mono fun _ a => a.rank⟩ (hθ U c) (hθ' U c))

end
