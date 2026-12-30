import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.SplitRestrictions
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.FaceBettiNumbers
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.TwistedDatum.Factors
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.TestedTowerSlope
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.TwistedDatum.Tower
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.TwistedDatum.DiscriminantUnit
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.EndOfStep.BettiBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOpenFace
open CategoryTheory Limits ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒]

theorem betti_kernel_discRestriction (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (disc : IsUnit (P.at_ 𝔡.f).disc) (b : Bool) :
    ∃ c : DiscRing₂ 𝔒, IsUnit c ∧ ∃ r, Betti ((p : DiscRing₂ 𝔒) * c) (kernel (discComplexRestriction 𝔡 P.B P.y P.π (Set.empty_subset {b}))) r := by
  obtain ⟨y', ok', nb', h'⟩ := ArtinAllFieldsProofs.TruncatedTwistedDatum.exists_trunc P.ok P.nb
  obtain ⟨okw, -⟩ := EndsBettiX.datum_delta_last_val 𝔡.w P.ok
  obtain ⟨y₂, ok₂, nb₂, h₂⟩ := EndsBettiX.exists_last 𝔡.w P.ok
  have ok₁ : (y'.map 𝔡.w.hom.sq).Ok := Datum.Ok.change (fun i => (𝔡.w.hom.φ i).toRingHom) (st := 𝔡.w.st) ok'
  have : NeZero n := ⟨P.pos⟩
  obtain ⟨c, sl⟩ := test_slope P 𝔡
  obtain ⟨r, hr⟩ := face_betti C.D (x := 𝔡.w.rings.x) 𝔡.w.lim (n' := 1) okw ok₁ ok₂ (EndsBettiX.datum_append 𝔡.w P.y y' h' y₂ h₂)
    (EndsBettiX.numbered_map nb' _) nb₂ b (B := up P.B) P.wild (EndsBettiX.test_tower P 𝔡) sl (B' := P.B) rfl (fun _ _ => rfl)
  refine ⟨_, EndsBettiX.disc_unit P 𝔡 disc, r, ?_⟩
  have hb := EndsBetti2X.openFace_baseChange_betti P 𝔡 b hr
  rw [map_mul, map_natCast] at hb
  exact hb

end ArtinAllFieldsProofs.DiscComplexOpenFace
