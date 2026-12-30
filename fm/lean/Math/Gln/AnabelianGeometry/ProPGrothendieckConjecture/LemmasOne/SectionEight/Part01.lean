import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionEight.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionEight.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionEight.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Val)
open scoped Classical
open ProPGrothendieck.AbsoluteGenusZero.N.Pf

theorem pullback_on_classes_of_parts_holds : ProPGrothendieck.ChordMapOverTilt.CoverMapClassIsPullback :=
  have hP : ChordMapOnCovers := chord_map_of_two_translations exists_generic_translation
  ProPGrothendieck.ChordMapOverTilt.coverMapClassIsPullback_of hP ProPGrothendieck.ChordMapOverTilt.mx_holds₃
    (ProPGrothendieck.ChordMapOverTilt.ma_of_n2_of_mq hN2 (ProPGrothendieck.ChordMapOverTilt.mq_of_mfa_of_mfp (tiltMapFlatCoefficients_holds hN1) (ProPGrothendieck.ChordMapOverTilt.chordMapsTiltComparison_of hG0 hL0 hL2 hG1 hN1)))
    (ProPGrothendieck.ChordMapOverTilt.mb_of_mx_of_kf_of_lc ProPGrothendieck.ChordMapOverTilt.mx_holds₃ chordClassEqSumOfZeros_holds (ProPGrothendieck.ChordMapOverTilt.zeroPointsClassIsPullback_of hE1 hE3 hX1 local_series_lemma_mu_holds))

theorem constant_point_fst_mem_range_algebraMap {κ L : Type} [Field κ] [Field L] [Algebra κ L] {a : κ} {c : Pt a} {x y : L}
    (h : PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ (ct a c : PtL a L) x y) : x ∈ Set.range (algebraMap κ L) := by
  rcases c with _ | ⟨c₁, c₂, hcn⟩
  · exact absurd (LtL_E2_A.im_zero' _ _) (ne_zero_of_coords h)
  · obtain ⟨hcn', ec⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ L) rfl hcn
    obtain ⟨h', e'⟩ := h
    have ec' : ct a (.some c₁ c₂ hcn) = (.some _ _ hcn' : PtL a L) := ec
    rw [ec'] at e'
    simp only [WeierstrassCurve.Affine.Point.some.injEq] at e'
    exact ⟨c₁, e'.1⟩

theorem auxiliaryReduction_holds : PullIsPullback := by
  intro l _ Ω κ _ _ b a ε k Λ F _ _ M τ r S X U Φ v i hOn hLi z n
  obtain ⟨hNc, c, hc⟩ := hOn
  obtain ⟨⟨x, hx, y, hy, hτ, hLt, hx', hy'⟩, -⟩ := hLi ()
  obtain ⟨hSh, hUp, -, -⟩ := Φ.ok ()
  exact pullback_on_classes_of_parts_holds l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X U i (v i) x y hx hy hτ (hLt i).2.2 hNc
    (fun i' h => constant_point_fst_mem_range_algebraMap (c := c) (y := M.red i' y) (by rw [← hc i' h]; exact (hLt i').2.2))
    (Φ.x ()) (Φ.y ()) (Φ.e ()) (Φ.J' ()) hx' hy' hSh hUp z n

end ProPGrothendieck.ProPGrothendieckLemmas
