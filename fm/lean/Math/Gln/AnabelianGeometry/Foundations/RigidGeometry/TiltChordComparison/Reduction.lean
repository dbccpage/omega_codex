import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.Defs
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem tilt_chord_comparison_of_parts (hP : ChordMapOnCovers) (hMx : TiltSeriesChordHypotheses₂) (hMa : CoverMapIsTiltChordMap) (hMb : ChordMapIsPullback) : TiltCoverMapIsPullback := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp z n
  obtain ⟨hAlg, h2, hla1, hla2, hxA, hyA, hxn, hyn, heq, ht2, ht3, hlead⟩ :=
    hMx l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp
  obtain ⟨φ, hφ1, hφ2⟩ := hP r (IntegerSubring₃ k) B U.K S.D U.C (algebraMap κ B a) _ _ e 0 hAlg le_rfl zero_lt_one h2 hla1 hla2 hxA hyA
    hxn hyn heq ht2 ht3 hlead
  have hph : IsExactChordMap U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e φ := ⟨hφ1, hφ2⟩
  have ha := hMa l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hph z n
  have hG : φ (Y.β z n) ∈ U.C.toCe.G 1 := by rw [← ha]; exact ((U.ψ (J' z)).1 n).2
  have hb := hMb l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hph z n hG
  have he : (U.ψ (J' z)).1 n = ⟨φ (Y.β z n), hG⟩ := Subtype.ext ha
  unfold TiltedModelCover.mu
  rw [he]
  exact hb

end PadicSections.G.LocalCurveModels
