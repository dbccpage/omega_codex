import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.Defs
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
section H
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ]
  [Field F] [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r}

theorem sequence_lift_sub (X : ModelInDiscsAtInfinity M τ S.C) {y y' : ℕ → Pic Ω F} {z z' : S.Z} (h : X.PicardSequenceMapsTo y z) (h' : X.PicardSequenceMapsTo y' z') :
    X.PicardSequenceMapsTo (fun n => y n - y' n) (z - z') := fun n => by
  obtain ⟨h1, e1⟩ := h n
  obtain ⟨h2, e2⟩ := h' n
  refine ⟨M.SameDiscClasses.sub_mem h1 h2, ?_⟩
  show S.at z n - S.at z' n = _
  rw [e1, e2, ← map_sub]
  rfl

theorem eq_of_sequence_lift (X : ModelInDiscsAtInfinity M τ S.C) {y : ℕ → Pic Ω F} {z z' : S.Z} (h : X.PicardSequenceMapsTo y z) (h' : X.PicardSequenceMapsTo y z') : z = z' :=
  cover_point_ext_of_levels z z' fun n => by
    obtain ⟨h1, e1⟩ := h n
    obtain ⟨h2, e2⟩ := h' n
    rw [e1, e2]
end H
end PadicSections.G.LocalCurveModels
