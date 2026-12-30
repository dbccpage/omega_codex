import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.NormBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem tiltSeriesChordHypotheses_holds : TiltSeriesChordHypotheses₂ := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp
  obtain ⟨hl2, hSs, -, -, ⟨c₀, hcj, hcr⟩, -, -⟩ := E.ok
  have hOk := hSs.1
  have hTt := Y.tt.1
  have hι : S.C.ι = (IntegerSubring₃ k).subtype := S.V.md.1
  have h2 : ‖(2 : B)‖ = 1 := by
    have h3 := norm_algebraMap_residue_eq_one Y 2 (by
      rw [show ((2 : b.O) : Ω) = 2 from rfl, map_ofNat]; exact norm_two_padicComplex_eq_one₂ l hl2)
    rwa [map_ofNat, map_ofNat] at h3
  have hla : ‖algebraMap κ B a‖ = 1 := by
    rw [← hcr]; exact norm_algebraMap_residue_eq_one Y c₀ (norm_eq_one_of_residue_ne_zero₃ b c₀ (by rw [hcr]; exact hOk.2.1))
  have hla' : ‖algebraMap κ B a - 1‖ = 1 := by
    have hd : b.r (c₀ - 1) ≠ 0 := by rw [map_sub, map_one, hcr]; exact sub_ne_zero.2 hOk.2.2
    have h3 := norm_algebraMap_residue_eq_one Y (c₀ - 1) (norm_eq_one_of_residue_ne_zero₃ b _ hd)
    rwa [map_sub, map_one, hcr, map_sub, map_one] at h3
  have hx'1 : ‖x'‖ ≤ 1 := hSh.2.2.1
  have hy'1 : ‖y'‖ ≤ 1 := hSh.2.2.2.1
  have hokx : HasIntegralCoefficients S.C x' := fun j n =>
    mem_integerSubring_iff.2 ⟨((hSh.2.2.2.2.2 j).1 n).1, norm_coeff_le_one_of_norm_le_one S.C hx'1 j n⟩
  have hoky : HasIntegralCoefficients S.C y' := fun j n =>
    mem_integerSubring_iff.2 ⟨((hSh.2.2.2.2.2 j).1 n).2.1, norm_coeff_le_one_of_norm_le_one S.C hy'1 j n⟩
  have hla0 : (E.la : ℂ_[l]) ∈ IntegerSubring₃ k := E.la.2
  have h1o : (1 : ℂ_[l]) ∈ IntegerSubring₃ k := Subring.one_mem _
  have hιla : U.C.ι ⟨(E.la : ℂ_[l]), hla0⟩ = algebraMap κ B a := by
    rw [tilt_coeffMap_eq_algebraMap_residue U hla0 c₀ hcj, hcr]
  have hyp455 := hasIntegralCoefficients_const S.C h1o
  have hokl := hasIntegralCoefficients_const S.C hla0
  have hM1 : TiltSeries U.C S.C (S.C.c 1) = 1 := by
    rw [tiltSeries_const U.C S.C h1o, show (⟨1, h1o⟩ : IntegerSubring₃ k) = 1 from rfl, map_one, map_one]
  have heq := congrArg (TiltSeries U.C S.C) hSh.2.2.2.2.1
  have hc1 : (1 : S.K) = S.C.c 1 := (map_one S.C.c).symm
  rw [sq, tiltSeries_mul U.C S.C hoky hoky, hc1,
    tiltSeries_mul U.C S.C (hasIntegralCoefficients_mul S.C hokx (hasIntegralCoefficients_sub S.C hokx hyp455)) (hasIntegralCoefficients_sub S.C hokx hokl),
    tiltSeries_mul U.C S.C hokx (hasIntegralCoefficients_sub S.C hokx hyp455), tiltSeries_sub U.C S.C hokx hyp455,
    tiltSeries_sub U.C S.C hokx hokl, hM1, tiltSeries_const U.C S.C hla0, hιla] at heq
  refine ⟨hTt.ul.2.1, h2, hla, hla', tiltSeries_mem_affine_subring U.C S.C hι hokx hSh.1, tiltSeries_mem_affine_subring U.C S.C hι hoky hSh.2.1,
    norm_tiltSeries_le_one U.C S.C hokx, norm_tiltSeries_le_one U.C S.C hoky, by rw [sq]; exact heq, fun j n hn => ?_, fun j n hn => ?_, fun j hj => ?_⟩
  · rw [coeff_tiltSeries U.C S.C hokx, toIntegerSubring_of_mem (hokx j n), tilt_coeffMap_eq_zero_of_norm_lt_one U (hokx j n) (((hSh.2.2.2.2.2 j).1 n).2.2.1 hn),
      norm_zero]
  · rw [coeff_tiltSeries U.C S.C hoky, toIntegerSubring_of_mem (hoky j n), tilt_coeffMap_eq_zero_of_norm_lt_one U (hoky j n) (((hSh.2.2.2.2.2 j).1 n).2.2.2 hn),
      norm_zero]
  · rw [coeff_tiltSeries U.C S.C hokx, toIntegerSubring_of_mem (hokx j _)]
    exact norm_tilt_coeffMap_eq_one U (hokx j _) ((hSh.2.2.2.2.2 j).2 hj)

end PadicSections.G.LocalCurveModels
