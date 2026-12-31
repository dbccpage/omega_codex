import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.NormOne
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section MF
variable {l r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {D : PolarGapData r (IntegerSubring₃ k)} {B K' K : Type} [NormedField B] [NormedCommRing K']
  [NormedCommRing K] (C' : PolarGapLaurentChart D B K') (C : PolarGapLaurentChart D ℂ_[l] K)

theorem iota_eq_of_val_eq {c c' : IntegerSubring₃ k} (hc : c.1 = c'.1) : C'.ι c = C'.ι c' := by
  rw [Subtype.ext hc]

theorem tiltSeries_mem_affine_subring (hι : C.ι = (IntegerSubring₃ k).subtype) {x : K} (hx : HasIntegralCoefficients C x) (hA : x ∈ C.A) : TiltSeries C' C x ∈ C'.A := by
  rw [(C'.ft _).1]
  intro j n
  have h := ((C.ft x).1.1 hA) j n
  have hg : ∀ p, po (C.co x) p * C.ι (D.a p j n) ∈ IntegerSubring₃ k := fun p => by
    rw [hι]; exact Subring.mul_mem _ (hx p.1 _) (D.a p j n).2
  have h2 := (hasSum_coeffMap_toIntegerSubring C' hg h).2
  have hs : C.co x j n - (if n = 0 then C.co x 0 0 else 0) ∈ IntegerSubring₃ k := by
    split_ifs
    · exact Subring.sub_mem _ (hx j n) (hx 0 0)
    · rw [sub_zero]; exact hx j n
  convert h2 using 1
  · funext p
    conv_lhs => unfold po
    rw [coeff_tiltSeries C' C hx, toIntegerSubring_of_mem (hg p), toIntegerSubring_of_mem (hx p.1 _), ← map_mul]
    exact iota_eq_of_val_eq C' (by simp [hι, po])
  · rw [toIntegerSubring_of_mem hs]
    split_ifs with hn
    · rw [coeff_tiltSeries C' C hx, coeff_tiltSeries C' C hx, toIntegerSubring_of_mem (hx j n), toIntegerSubring_of_mem (hx 0 0), ← map_sub]
      exact iota_eq_of_val_eq C' rfl
    · rw [sub_zero, coeff_tiltSeries C' C hx, toIntegerSubring_of_mem (hx j n)]
      exact iota_eq_of_val_eq C' (by simp)

theorem norm_tiltSeries_le_one {x : K} (hx : HasIntegralCoefficients C x) : ‖TiltSeries C' C x‖ ≤ 1 :=
  (C'.nr _ 1 zero_le_one).2 fun j n => by
    rw [coeff_tiltSeries C' C hx]
    refine (C'.io _).trans ?_
    rw [toIntegerSubring_of_mem (hx j n)]
    exact norm_le_one_of_mem_integerSubring (hx j n)
end MF

end PadicSections.G.LocalCurveModels
