import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.DivisibilityStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.SeriesOfParameter
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem prod_X_sub_pow_eq_prod_fiberwise {B ι : Type} [CommRing B] (Jf : Finset ι) (yy : ι → B) (e : ι → ℕ) :
    ∏ s ∈ Jf, (PowerSeries.X - algebraMap B (PowerSeries B) (yy s)) ^ e s =
      (PowerSeries.X : PowerSeries B) ^ (∑ s ∈ Jf.filter (fun s => yy s = 0), e s) *
      ∏ z ∈ (Jf.image yy).erase 0, (PowerSeries.X - algebraMap B (PowerSeries B) z) ^ (∑ s ∈ Jf.filter (fun s => yy s = z), e s) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := yy) (t := Jf.image yy) (fun i hi => Finset.mem_image_of_mem yy hi)]
  have hf : ∀ z, ∏ s ∈ Jf.filter (fun s => yy s = z), (PowerSeries.X - algebraMap B (PowerSeries B) (yy s)) ^ e s =
      (PowerSeries.X - algebraMap B (PowerSeries B) z) ^ (∑ s ∈ Jf.filter (fun s => yy s = z), e s) := by
    intro z
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2]
  simp only [hf]
  by_cases h0 : (0 : B) ∈ Jf.image yy
  · rw [← Finset.mul_prod_erase _ _ h0, map_zero, sub_zero]
  · rw [Finset.erase_eq_of_notMem h0]
    have he : Jf.filter (fun s => yy s = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs h
      exact h0 (h ▸ Finset.mem_image_of_mem yy hs)
    rw [he, Finset.sum_empty, pow_zero, one_mul]
end PadicSections.G.LocalCurveModels
