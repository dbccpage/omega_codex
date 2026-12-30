import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.LogarithmOnClasses
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem padicLogarithm_of_oneUnitNormalForm (hN1 : N1) : N3 := by
  intro l K _ C hQ
  obtain ⟨hp, ⟨i, hiA, hiB, hli⟩, hl⟩ := hQ
  have : IsUltrametricDist K := C.um.1
  have : CompleteSpace K := C.um.2.1
  have h1 : ‖(1 : K)‖ ≤ 1 := C.um.2.2.1
  have hI : IsUnit (l : K) := IsUnit.of_mul_eq_one _ hli
  have hinv : Ring.inverse (l : K) = i := by
    calc Ring.inverse (l : K) = Ring.inverse (l : K) * ((l : K) * i) := by rw [hli, mul_one]
      _ = (Ring.inverse (l : K) * (l : K)) * i := by ring
      _ = i := by rw [Ring.inverse_mul_cancel _ hI, one_mul]
  refine ⟨fun u hu => ⟨tendsto_logarithm_approx hp hl h1 hI u hu, hasSum_padicLogarithm_one_sub hp hl h1 hI u hu,
    fun hA => padicLogarithm_mem_closed_subring hp hl h1 hI C.A (subring_A_isClosed C) (hinv ▸ hiA) u hu hA,
    fun hB => padicLogarithm_mem_closed_subring hp hl h1 hI C.B C.um.2.2.2 (hinv ▸ hiB) u hu hB,
    fun v hv => padicLogarithm_mul hp hl h1 hI u v hu hv⟩,
    fun z hz => existsUnique_padicLogarithm_eq hp hl h1 hI z hz,
    exists_logarithm_on_classes_bounded_torsion_ker hN1 l K C ⟨hp, ⟨i, hiA, hiB, hli⟩, hl⟩⟩
end PadicSections.G.LocalCurveModels
