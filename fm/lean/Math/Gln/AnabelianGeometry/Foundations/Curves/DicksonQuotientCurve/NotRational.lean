import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.DegreeGenusStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.NoRationalRoot

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

theorem dicksonCurve_notMem_adjoin {K Y : Type} [Field K] [CharP K 2] [Field Y] [Algebra K Y] (a : K) {z y : Y}
    (hz : Transcendental K z) (hrel : y ^ 2 + y = aeval z (DicksonPolyRec a 21)) :
    y ∉ IntermediateField.adjoin K ({z} : Set Y) := by
  intro hy
  have hinj : Function.Injective (aeval z : K[X] →ₐ[K] Y) := (transcendental_iff_injective).1 hz
  have hφ : nonZeroDivisors K[X] ≤ (nonZeroDivisors Y).comap (aeval z : K[X] →ₐ[K] Y) :=
    fun q hq => mem_nonZeroDivisors_of_ne_zero (by
      intro h0
      exact nonZeroDivisors.ne_zero hq (hinj (by rw [h0, map_zero])))
  let φ : RatFunc K →ₐ[K] Y := RatFunc.liftAlgHom (aeval z) hφ
  have hφp : ∀ q : K[X], φ (algebraMap K[X] (RatFunc K) q) = aeval z q := fun q => by
    have h := RatFunc.liftAlgHom_apply_div' (aeval z) hφ q 1
    rw [map_one, map_one, div_one, map_one, div_one] at h
    exact h
  have hle : IntermediateField.adjoin K ({z} : Set Y) ≤ φ.fieldRange := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨RatFunc.X, by rw [← RatFunc.algebraMap_X]; change φ _ = z; rw [hφp, aeval_X]⟩
  obtain ⟨r, hr⟩ := hle hy
  change φ r = y at hr
  have hD := (dicksonPolyRec_monic_natDegree a 21 (by norm_num)).2
  have h2 : r ^ 2 - r = algebraMap K[X] (RatFunc K) (DicksonPolyRec a 21) := by
    apply φ.toRingHom.injective
    have : CharP (RatFunc K) 2 :=
      charP_of_injective_algebraMap (algebraMap K (RatFunc K)).injective 2
    have hm : (-r) = r := by rw [neg_eq_iff_add_eq_zero, CharTwo.add_self_eq_zero]
    rw [sub_eq_add_neg, hm]
    change φ (r ^ 2 + r) = φ (algebraMap K[X] (RatFunc K) (DicksonPolyRec a 21))
    rw [map_add, map_pow, hr, hrel, hφp]
  exact pow_sub_self_ne_polynomial_of_not_dvd 2 le_rfl (DicksonPolyRec a 21) (by rw [hD]; norm_num) (by rw [hD]; decide) r h2

end G
end PadicSections
