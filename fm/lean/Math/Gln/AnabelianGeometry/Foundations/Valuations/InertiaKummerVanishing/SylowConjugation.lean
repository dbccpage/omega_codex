import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.InertiaClosed

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem conj_closure (g x w : GK K)
    (hw : w ∈ closure (Subgroup.zpowers x : Set (GK K))) :
    g * w * g⁻¹ ∈ closure (Subgroup.zpowers (g * x * g⁻¹) : Set (GK K)) := by
  have hf : Continuous (fun y : GK K => g * y * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine closure_mono ?_ (image_closure_subset_closure_image hf ⟨w, hw, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  exact Subgroup.mem_zpowers_iff.2 ⟨j, by rw [conj_zpow]⟩

theorem inertialMemSylowClosure_holds : InertialMemSylowClosure := by
  intro K _ l D m s ta hta z hzfix hzI hzP
  obtain ⟨hfix, hI, hP, hS⟩ := hta
  obtain ⟨c, hcfix, hcI, hc⟩ := hS z hzfix hzI hzP
  have hcI' : c⁻¹ ∈ absGaloisInertiaSubgroup s := (absGaloisInertiaSubgroup s).inv_mem (show c ∈ absGaloisInertiaSubgroup s from hcI)
  refine ⟨c⁻¹ * ta * c⁻¹⁻¹, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact mul_mem (mul_mem (inv_mem hcfix) hfix) (inv_mem (inv_mem hcfix))
  · show c⁻¹ * ta * c⁻¹⁻¹ ∈ absGaloisInertiaSubgroup s
    exact mul_mem (mul_mem hcI' (show ta ∈ absGaloisInertiaSubgroup s from hI))
      ((absGaloisInertiaSubgroup s).inv_mem hcI')
  · intro N hN
    let f : GK K →* GK K := (MulAut.conj c⁻¹).toMonoidHom
    have hfe : ∀ y, f y = c⁻¹ * y * c⁻¹⁻¹ := fun y => rfl
    have hf : Continuous f := by
      have : (f : GK K → GK K) = fun y => c⁻¹ * y * c⁻¹⁻¹ := funext hfe
      rw [this]; exact (continuous_const.mul continuous_id).mul continuous_const
    obtain ⟨a, ha⟩ := hP (N.comap f) (hN.preimage hf)
    refine ⟨a, ?_⟩
    have h1 := Subgroup.mem_comap.1 ha
    rw [map_pow, hfe] at h1
    exact h1
  · intro y hy hyI hyP
    obtain ⟨c1, hyp376, hc1I, hc1⟩ := hS y hy hyI hyP
    refine ⟨c⁻¹ * c1, mul_mem (inv_mem hcfix) hyp376,
      show c⁻¹ * c1 ∈ absGaloisInertiaSubgroup s from mul_mem hcI' hc1I, ?_⟩
    have := conj_closure c⁻¹ ta _ hc1
    have e : c⁻¹ * (c1 * y * c1⁻¹) * c⁻¹⁻¹ = c⁻¹ * c1 * y * (c⁻¹ * c1)⁻¹ := by group
    rw [e] at this
    exact this
  · have := conj_closure c⁻¹ ta _ hc
    have e : c⁻¹ * (c * z * c⁻¹) * c⁻¹⁻¹ = z := by group
    rw [e] at this
    exact this

end G
end PadicSections

end
