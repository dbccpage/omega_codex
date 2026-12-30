module

public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Depth

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

private lemma mem_nonZeroDivisors_of_isSMulRegular {A : Type} [CommRing A] {x : A}
    (hx : IsSMulRegular A x) : x ∈ nonZeroDivisors A :=
  mem_nonZeroDivisors_iff_right.mpr fun y hy ↦
    hx.right_eq_zero_of_smul (by rw [smul_eq_mul, mul_comm, hy])

theorem localization_intersection_of_dvd_holds : LocalizationIntersectionOfDvd := by
  intro A _ a b ha hb hdvd z ⟨u, m, hu⟩ ⟨v, n, hv⟩
  have hinj : Function.Injective (algebraMap A (Localization.Away (a * b))) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_isSMulRegular (ha.mul hb)))
  obtain ⟨t, rfl, -⟩ := hdvd m n u v <| hinj <| by
    rw [map_mul, map_mul, ← hu, ← hv]
    ring
  have hunit : IsUnit (algebraMap A (Localization.Away (a * b)) (a ^ m)) :=
    map_pow (algebraMap A (Localization.Away (a * b))) a m ▸
      (IsLocalization.Away.isUnit_of_dvd (a * b) (dvd_mul_right a b)).pow m
  refine ⟨t, hunit.mul_left_inj.mp ?_⟩
  rw [hu, map_mul]
  exact mul_comm _ _

end AbcNumberFields.ThetaHeights.Ring
