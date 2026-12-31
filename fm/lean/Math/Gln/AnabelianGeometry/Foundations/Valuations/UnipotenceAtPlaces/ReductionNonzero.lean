import Gln.AnabelianGeometry.Foundations.Valuations.UnipotenceAtPlaces.Transcendence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ReductionOfUnits

open FrobeniusLevelData Polynomial ThetaIterateSubring

variable {X : FrobeniusLevelData}

theorem pow_xw_eq_pow_sum_of_pow_eq_self {M : Type} [Monoid M] (q : ℕ) {t : ℕ} (e : M) (he : e ^ q = e) (j : Fin t) :
    ∀ u : List (Fin t → ℕ), e ^ (PsiSemilinearData.xw q u j) = e ^ ((u.map (fun d => d j)).sum) := by
  intro u
  induction u with
  | nil => simp [PsiSemilinearData.xw]
  | cons d u ih =>
    simp only [PsiSemilinearData.xw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.map_cons, List.sum_cons]
    rw [pow_add, pow_add, pow_mul, he, ih]

theorem red_H (j : Fin X.t) : X.red (X.H j) = X.hb j ^ (X.q ^ (X.κ - 1)) := by
  unfold FrobeniusLevelData.H FrobeniusLevelData.hb; rw [map_pow]

theorem reduction_units_inv (j : Fin X.t) : X.red (((X.h j)⁻¹ : X.Aˣ) : X.A) = (X.hb j)⁻¹ := by
  unfold FrobeniusLevelData.hb
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, Units.inv_mul, map_one]

theorem red_Hi (j : Fin X.t) : X.red (InverseGeneratorPower j) = (X.hb j)⁻¹ ^ (X.q ^ (X.κ - 1)) := by
  unfold InverseGeneratorPower; rw [map_pow, reduction_units_inv]

theorem hb_ne (j : Fin X.t) : X.hb j ≠ 0 := by
  intro h
  have := congrArg X.red (Units.mul_inv (X.h j))
  rw [map_mul, map_one] at this
  unfold FrobeniusLevelData.hb at h
  rw [h, zero_mul] at this
  exact zero_ne_one this

end ReductionOfUnits
end Hzk
end G
end PadicSections
