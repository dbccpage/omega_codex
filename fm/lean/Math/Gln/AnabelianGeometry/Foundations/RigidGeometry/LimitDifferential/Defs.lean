import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LimitDifferential.LimitExistence
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
section D
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K)
include C

def LimitLogDeriv (z : C.toCe.Z l) : K := if h : ∃ a, IsLogDerivLimit₂ C z a then Classical.choose h else 0

theorem isLogDerivLimit_limitLogDeriv (hN1 : N1) (hL1 : L1) (hL3 : L3) (z : C.toCe.Z l) (hz : C.toCe.at z 0 = 0) :
    IsLogDerivLimit₂ C z (LimitLogDeriv C z) := by
  have h := exists_isLogDerivLimit C hN1 hL1 hL3 z hz
  unfold LimitLogDeriv; rw [dif_pos h]; exact Classical.choose_spec h

theorem levelComponent_add (z z' : C.toCe.Z l) (n : ℕ) : C.toCe.at (z + z') n = C.toCe.at z n + C.toCe.at z' n := rfl

theorem levelDatum_mul (hN1 : N1) (z z' : C.toCe.Z l) (n : ℕ) (u x y u' x' y' : K)
    (h : IsLevelDatum C z n u x y) (h' : IsLevelDatum C z' n u' x' y') : IsLevelDatum C (z + z') n (u * u') (x * x') (y * y') := by
  obtain ⟨hx, hy, hu, ux, uy, hc, he⟩ := h
  obtain ⟨hx', hy', hu', ux', uy', hc', he'⟩ := h'
  refine ⟨mul_mem hx hx', mul_mem hy hy', oneUnit_mul₂ C _ _ hu hu', oneUnit_mul₂ C _ _ ux ux',
    oneUnit_mul₂ C _ _ uy uy', ?_, ?_⟩
  · rw [levelComponent_add, hc, hc', unit_class_mul C hN1 _ _ (isUnit_of_oneUnit₂ C u hu) (isUnit_of_oneUnit₂ C u' hu')]
  · rw [mul_pow, he, he']; ring

theorem limitLogDeriv_add (hN1 : N1) (hL1 : L1) (hL3 : L3) (z z' : C.toCe.Z l) (hz : C.toCe.at z 0 = 0)
    (hz' : C.toCe.at z' 0 = 0) : LimitLogDeriv C (z + z') = LimitLogDeriv C z + LimitLogDeriv C z' := by
  have := C.um.1
  have hzz : C.toCe.at (z + z') 0 = 0 := by rw [levelComponent_add, hz, hz', add_zero]
  refine isLogDerivLimit_unique C hN1 _ hzz _ _ (isLogDerivLimit_limitLogDeriv C hN1 hL1 hL3 _ hzz)
    (isLogDerivLimit_of_exists_levelDatum C hN1 hL1 hL3 _ _ fun n => ?_)
  obtain ⟨u, x, y, hd⟩ := exists_levelDatum C hN1 z hz n
  obtain ⟨u', x', y', hd'⟩ := exists_levelDatum C hN1 z' hz' n
  refine ⟨_, _, _, levelDatum_mul C hN1 z z' n u x y u' x' y' hd hd', ?_⟩
  rw [laurentLogarithmicDerivative_mul C hL1 _ _ (isUnit_of_oneUnit₂ C x hd.2.2.2.1) (isUnit_of_oneUnit₂ C x' hd'.2.2.2.1)]
  have e : LaurentLogarithmicDerivative C x + LaurentLogarithmicDerivative C x' - (LimitLogDeriv C z + LimitLogDeriv C z') =
    (LaurentLogarithmicDerivative C x - LimitLogDeriv C z) + (LaurentLogarithmicDerivative C x' - LimitLogDeriv C z') := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (isLogDerivLimit_limitLogDeriv C hN1 hL1 hL3 z hz n u x y hd) (isLogDerivLimit_limitLogDeriv C hN1 hL1 hL3 z' hz' n u' x' y' hd'))

theorem norm_limitLogDeriv_le_one (hN1 : N1) (hL1 : L1) (hL3 : L3) (z : C.toCe.Z l) (hz : C.toCe.at z 0 = 0) :
    ‖LimitLogDeriv C z‖ ≤ 1 := by
  have hd : IsLevelDatum C z 0 1 1 1 := ⟨one_mem _, one_mem _, oneUnit_one, oneUnit_one, oneUnit_one,
    by rw [hz, unitClass_one_eq_zero C], by simp⟩
  have := isLogDerivLimit_limitLogDeriv C hN1 hL1 hL3 z hz 0 1 1 1 hd
  rwa [laurentLogarithmicDerivative_one C hL1, zero_sub, norm_neg, pow_zero, inv_one] at this

end D
end PadicSections.G.LocalCurveModels
