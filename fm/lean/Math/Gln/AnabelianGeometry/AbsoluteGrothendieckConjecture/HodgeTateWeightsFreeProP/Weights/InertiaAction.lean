import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime]

theorem inertia_smul_add (s : padicInertiaSubgroup p) (a b : ℂ_[p]) : s • (a + b) = s • a + s • b :=
  map_add (galoisExtendCompletion (s : padicAbsGaloisGroup p)) a b

theorem padicInertia_smul_sub (s : padicInertiaSubgroup p) (a b : ℂ_[p]) : s • (a - b) = s • a - s • b :=
  map_sub (galoisExtendCompletion (s : padicAbsGaloisGroup p)) a b

theorem padicInertia_smul_mul (s : padicInertiaSubgroup p) (a b : ℂ_[p]) : s • (a * b) = s • a * s • b :=
  map_mul (galoisExtendCompletion (s : padicAbsGaloisGroup p)) a b

theorem inertia_smul_one (s : padicInertiaSubgroup p) : s • (1 : ℂ_[p]) = 1 :=
  map_one (galoisExtendCompletion (s : padicAbsGaloisGroup p))

theorem padicInertia_smul_zero (s : padicInertiaSubgroup p) : s • (0 : ℂ_[p]) = 0 :=
  map_zero (galoisExtendCompletion (s : padicAbsGaloisGroup p))

theorem padicInertia_smul_sum {ι : Type} (t : Finset ι) (s : padicInertiaSubgroup p) (f : ι → ℂ_[p]) :
    s • (∑ i ∈ t, f i) = ∑ i ∈ t, s • f i :=
  map_sum (galoisExtendCompletion (s : padicAbsGaloisGroup p)) f t

theorem inertia_mul_smul (s t : padicInertiaSubgroup p) (a : ℂ_[p]) : (s * t) • a = s • (t • a) :=
  mul_smul (s : padicAbsGaloisGroup p) (t : padicAbsGaloisGroup p) a

theorem padicInertia_smul_inv_smul (s : padicInertiaSubgroup p) (a : ℂ_[p]) : s • (s⁻¹ • a) = a := by
  rw [← inertia_mul_smul, mul_inv_cancel]
  exact one_smul (padicAbsGaloisGroup p) a

theorem inertia_inv_smul_smul (s : padicInertiaSubgroup p) (a : ℂ_[p]) : s⁻¹ • (s • a) = a := by
  rw [← inertia_mul_smul, inv_mul_cancel]
  exact one_smul (padicAbsGaloisGroup p) a

theorem padicInertia_smul_injective (s : padicInertiaSubgroup p) {a b : ℂ_[p]} (h : s • a = s • b) : a = b := by
  rw [← inertia_inv_smul_smul s a, h, inertia_inv_smul_smul]

theorem eq_zero_of_padicInertia_smul_eq_zero (s : padicInertiaSubgroup p) {a : ℂ_[p]} (h : s • a = 0) : a = 0 :=
  padicInertia_smul_injective s (h.trans (padicInertia_smul_zero s).symm)

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
