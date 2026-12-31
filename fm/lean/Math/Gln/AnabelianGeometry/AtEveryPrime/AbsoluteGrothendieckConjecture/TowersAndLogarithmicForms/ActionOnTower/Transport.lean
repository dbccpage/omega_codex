import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Transport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Defs

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem galoisComponent_mul₂_atEveryPrime (f g : ArithSemidirectProduct₂AtEveryPrime A) : galoisComponent₂AtEveryPrime (f * g) = galoisComponent₂AtEveryPrime f * galoisComponent₂AtEveryPrime g := by
  simp [galoisComponent₂AtEveryPrime]

theorem galoisComponent_inv₄_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : galoisComponent₂AtEveryPrime f⁻¹ = (galoisComponent₂AtEveryPrime f)⁻¹ := by
  simp [galoisComponent₂AtEveryPrime]

theorem galoisComponent_one₂_atEveryPrime : galoisComponent₂AtEveryPrime (1 : ArithSemidirectProduct₂AtEveryPrime A) = 1 := by
  simp [galoisComponent₂AtEveryPrime]

theorem e3_tr_mul_atEveryPrime (f g : ArithSemidirectProduct₂AtEveryPrime A) (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime (f * g) w = e3_tr_atEveryPrime f (e3_tr_atEveryPrime g w) := by
  funext v
  simp only [e3_tr_atEveryPrime, mul_inv_rev, kernelConj_mul_atEveryPrime, galoisComponent_mul₂_atEveryPrime, e3_chi_mul]
  rw [galois_smul_mul_padicComplex (galoisComponent₂AtEveryPrime f) (chi p (galoisComponent₂AtEveryPrime g)), e3_smul_chi, e3_smul_mul, mul_assoc]

theorem e3_tr_one_atEveryPrime (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime (1 : ArithSemidirectProduct₂AtEveryPrime A) w = w := by
  funext v
  simp only [e3_tr_atEveryPrime, inv_one, kernelConj_one_atEveryPrime, galoisComponent_one₂_atEveryPrime, e3_chi_one, one_mul, e3_smul_one]

theorem e3_tr_inv_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime f⁻¹ (e3_tr_atEveryPrime f w) = w := by
  rw [← e3_tr_mul_atEveryPrime, inv_mul_cancel, e3_tr_one_atEveryPrime]

theorem transport_transport_inv_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (w : X.F → ℂ_[p]) : e3_tr_atEveryPrime f (e3_tr_atEveryPrime f⁻¹ w) = w := by
  rw [← e3_tr_mul_atEveryPrime, mul_inv_cancel, e3_tr_one_atEveryPrime]

theorem conjugateSubgroup_inv_conjugateSubgroup₂_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (V : Subgroup X.F) : conjugateSubgroup₄AtEveryPrime f⁻¹ (conjugateSubgroup₄AtEveryPrime f V) = V := by
  rw [← conjugateSubgroup_mul₂_atEveryPrime, inv_mul_cancel, conjugateSubgroup_one₂_atEveryPrime]

theorem conjugateSubgroup_conjugateSubgroup_inv₂_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (V : Subgroup X.F) : conjugateSubgroup₄AtEveryPrime f (conjugateSubgroup₄AtEveryPrime f⁻¹ V) = V := by
  rw [← conjugateSubgroup_mul₂_atEveryPrime, mul_inv_cancel, conjugateSubgroup_one₂_atEveryPrime]

end

end AbsoluteGrothendieck.CrossedProductTowers.E3
