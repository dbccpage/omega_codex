import Mathlib

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Js
open Module
noncomputable section

variable {CC J κ : Type} [Field CC] [AddCommGroup J] [Module CC J] [Fintype κ] [DecidableEq κ]

theorem basis_equivFun_sum_smul (Bs : Basis κ CC J) (a : κ → CC) (s : κ) : Bs.equivFun (∑ t, a t • Bs t) s = a s := by
  rw [← Bs.equivFun_symm_apply, LinearEquiv.apply_symm_apply]

theorem pow_mul_basis_equivFun_eq_add_sub_one_mul_sum (Bs : Basis κ CC J) (nbar : J) (χ : CC) (w : ℤ) (sl : κ → CC) (Φe θ ε : κ → J)
    (hkey : χ ^ w • nbar = ∑ t, sl t • Φe t) (hΦ : ∀ t, Φe t = Bs t + (χ - 1) • (ε t + θ t)) (s : κ) :
    χ ^ w * Bs.equivFun nbar s =
      sl s + (χ - 1) * ∑ t, (Bs.equivFun (θ t) s + Bs.equivFun (ε t) s) * sl t := by
  have h1 := congrFun (congrArg Bs.equivFun hkey) s
  simp only [map_smul, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hΦ, map_add,
    Pi.add_apply, Basis.equivFun_self, Pi.single_apply] at h1
  rw [h1]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.mul_sum]
  rw [add_right_inj]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => by ring

theorem basis_equivFun_eq_of_eq_sum_smul (Bs : Basis κ CC J) (nbar : J) (sl : κ → CC) (hkey : nbar = ∑ t, sl t • Bs t) (s : κ) :
    Bs.equivFun nbar s = sl s := by
  rw [hkey, basis_equivFun_sum_smul]

theorem sum_smul_eq_smul_of_basis_eigen_equations (Bs : Basis κ CC J) (nbar : J) (lam : κ → CC) (θ : κ → J) (w : CC)
    (hn : nbar = ∑ t, lam t • Bs t) (hμ : ∀ s, w * lam s - ∑ t, Bs.equivFun (θ t) s * lam t = 0) :
    ∑ t, lam t • θ t = w • nbar := by
  apply Bs.equivFun.injective
  funext s
  rw [hn, map_smul, Pi.smul_apply, basis_equivFun_sum_smul, smul_eq_mul, map_sum, Finset.sum_apply]
  have := hμ s
  rw [sub_eq_zero] at this
  rw [this]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Js
