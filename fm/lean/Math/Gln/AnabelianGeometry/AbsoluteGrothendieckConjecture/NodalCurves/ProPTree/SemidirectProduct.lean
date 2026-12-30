import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Basic

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
noncomputable section
open SemidirectProduct
variable (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q]

abbrev pt_M : Type := Multiplicative (Q → ZMod p)

def pt_act : Q →* MulAut (pt_M p Q) where
  toFun q :=
    { toFun := fun a => Multiplicative.ofAdd fun x => Multiplicative.toAdd a (x * q)
      invFun := fun a => Multiplicative.ofAdd fun x => Multiplicative.toAdd a (x * q⁻¹)
      left_inv := fun a => by
        simp
      right_inv := fun a => by
        simp
      map_mul' := fun a b => rfl }
  map_one' := by
    refine MulEquiv.ext fun a => ?_
    show (fun x => Multiplicative.toAdd a (x * 1)) = _
    funext x
    rw [mul_one]
    rfl
  map_mul' := fun q q' => by
    refine MulEquiv.ext fun a => ?_
    show (fun x => Multiplicative.toAdd a (x * (q * q'))) = fun x => Multiplicative.toAdd a (x * q * q')
    funext x
    rw [mul_assoc]

abbrev pt_P : Type := pt_M p Q ⋊[pt_act p Q] Q

variable {p Q}

theorem pt_mul_left (g h : pt_P p Q) (x : Q) :
    Multiplicative.toAdd (g * h).left x =
      Multiplicative.toAdd g.left x + Multiplicative.toAdd h.left (x * g.right) := rfl

theorem pt_inv_left (g : pt_P p Q) (x : Q) :
    Multiplicative.toAdd g⁻¹.left x = - Multiplicative.toAdd g.left (x * g.right⁻¹) := rfl

theorem pt_inl_left (a : pt_M p Q) (x : Q) :
    Multiplicative.toAdd (inl a : pt_P p Q).left x = Multiplicative.toAdd a x := rfl

theorem pt_inr_left (q : Q) (x : Q) : Multiplicative.toAdd (inr q : pt_P p Q).left x = 0 := rfl

variable (p Q)

theorem pt_fin [Finite Q] : Finite (pt_P p Q) := by
  have : Finite (pt_M p Q) := Finite.of_equiv (Q → ZMod p) Multiplicative.ofAdd
  exact Finite.of_equiv _ SemidirectProduct.equivProd.symm

variable {p Q}

theorem isPGroup_functionSemidirectProduct (hQ : IsPGroup p Q) : IsPGroup p (pt_P p Q) := by
  intro g
  obtain ⟨j, hj⟩ := hQ g.right
  refine ⟨j + 1, ?_⟩
  have h1 : (g ^ p ^ j).right = 1 := by
    rw [← rightHom_eq_right, map_pow, rightHom_eq_right, hj]
  have h2 : g ^ p ^ j = inl (g ^ p ^ j).left := SemidirectProduct.ext rfl (by rw [h1]; rfl)
  have h3 : ((g ^ p ^ j).left) ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    funext y
    rw [toAdd_pow]
    show (p : ℕ) • Multiplicative.toAdd (g ^ p ^ j).left y = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [pow_succ, pow_mul, h2, ← map_pow, h3, map_one]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
