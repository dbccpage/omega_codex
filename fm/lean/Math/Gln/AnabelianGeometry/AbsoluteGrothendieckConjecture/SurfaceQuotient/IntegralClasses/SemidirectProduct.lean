import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.UniversalCrossedHomomorphisms

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable (Φ A : Type) [Group Φ] [AddCommGroup A] [DistribMulAction Φ A]

def actionKernel : Subgroup Φ where
  carrier := {y | ∀ a : A, y • a = a}
  one_mem' := fun a => one_smul Φ a
  mul_mem' := fun {y z} hy hz a => by rw [mul_smul, hz a, hy a]
  inv_mem' := fun {y} hy a => by rw [inv_smul_eq_iff, hy a]

theorem mem_actionKernel (y : Φ) : y ∈ actionKernel Φ A ↔ ∀ a : A, y • a = a := Iff.rfl

instance instNormalActionKernel : (actionKernel Φ A).Normal :=
  ⟨fun n hn g a => by
    show (g * n * g⁻¹) • a = a
    rw [mul_smul, mul_smul, (mem_actionKernel Φ A n).1 hn (g⁻¹ • a), smul_inv_smul]⟩

def lm_ac : Φ →* MulAut (Multiplicative A) where
  toFun y :=
    { toFun := fun n => Multiplicative.ofAdd (y • Multiplicative.toAdd n)
      invFun := fun n => Multiplicative.ofAdd (y⁻¹ • Multiplicative.toAdd n)
      left_inv := fun n => by simp
      right_inv := fun n => by simp
      map_mul' := fun a b => by simp [smul_add] }
  map_one' := by ext n; simp
  map_mul' y z := by ext n; simp [mul_smul]

def faithfulQuotientAction : Φ ⧸ actionKernel Φ A →* MulAut (Multiplicative A) :=
  QuotientGroup.lift (actionKernel Φ A) (lm_ac Φ A) (fun y hy => by
    rw [MonoidHom.mem_ker]
    ext n
    simp [lm_ac, (mem_actionKernel Φ A y).1 hy])

theorem faithfulQuotientAction_mk (y : Φ) (a : A) :
    faithfulQuotientAction Φ A (y : Φ ⧸ actionKernel Φ A) (Multiplicative.ofAdd a) = Multiplicative.ofAdd (y • a) := rfl

abbrev lm_S := Multiplicative A ⋊[faithfulQuotientAction Φ A] (Φ ⧸ actionKernel Φ A)

theorem lm_S_fin [Finite A] (hA : ∃ k : ℕ, ∀ a : A, p ^ k • a = 0) (hfin : Finite (Φ ⧸ actionKernel Φ A))
    (hpg : IsPGroup p (Φ ⧸ actionKernel Φ A)) : Finite (lm_S Φ A) ∧ IsPGroup p (lm_S Φ A) := by
  obtain ⟨k, hk⟩ := hA
  have hNp : IsPGroup p (Multiplicative A) := fun n => ⟨k, by
    rw [← ofAdd_toAdd n, ← ofAdd_nsmul, hk, ofAdd_zero]⟩
  have : Finite (Multiplicative A) := inferInstanceAs (Finite A)
  have : Finite (lm_S Φ A) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  refine ⟨inferInstance, ?_⟩
  obtain ⟨a, ha⟩ := hNp.exists_card_eq
  obtain ⟨b, hb⟩ := hpg.exists_card_eq
  exact IsPGroup.of_card (n := a + b) (by rw [SemidirectProduct.card, ha, hb, pow_add])

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
