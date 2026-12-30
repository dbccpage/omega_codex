import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.KummerSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.CompatibleRoots

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK)

def spKAtEveryPrime (e : T.E) : Prop := ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1

def spPAtEveryPrime (s : ℕ → T.KK) (e : T.E) : Prop :=
  spKAtEveryPrime T O e ∧ ∀ k, congruentToConstant O.1 (T.act e (s k) / s k) (1 : Qb p)

theorem tower_act_inv_act_atEveryPrime (e : T.E) (z : T.KK) : T.act e⁻¹ (T.act e z) = z := by
  rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

theorem tower_act_mul_atEveryPrime (e e' : T.E) (z : T.KK) : T.act (e * e') z = T.act e (T.act e' z) := by
  rw [map_mul]; rfl

theorem keepsPlace_mul_atEveryPrime {e e' : T.E} (h : spKAtEveryPrime T O e) (h' : spKAtEveryPrime T O e') : spKAtEveryPrime T O (e * e') := fun z => by
  rw [tower_act_mul_atEveryPrime, h', h]

theorem keepsPlace_inv_atEveryPrime {e : T.E} (h : spKAtEveryPrime T O e) : spKAtEveryPrime T O e⁻¹ := fun z => by
  rw [h (T.act e⁻¹ z), ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
variable {s : ℕ → T.KK}

theorem fixesRoots_inv_atEveryPrime (hs : ∀ k, s k ≠ 0) {e : T.E} (h : spPAtEveryPrime T O s e) : spPAtEveryPrime T O s e⁻¹ := by
  refine ⟨keepsPlace_inv_atEveryPrime T O h.1, fun k => ?_⟩
  have h1 := congruentToConstant_act_one_atEveryPrime T O (keepsPlace_inv_atEveryPrime T O h.1) (h.2 k)
  rw [map_div₀, tower_act_inv_act_atEveryPrime] at h1
  have h2 := (congruentToConstant_inv O.2.1 one_ne_zero h1).2
  rwa [inv_div, inv_one] at h2

end

end AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
