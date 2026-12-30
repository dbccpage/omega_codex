import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.PlacesBelow
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.PoleDivisibility

namespace PadicSections
namespace G

open PadicSections.B PadicSections.K.PlaceFunctionValue

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def OOpMvC_Spec (t : F) (n : ℕ) (J : Fin n → (F →ₗ[k] F)) : Prop :=
  ∀ (w : HPlace k F) (c : k), IsUnif w (t - algebraMap k F c) → ∀ g : F, g ∈ w.1 →
    (∀ i, J i g ∈ w.1) ∧ ∃ a : Fin n → k,
      (∀ i, w.1.valuation (J i g - algebraMap k F (a i)) < 1) ∧
      w.1.valuation (g - ∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ)) ≤
        w.1.valuation (t - algebraMap k F c) ^ n

theorem OOpMvC_val_sum {ι : Type} (V : HPlace k F) (S : Finset ι) (s : ι → k) (g : ι → F)
    (α : ι → k) (hg : ∀ q ∈ S, Val V (g q) (α q)) :
    Val V (∑ q ∈ S, algebraMap k F (s q) * g q) (∑ q ∈ S, s q * α q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Val]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add (mul (const V (s a)) (hg a (Finset.mem_insert_self a S)))
      (ih fun q hq => hg q (Finset.mem_insert_of_mem hq))

theorem OOpMvC_poly_zero (V : HPlace k F) {u : F} (hu : V.1.valuation u < 1) (hu0 : u ≠ 0) :
    ∀ (n : ℕ) (a : Fin n → k),
      V.1.valuation (∑ i, algebraMap k F (a i) * u ^ (i : ℕ)) ≤ V.1.valuation u ^ n → a = 0 := by
  have humem : u ∈ V.1 := (V.1.valuation_le_one_iff _).1 hu.le
  have hv0 : V.1.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu0
  intro n
  induction n with
  | zero => intro a _; ext i; exact i.elim0
  | succ n ih =>
    intro a ha
    rw [Fin.sum_univ_succ] at ha
    set S := ∑ i : Fin n, algebraMap k F (a i.succ) * u ^ (i : ℕ) with hSdef
    have hsplit : ∑ i : Fin n, algebraMap k F (a i.succ) * u ^ ((i.succ : Fin (n+1)) : ℕ) = u * S := by
      rw [hSdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ]; ring
    rw [hsplit] at ha
    have hSmem : S ∈ V.1 := by
      rw [hSdef]
      refine V.1.sum_mem fun i _ => V.1.mul_mem _ _ (V.2.1 _) (V.1.pow_mem humem _)
    have hS1 : V.1.valuation S ≤ 1 := (V.1.valuation_le_one_iff _).2 hSmem
    have huS : V.1.valuation (u * S) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hS1) hu
    have hpow : V.1.valuation u ^ (n + 1) < 1 := pow_lt_one₀ zero_le hu (Nat.succ_ne_zero n)
    have ha0 : a 0 = 0 := by
      by_contra h0
      have e : algebraMap k F (a 0) = (algebraMap k F (a 0) * u ^ ((0 : Fin (n+1)) : ℕ) + u * S) - u * S := by
        simp
      have hlt : V.1.valuation (algebraMap k F (a 0)) < 1 := by
        rw [e]
        exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt (lt_of_le_of_lt ha hpow) huS)
      rw [cval V h0] at hlt
      exact lt_irrefl _ hlt
    rw [ha0, map_zero, zero_mul, zero_add, map_mul, pow_succ, mul_comm (V.1.valuation u ^ n)] at ha
    have hS : V.1.valuation S ≤ V.1.valuation u ^ n := (mul_le_mul_iff_right₀ (zero_lt_iff.2 hv0)).1 ha
    have := ih (fun i => a i.succ) hS
    ext i
    refine Fin.cases ha0 (fun i => ?_) i
    exact congrFun this i

end G
end PadicSections
