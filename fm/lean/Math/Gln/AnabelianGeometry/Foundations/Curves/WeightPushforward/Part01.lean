import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.Reduction

noncomputable section
namespace PadicSections
namespace G
namespace CcGEightC
open HR

theorem sumZ_groupRingPowerMap (j : ℕ) (d : UnitsGroupRing₂) :
    groupRingSumHom (groupRingPowerMap j d) = d.coeff.sum (fun x c => (c : Qb) * (x : Qb) ^ j) := by
  classical
  induction d using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, MonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)).symm
  | single x c =>
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp [groupRingSumHom, groupRingPowerMap]

theorem det_zero (d : UnitsGroupRing₂) (h : ∀ k, 1 ≤ k → groupRingSumHom (groupRingPowerMap k d) = 0) : d = 0 := by
  classical
  let χ : Qbˣ → (Multiplicative ℕ →* Qb) := fun x => powersHom Qb (x : Qb)
  have hinj : Function.Injective χ := by
    intro x y hxy
    have := congrArg (fun f : Multiplicative ℕ →* Qb => f (Multiplicative.ofAdd 1)) hxy
    simp only [χ, powersHom_apply, toAdd_ofAdd, pow_one] at this
    exact Units.ext this
  have LI := (linearIndependent_monoidHom (Multiplicative ℕ) Qb).comp χ hinj
  have key := linearIndependent_iff'.1 LI d.coeff.support (fun x => (d.coeff x : Qb) * (x : Qb))
  have hsum : ∑ i ∈ d.coeff.support, (fun x => (d.coeff x : Qb) * (x : Qb)) i •
      ((fun f : Multiplicative ℕ →* Qb => (f : Multiplicative ℕ → Qb)) ∘ χ) i = 0 := by
    funext m
    rw [Finset.sum_apply]
    have hm := h (Multiplicative.toAdd m + 1) (by omega)
    rw [sumZ_groupRingPowerMap, Finsupp.sum] at hm
    rw [Pi.zero_apply, ← hm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, χ, powersHom_apply]
    ring
  have hz : ∀ x, d.coeff x = 0 := by
    intro x
    by_contra hx
    have hx' : x ∈ d.coeff.support := Finsupp.mem_support_iff.2 hx
    have := key hsum x hx'
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hx (by exact_mod_cast h1)
    · exact x.ne_zero h1
  ext x
  simpa using hz x

theorem det_eq (a b : UnitsGroupRing₂) (h : ∀ k, 1 ≤ k → groupRingSumHom (groupRingPowerMap k a) = groupRingSumHom (groupRingPowerMap k b)) : a = b := by
  have := det_zero (a - b) (fun k hk => by rw [map_sub, map_sub, h k hk, sub_self])
  exact sub_eq_zero.1 this

end CcGEightC
end G
end PadicSections

end
