import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R]

theorem laW_single_natCast (sq : R) (yx : B.HPlace ka K → R) (x : B.HPlace ka K) (k : ℕ) :
    laW sq yx (Finsupp.single x (k : ℤ)) =
      hR (sq ^ x.deg * yx x) ((Nat.card ka ^ x.deg : ℕ) : R) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [laW, hR]
  · have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have h0 : (0 : B.HDiv ka K) ≤ Finsupp.single x (k : ℤ) := fun v => by
      by_cases h : v = x
      · subst h; simp
      · simp [Ne.symm h]
    rw [laW, if_pos h0, Finsupp.support_single_ne_zero _ hk', Finset.prod_singleton]
    simp

theorem laW_zero (sq : R) (yx : B.HPlace ka K → R) : laW sq yx (0 : B.HDiv ka K) = 1 := by
  simp [laW]

theorem laW_add_of_disjoint (sq : R) (yx : B.HPlace ka K → R) (E E' : B.HDiv ka K)
    (hd : Disjoint E.support E'.support) : laW sq yx (E + E') = laW sq yx E * laW sq yx E' := by
  have hE : ∀ v, v ∈ E.support → E' v = 0 := fun v hv => by
    by_contra h; exact Finset.disjoint_left.mp hd hv (Finsupp.mem_support_iff.mpr h)
  have hE' : ∀ v, v ∈ E'.support → E v = 0 := fun v hv => by
    by_contra h; exact Finset.disjoint_left.mp hd (Finsupp.mem_support_iff.mpr h) hv
  have hpos : 0 ≤ E + E' ↔ 0 ≤ E ∧ 0 ≤ E' := by
    constructor
    · intro h
      refine ⟨fun v => ?_, fun v => ?_⟩
      · by_cases hv : v ∈ E.support
        · have := h v; simp only [Finsupp.coe_add, Pi.add_apply, hE v hv, add_zero] at this
          simpa using this
        · simp [Finsupp.notMem_support_iff.mp hv]
      · by_cases hv : v ∈ E'.support
        · have := h v; simp only [Finsupp.coe_add, Pi.add_apply, hE' v hv, zero_add] at this
          simpa using this
        · simp [Finsupp.notMem_support_iff.mp hv]
    · rintro ⟨h1, h2⟩; exact add_nonneg h1 h2
  have hsupp : (E + E').support = E.support ∪ E'.support := Finsupp.support_add_eq hd
  unfold laW
  by_cases h1 : 0 ≤ E
  · by_cases h2 : 0 ≤ E'
    · rw [if_pos (hpos.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, hsupp, Finset.prod_union hd]
      congr 1
      · refine Finset.prod_congr rfl fun v hv => ?_
        simp [hE v hv]
      · refine Finset.prod_congr rfl fun v hv => ?_
        simp [hE' v hv]
    · rw [if_neg (fun h => h2 (hpos.1 h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (hpos.1 h).1), if_neg h1, zero_mul]

theorem bLa_holds : BLa := by
  intro ka K _ _ _ R _ sq yx
  refine ⟨laW_zero sq yx, laW_add_of_disjoint sq yx, fun x n => ?_⟩
  have h2 := laW_single_natCast sq yx x (n + 2)
  have h1 := laW_single_natCast sq yx x (n + 1)
  have h0 := laW_single_natCast sq yx x n
  have hx := laW_single sq yx x
  rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring] at h2
  rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring] at h1
  rw [h2, h1, h0, hx]
  rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
