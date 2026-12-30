import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.CyclotomicRelations

namespace PadicSections.G.RootOfUnitySumMultiset

open Finset

theorem count_sum {r : ℕ} [NeZero r] {M : Type*} [AddCommMonoid M] (F : ZMod r → M)
    (S : Multiset (ZMod r)) :
    ∑ j ∈ range r, S.count (j : ZMod r) • F (j : ZMod r) = (S.map F).sum := by
  classical
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.count_cons, add_smul, sum_add_distrib, ih, Multiset.map_cons,
      Multiset.sum_cons]
    rw [add_comm]
    congr 1
    rw [sum_eq_single a.val]
    · simp [ZMod.natCast_zmod_val]
    · intro j hj hne
      have hj' : j < r := mem_range.mp hj
      have : (j : ZMod r) ≠ a := by
        intro h; apply hne; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hj']
      simp [this]
    · intro h; exact absurd (mem_range.mpr (ZMod.val_lt a)) h

theorem sumMatch {r : ℕ} (hr : r.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (S T : Multiset (ZMod r)) (hc : Multiset.card S + Multiset.card T < r)
    (h : (S.map fun a => ζ ^ a.val).sum = (T.map fun a => ζ ^ a.val).sum) : S = T := by
  classical
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hω : IsPrimitiveRoot ζ (r ^ (0 + 1)) := by simpa using hζ
  set c : ℕ → ℤ := fun j => (S.count (j : ZMod r) : ℤ) - T.count (j : ZMod r) with hcdef
  have hF : ∀ U : Multiset (ZMod r), ∑ j ∈ range r, (U.count (j : ZMod r) : ℂ) * ζ ^ j =
      (U.map fun a => ζ ^ a.val).sum := by
    intro U
    rw [← count_sum (fun a : ZMod r => ζ ^ a.val) U]
    refine sum_congr rfl fun j hj => ?_
    rw [nsmul_eq_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)]
  have hsum : ∑ j ∈ range (r ^ (0 + 1)), (c j : ℂ) * ζ ^ j = 0 := by
    simp only [zero_add, pow_one, hcdef, Int.cast_sub, Int.cast_natCast, sub_mul,
      sum_sub_distrib, hF, h, sub_self]
  have hN : ∀ U : Multiset (ZMod r), ∑ j ∈ range r, (U.count (j : ZMod r) : ℤ) =
      Multiset.card U := by
    intro U
    have := count_sum (fun _ : ZMod r => (1 : ℤ)) U
    simp only [nsmul_eq_mul, mul_one, Multiset.map_const', Multiset.sum_replicate,
      smul_eq_mul] at this
    rw [this]
  have hmass : ∑ j ∈ range (r ^ (0 + 1)), |c j| < r := by
    simp only [zero_add, pow_one]
    calc ∑ j ∈ range r, |c j|
        ≤ ∑ j ∈ range r, ((S.count (j : ZMod r) : ℤ) + T.count (j : ZMod r)) := by
          refine sum_le_sum fun j _ => ?_
          simp only [hcdef]
          exact (abs_sub _ _).trans (by simp)
      _ = Multiset.card S + Multiset.card T := by rw [sum_add_distrib, hN, hN]
      _ < r := by exact_mod_cast hc
  have hz := PadicSections.G.FreeT1Rel.rel_zero hr hω c hsum hmass
  ext a
  have := hz a.val (by simpa using ZMod.val_lt a)
  simp only [hcdef, ZMod.natCast_zmod_val, sub_eq_zero] at this
  exact_mod_cast this

end PadicSections.G.RootOfUnitySumMultiset
