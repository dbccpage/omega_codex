import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.PeriodicOrbits

noncomputable section

namespace PadicSections
namespace G
namespace FixedPlacesFinite₂

open B PlaceZerosFinite FrobeniusIterates

variable {k L E : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field E] [Algebra L E]

theorem fix_finite (hLf : IsFunField k L) (ph : E ≃+* E) (Q : ℕ) (hQ : Q ≠ 1)
    (hL : ∀ a : L, ∃ b : L, ph (algebraMap L E a) = algebraMap L E b)
    (hc : ∀ c : k, ph (algebraMap L E (algebraMap k L c)) = algebraMap L E (algebraMap k L c) ^ Q)
    (horb : ∀ a : L, {y | ∃ m : ℕ, ph^[m] (algebraMap L E a) = y}.Finite) :
    {x : HPlace k L | ∀ a b : L, ph (algebraMap L E a) = algebraMap L E b →
      (a ∈ x.1 ↔ b ∈ x.1)}.Finite := by
  obtain ⟨t, htr, -⟩ := hLf.2.1
  obtain ⟨n, hn, hper⟩ := iter_period ph _ (horb t)
  have hN : Q ^ n ≠ 1 := by
    intro h
    rcases Nat.pow_eq_one.1 h with h | h
    · exact hQ h
    · omega
  have hu : ∀ c : k, t - algebraMap k L c ≠ 0 := by
    intro c h
    exact htr (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap c)
  have ht0 : t ≠ 0 := by
    intro h; exact htr (by rw [h]; exact isAlgebraic_zero)
  refine ((zeros_finite hLf (inv_ne_zero ht0)).union
    ((roots_finite (k := k) hN).biUnion fun c _ => zeros_finite hLf (hu c))).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  have hxm := iter_fix ph x.1 hL hx n
  by_cases htx : t ∈ x.1
  · right
    obtain ⟨c, hc1⟩ := res_exists hLf x htx
    have hinv : (t - algebraMap k L c)⁻¹ ∉ x.1 := (val_lt_one_iff x.1 (hu c)).1 hc1
    have hmap : ph^[n] (algebraMap L E (t - algebraMap k L c)⁻¹) =
        algebraMap L E (t - algebraMap k L (c ^ (Q ^ n)))⁻¹ := by
      rw [map_inv₀, iter_inv, map_sub, iter_sub, hper, iter_const ph Q hc, map_inv₀, map_sub]
    have hinv' : (t - algebraMap k L (c ^ (Q ^ n)))⁻¹ ∉ x.1 := fun h => hinv ((hxm _ _ hmap).2 h)
    have hv' : x.1.valuation (t - algebraMap k L (c ^ (Q ^ n))) < 1 :=
      (val_lt_one_iff x.1 (hu _)).2 hinv'
    have hcc : c ^ (Q ^ n) = c := by
      by_contra hne
      have hd : c - c ^ (Q ^ n) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      have hv : x.1.valuation (algebraMap k L (c - c ^ (Q ^ n))) < 1 := by
        have e : algebraMap k L (c - c ^ (Q ^ n)) =
            (t - algebraMap k L (c ^ (Q ^ n))) - (t - algebraMap k L c) := by
          rw [map_sub]; ring
        rw [e]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hv' hc1)
      have hne0 : algebraMap k L (c - c ^ (Q ^ n)) ≠ 0 :=
        (map_ne_zero (algebraMap k L)).2 hd
      apply (val_lt_one_iff x.1 hne0).1 hv
      rw [← map_inv₀]
      exact x.2.1 _
    refine Set.mem_biUnion (x := c) (by simpa using hcc) ?_
    simpa using hc1
  · left
    show x.1.valuation t⁻¹ < 1
    rw [val_lt_one_iff x.1 (inv_ne_zero ht0), inv_inv]
    exact htx

end FixedPlacesFinite₂
end G
end PadicSections
