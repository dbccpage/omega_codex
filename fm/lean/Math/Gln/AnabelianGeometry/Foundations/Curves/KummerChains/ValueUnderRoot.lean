import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.ValueAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace PlaceValueOfRoot

open PlaceValueInverse Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem r_none (V : ValuationSubring F) {l : ℕ} (hl : l ≠ 0) (z : F) :
    vF V (z ^ l) (none : Option k) ↔ vF V z (none : Option k) := by
  simp only [vF, one_lt_iff]
  rw [not_iff_not, ← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_pow, pow_le_one_iff hl]

theorem r_some (V : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ V) (l : ℕ) (z : F) (c : k)
    (h : vF V z (some c)) : vF V (z ^ l) (some (c ^ l)) := by
  simp only [vF] at h ⊢
  have hz : z ∈ V := by
    have h1 : z - algebraMap k F c ∈ V := (V.valuation_le_one_iff _).1 h.le
    simpa using add_mem h1 (hk c)
  have e := geom_sum₂_mul z (algebraMap k F c) l
  rw [map_pow, ← e, map_mul]
  have hq : (∑ i ∈ Finset.range l, z ^ i * algebraMap k F c ^ (l - 1 - i)) ∈ V :=
    sum_mem fun i _ => mul_mem (pow_mem hz _) (pow_mem (hk c) _)
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hq)) h

theorem r_back [IsAlgClosed k] (V : ValuationSubring F) {l : ℕ} (hl : l ≠ 0) (z : F) (d : k)
    (h : vF V (z ^ l) (some d)) : ∃ c : k, c ^ l = d ∧ vF V z (some c) := by
  simp only [vF] at h ⊢
  set p : k[X] := X ^ l - C d with hp
  have hm : p.Monic := monic_X_pow_sub_C d hl
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
  have ev : z ^ l - algebraMap k F d = (p.roots.map fun r => z - algebraMap k F r).prod := by
    have := congrArg (aeval z) hprod
    rw [map_multiset_prod, Multiset.map_map] at this
    simp only [Function.comp_def, map_sub, aeval_X, aeval_C, hp, map_pow] at this
    exact this.symm
  by_contra hno
  push Not at hno
  have hall : ∀ r ∈ p.roots, 1 ≤ V.valuation (z - algebraMap k F r) := by
    intro r hr
    have hr' : r ^ l = d := by
      have := (mem_roots hm.ne_zero).1 hr
      simpa [hp, sub_eq_zero] using this
    exact hno r hr'
  rw [ev, map_multiset_prod, Multiset.map_map] at h
  have : 1 ≤ ((p.roots.map ((V.valuation) ∘ fun r => z - algebraMap k F r))).prod := by
    apply Multiset.one_le_prod_of_one_le
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    exact hall r hr
  exact absurd h (not_lt.2 this)

variable {L : Type} [Field L] [Algebra k L]

theorem v_comap (V : ValuationSubring F) (f : L →+* F) (hf : ∀ c : k, f (algebraMap k L c) = algebraMap k F c)
    (x : L) (s : Option k) : vF (V.comap f) x s ↔ vF V (f x) s := by
  cases s with
  | none => simp only [vF, one_lt_iff, ValuationSubring.mem_comap]
  | some c =>
    have e : f (x - algebraMap k L c) = f x - algebraMap k F c := by rw [map_sub, hf]
    simp only [vF, lt_one_iff, ValuationSubring.mem_comap, map_inv₀, ← e, map_eq_zero_iff f f.injective]

end PlaceValueOfRoot
end G
end PadicSections
