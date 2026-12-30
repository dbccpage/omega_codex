import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.ApproximationStatement

noncomputable section

namespace PadicSections
namespace G

theorem charP_ratFuncClosure (p : ℕ) [Fact p.Prime] : CharP (HE.RatFuncZModClosure p) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  have := map_natCast ((algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p)).comp
    (algebraMap (ZMod p) (RatFunc (ZMod p)))) p
  rw [ZMod.natCast_self, map_zero] at this
  exact this.symm

theorem valuation_eq_one_of_pow_eq_self₂ {p : ℕ} [Fact p.Prime] (W : ValuationSubring (HE.RatFuncZModClosure p)) {q : ℕ} (hq : 2 ≤ q) {c : HE.RatFuncZModClosure p}
    (hc : c ^ q = c) (hc0 : c ≠ 0) : W.valuation c = 1 := by
  have h1 : c ^ (q - 1) = 1 := by
    have : c ^ (q - 1) * c = 1 * c := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hc, one_mul]
    exact mul_right_cancel₀ hc0 this
  have h2 : W.valuation c ^ (q - 1) = 1 := by rw [← map_pow, h1, map_one]
  rcases lt_trichotomy (W.valuation c) 1 with h | h | h
  · exact absurd h2 (ne_of_lt (pow_lt_one₀ zero_le h (by omega)))
  · exact h
  · exact absurd h2 (ne_of_gt (one_lt_pow₀ h (by omega)))

theorem exists_finite_residue_subfield (p : ℕ) [Fact p.Prime] (L : IntermediateField (RatFunc (ZMod p)) (HE.RatFuncZModClosure p))
    (W : ValuationSubring (HE.RatFuncZModClosure p)) (m : ℕ) (hm : 1 ≤ m) :
    ∃ R : Subfield (HE.RatFuncZModClosure p), Finite R ∧
      (∀ c ∈ R, c ^ (p ^ m) = c ∧ ∃ x ∈ L, x ∈ W ∧ W.valuation (x - c) < 1) ∧
      (∀ x ∈ L, x ^ (p ^ m) = x → x ∈ R) := by
  classical
  have := charP_ratFuncClosure p
  have hq : 2 ≤ p ^ m := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hq0 : p ^ m ≠ 0 := by omega
  have hcW : ∀ c : HE.RatFuncZModClosure p, c ^ (p ^ m) = c → c ∈ W := fun c hc => by
    by_cases h0 : c = 0
    · rw [h0]; exact W.zero_mem
    · rw [← W.valuation_le_one_iff, valuation_eq_one_of_pow_eq_self₂ W hq hc h0]
  let S : Set (HE.RatFuncZModClosure p) := {c | c ^ (p ^ m) = c ∧ ∃ x ∈ L, x ∈ W ∧ W.valuation (x - c) < 1}
  let R : Subfield (HE.RatFuncZModClosure p) :=
    { carrier := S
      zero_mem' := ⟨zero_pow hq0, 0, L.zero_mem, W.zero_mem, by simp⟩
      one_mem' := ⟨one_pow _, 1, L.one_mem, W.one_mem, by simp⟩
      add_mem' := by
        rintro c d ⟨hc, x, hxL, hxW, hx⟩ ⟨hd, y, hyL, hyW, hy⟩
        refine ⟨by rw [add_pow_char_pow, hc, hd], x + y, L.add_mem hxL hyL, W.add_mem _ _ hxW hyW, ?_⟩
        rw [show x + y - (c + d) = (x - c) + (y - d) by ring]
        exact Valuation.map_add_lt _ hx hy
      neg_mem' := by
        rintro c ⟨hc, x, hxL, hxW, hx⟩
        refine ⟨?_, -x, L.neg_mem hxL, W.neg_mem _ hxW, ?_⟩
        · rw [show -c = 0 - c by ring, sub_pow_char_pow, hc, zero_pow hq0]
        · rw [show -x - -c = -(x - c) by ring, Valuation.map_neg]
          exact hx
      mul_mem' := by
        rintro c d ⟨hc, x, hxL, hxW, hx⟩ ⟨hd, y, hyL, hyW, hy⟩
        refine ⟨by rw [mul_pow, hc, hd], x * y, L.mul_mem hxL hyL, W.mul_mem _ _ hxW hyW, ?_⟩
        rw [show x * y - c * d = x * (y - d) + (x - c) * d by ring]
        apply Valuation.map_add_lt
        · rw [map_mul]
          exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 hxW)).trans_lt hy
        · rw [map_mul]
          exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (hcW d hd))).trans_lt hx
      inv_mem' := by
        rintro c ⟨hc, x, hxL, hxW, hx⟩
        by_cases hc0 : c = 0
        · rw [hc0, inv_zero]
          exact ⟨zero_pow hq0, 0, L.zero_mem, W.zero_mem, by simp⟩
        have hvc : W.valuation c = 1 := valuation_eq_one_of_pow_eq_self₂ W hq hc hc0
        have hvx : W.valuation x = 1 := by
          rw [← hvc]
          exact Valuation.map_eq_of_sub_lt _ (by rw [hvc]; exact hx)
        have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hvx; exact zero_ne_one hvx
        refine ⟨by rw [inv_pow, hc], x⁻¹, L.inv_mem hxL, ?_, ?_⟩
        · rw [← W.valuation_le_one_iff, map_inv₀, hvx, inv_one]
        · rw [inv_sub_inv' hx0 hc0, map_mul, map_mul, map_inv₀, map_inv₀, hvx, hvc, inv_one,
            one_mul, mul_one, ← Valuation.map_neg, neg_sub]
          exact hx }
  refine ⟨R, ?_, fun c hc => hc, fun x hxL hx => ⟨hx, x, hxL, hcW x hx, by simp⟩⟩
  have hP0 : (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial (HE.RatFuncZModClosure p)) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero (HE.RatFuncZModClosure p) (by omega) (Fact.out : p.Prime).one_lt
  have hfin : S.Finite := by
    apply Set.Finite.subset
      (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial (HE.RatFuncZModClosure p)).roots.toFinset.finite_toSet
    intro c hc
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    exact hc.1
  exact hfin.to_subtype

end G
end PadicSections
