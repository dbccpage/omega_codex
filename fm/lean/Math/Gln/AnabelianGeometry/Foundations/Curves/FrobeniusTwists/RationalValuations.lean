import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.RationalLocalRings

namespace PadicSections
namespace G
namespace RatFuncPlaceValuation

open Polynomial RatFuncLocalRingPlace

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem inMaximalIdeal_iff_valuation_lt_one (V : ValuationSubring K) (x : K) : inM V x ↔ V.valuation x < 1 := by
  constructor
  · rintro ⟨hx, hinv⟩
    have h1 := (V.valuation_le_one_iff x).2 hx
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      have hx0 : x ≠ 0 := by rintro rfl; simp at h
      apply hinv hx0
      rw [← V.valuation_le_one_iff, map_inv₀, h, inv_one]
  · intro h
    refine ⟨(V.valuation_le_one_iff x).1 h.le, fun hx0 hinv => ?_⟩
    have h2 := (V.valuation_le_one_iff _).2 hinv
    have : V.valuation (x * x⁻¹) < 1 := by
      rw [map_mul]
      calc V.valuation x * V.valuation x⁻¹ ≤ V.valuation x * 1 := mul_le_mul_right h2 _
        _ < 1 := by rw [mul_one]; exact h
    rw [mul_inv_cancel₀ hx0, map_one] at this
    exact lt_irrefl _ this

theorem val_const (V : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ V) {c : k}
    (hc : c ≠ 0) : V.valuation (algebraMap k K c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hk c)
  rcases lt_or_eq_of_le h1 with h | h
  · exfalso
    have := (inMaximalIdeal_iff_valuation_lt_one V _).2 h
    apply this.2 ((map_ne_zero (algebraMap k K)).2 hc)
    rw [← map_inv₀]; exact hk _
  · exact h

theorem aeval_mem (V : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ V) {u : K}
    (hu : u ∈ V) (g : k[X]) : aeval u g ∈ V := by
  refine Polynomial.induction_on g (fun c => ?_) (fun p q hp hq => ?_) (fun n c ih => ?_)
  · simpa using hk c
  · rw [map_add]; exact add_mem hp hq
  · have e : aeval u (C c * X ^ (n + 1)) = aeval u (C c * X ^ n) * u := by
      simp [pow_succ, mul_assoc]
    rw [e]; exact mul_mem ih hu

theorem val_unit (V : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ V) {u : K} {a : k}
    (hm : V.valuation (u - algebraMap k K a) < 1) {h : k[X]} (hh : h.eval a ≠ 0) :
    V.valuation (aeval u h) = 1 := by
  have hu : u ∈ V := by
    have e : u = (u - algebraMap k K a) + algebraMap k K a := by ring
    rw [e]; exact add_mem ((V.valuation_le_one_iff _).1 hm.le) (hk a)
  have e : aeval u h = aeval u (X - C a) * aeval u (h /ₘ (X - C a)) +
      algebraMap k K (h.eval a) := by
    conv_lhs => rw [← modByMonic_add_div h (X - C a), modByMonic_X_sub_C_eq_C_eval]
    simp only [map_add, map_mul, aeval_C]; ring
  have hlt : V.valuation (aeval u (X - C a) * aeval u (h /ₘ (X - C a))) <
      V.valuation (algebraMap k K (h.eval a)) := by
    rw [val_const V hk hh, map_mul, aeval_X_sub]
    calc _ ≤ V.valuation (u - algebraMap k K a) * 1 :=
          mul_le_mul_right ((V.valuation_le_one_iff _).2 (aeval_mem V hk hu _)) _
      _ < 1 := by rw [mul_one]; exact hm
  rw [e, Valuation.map_add_eq_of_lt_right _ hlt, val_const V hk hh]

theorem mem_iff_le (V : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ V) {u : K}
    (hu : Transcendental k u) {a : k} (hm : V.valuation (u - algebraMap k K a) < 1) {m n : ℕ}
    {g1 h1 : k[X]} (hg1 : g1.eval a ≠ 0) (hh1 : h1.eval a ≠ 0) :
    (u - algebraMap k K a) ^ m * aeval u g1 / ((u - algebraMap k K a) ^ n * aeval u h1) ∈ V ↔
      n ≤ m := by
  rw [← V.valuation_le_one_iff, map_div₀, map_mul, map_mul, map_pow, map_pow,
    val_unit V hk hm hg1, val_unit V hk hm hh1, mul_one, mul_one]
  have h0 : 0 < V.valuation (u - algebraMap k K a) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (sub_ne hu a)
  rw [div_le_one₀ (pow_pos h0 n), pow_le_pow_iff_right_of_lt_one₀ h0 hm]

theorem uniq {u : K} (hu : Transcendental k u) (a : k)
    (hgen : ∀ f : K, ∃ g h : k[X], f = aeval u g / aeval u h) (V W : ValuationSubring K)
    (hkV : ∀ c : k, algebraMap k K c ∈ V) (hkW : ∀ c : k, algebraMap k K c ∈ W)
    (hV : V.valuation (u - algebraMap k K a) < 1) (hW : W.valuation (u - algebraMap k K a) < 1) :
    V = W := by
  ext f
  by_cases hf : f = 0
  · subst hf; simp only [zero_mem]
  obtain ⟨g, h, rfl⟩ := hgen f
  have hg : g ≠ 0 := by rintro rfl; simp at hf
  have hh : h ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨m, n, g1, h1, hg1, hh1, e⟩ := decomp u a hg hh
  rw [e, mem_iff_le V hkV hu hV hg1 hh1, mem_iff_le W hkW hu hW hg1 hh1]

theorem place_uniq {u : K} (hu : Transcendental k u) (a : k)
    (hgen : ∀ f : K, ∃ g h : k[X], f = aeval u g / aeval u h) (V : B.HPlace k K)
    (hV : inM V.1 (u - algebraMap k K a)) : V = place hu a hgen :=
  Subtype.ext (uniq hu a hgen V.1 _ V.2.1 (place hu a hgen).2.1 ((inMaximalIdeal_iff_valuation_lt_one _ _).1 hV)
    ((inMaximalIdeal_iff_valuation_lt_one _ _).1 (sub_algebraMap_mem_maximalIdeal_place hu a hgen)))

theorem exists_sub_algebraMap_inMaximalIdeal [IsAlgClosed k] {u : K}
    (hgen : ∀ f : K, ∃ g h : k[X], f = aeval u g / aeval u h) (V : B.HPlace k K)
    (huV : u ∈ V.1) : ∃ a : k, inM V.1 (u - algebraMap k K a) := by
  by_contra hno
  push Not at hno
  have h1 : ∀ a : k, V.1.valuation (u - algebraMap k K a) = 1 := fun a => by
    have hle : V.1.valuation (u - algebraMap k K a) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (sub_mem huV (V.2.1 a))
    rcases lt_or_eq_of_le hle with h | h
    · exact absurd ((inMaximalIdeal_iff_valuation_lt_one _ _).2 h) (hno a)
    · exact h
  have h2 : ∀ g : k[X], g ≠ 0 → V.1.valuation (aeval u g) = 1 := fun g hg => by
    have e := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := g))
    rw [← e, map_mul, aeval_C, map_mul, val_const V.1 V.2.1 (leadingCoeff_ne_zero.2 hg), one_mul,
      map_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hx
    simp [h1]
  apply V.2.2
  refine eq_top_iff.2 fun f _ => ?_
  by_cases hf : f = 0
  · subst hf; exact zero_mem _
  obtain ⟨g, h, rfl⟩ := hgen f
  have hg : g ≠ 0 := by rintro rfl; simp at hf
  have hh : h ≠ 0 := by rintro rfl; simp at hf
  rw [← V.1.valuation_le_one_iff, map_div₀, h2 g hg, h2 h hh, div_one]

end RatFuncPlaceValuation
end G
end PadicSections
