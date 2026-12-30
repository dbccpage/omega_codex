import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.SeparatingInvariant
import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.RootsNearOne

namespace PadicSections
namespace G

variable {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem valuation_pow_sub_one_lt_one₃ (W : ValuationSubring A) {b : A} (hb : W.valuation (b - 1) < 1) :
    ∀ n : ℕ, W.valuation (b ^ n - 1) < 1 := by
  have hvb : W.valuation b = 1 := by
    have := Valuation.map_one_add_of_lt _ hb
    rwa [add_sub_cancel] at this
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have e : b ^ (n + 1) - 1 = b ^ n * (b - 1) + (b ^ n - 1) := by ring
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ih)
      rw [map_mul, map_pow, hvb, one_pow, one_mul]
      exact hb

theorem mul_inv_lt_one_of_lt_of_ne_zero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x y : Γ} (hy : y ≠ 0)
    (h : x < y) : x * y⁻¹ < 1 := by
  have hpos : (0 : Γ) < y⁻¹ := zero_lt_iff.2 (inv_ne_zero hy)
  calc x * y⁻¹ < y * y⁻¹ := mul_lt_mul_of_pos_right h hpos
    _ = 1 := mul_inv_cancel₀ hy

theorem false_of_eigenvector_of_invariant_separating (hS : IsFiniteFunctionFieldSetting p ka E A) (hR : ClosurePlacesRankOne p ka E A) (r : ℕ)
    (hr : r.Prime) (hs : ∃ s : ℕ, (r : A) * s = 1) (g : GaloisClosureAutGroup E A)
    (hroot : ∀ w : A, w ^ r = 1 → g w = w) (W W' : ValuationSubring A) (hW : W ≠ ⊤)
    (hW' : W' ≠ ⊤) (hf : FixesValuationSubring g W) (hf' : FixesValuationSubring g W') (ζ y : A) (hζr : ζ ^ r = 1)
    (hζ1 : ζ ≠ 1) (hy0 : y ≠ 0) (hgy : g y = ζ * y) (a : A) (hga : g a = a)
    (ha : W.valuation a < 1) (ha' : W'.valuation (a - 1) < 1) : False := by
  have hAC : IsAlgClosed A := hS.2.2.2.2.isAlgClosed
  obtain ⟨f, hfdef⟩ : ∃ f : A, f = y ^ r := ⟨_, rfl⟩
  have hf0 : f ≠ 0 := by rw [hfdef]; exact pow_ne_zero _ hy0
  have hgf : g f = f := by rw [hfdef, map_pow, hgy, mul_pow, hζr, one_mul]
  have hvf0 : W.valuation f ≠ 0 := (Valuation.ne_zero_iff _).2 hf0
  have hvf0' : W'.valuation f ≠ 0 := (Valuation.ne_zero_iff _).2 hf0
  obtain ⟨N1, hN1⟩ := hR hS W hW a f ha hf0
  have ha1' : W'.valuation (1 - a) < 1 := by rw [Valuation.map_sub_swap]; exact ha'
  obtain ⟨N2, hN2⟩ := hR hS W' hW' (1 - a) f⁻¹ ha1' (inv_ne_zero hf0)
  set N := N1 + N2 with hNdef
  obtain ⟨f', hf'def⟩ : ∃ f' : A, f' = f * (1 - a) ^ N + a ^ N := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : A, u = (1 - a) ^ N + a ^ N * f⁻¹ := ⟨_, rfl⟩
  have hfu : f' = f * u := by
    rw [hf'def, hudef, mul_add, ← mul_assoc, mul_comm f (a ^ N), mul_assoc, mul_inv_cancel₀ hf0,
      mul_one]
  have hu1 : W.valuation (u - 1) < 1 := by
    have e : u - 1 = ((1 - a) ^ N - 1) + a ^ N * f⁻¹ := by rw [hudef]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · apply valuation_pow_sub_one_lt_one₃ W
      rw [sub_sub_cancel_left, Valuation.map_neg]; exact ha
    · rw [map_mul, map_pow, map_inv₀]
      apply mul_inv_lt_one_of_lt_of_ne_zero hvf0
      calc W.valuation a ^ N = W.valuation a ^ N1 * W.valuation a ^ N2 := by
            rw [hNdef, pow_add]
        _ ≤ W.valuation a ^ N1 * 1 := by gcongr; exact pow_le_one₀ zero_le ha.le
        _ = W.valuation a ^ N1 := mul_one _
        _ < W.valuation f := hN1
  have hf'1 : W'.valuation (f' - 1) < 1 := by
    have e : f' - 1 = f * (1 - a) ^ N + (a ^ N - 1) := by rw [hf'def]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ (valuation_pow_sub_one_lt_one₃ W' ha' N))
    rw [map_mul, map_pow, mul_comm]
    have h2 : W'.valuation (1 - a) ^ N < (W'.valuation f)⁻¹ := by
      calc W'.valuation (1 - a) ^ N = W'.valuation (1 - a) ^ N2 * W'.valuation (1 - a) ^ N1 := by
            rw [hNdef, add_comm, pow_add]
        _ ≤ W'.valuation (1 - a) ^ N2 * 1 := by gcongr; exact pow_le_one₀ zero_le ha1'.le
        _ = W'.valuation (1 - a) ^ N2 := mul_one _
        _ < W'.valuation f⁻¹ := hN2
        _ = (W'.valuation f)⁻¹ := map_inv₀ _ _
    have := mul_inv_lt_one_of_lt_of_ne_zero (inv_ne_zero hvf0') h2
    rwa [inv_inv] at this
  have hgu : g u = u := by
    rw [hudef, map_add, map_pow, map_sub, map_one, hga, map_mul, map_pow, map_inv₀, hga, hgf]
  have hgf' : g f' = f' := by
    rw [hf'def, map_add, map_mul, map_pow, map_sub, map_one, hga, hgf, map_pow, hga]
  obtain ⟨t1, ht1r, hgt1⟩ := invariantRootNearOne_holds r hAC hr hs g W hf hroot u hgu hu1
  obtain ⟨t2, ht2r, hgt2⟩ := invariantRootNearOne_holds r hAC hr hs g W' hf' hroot f' hgf' hf'1
  have hnz : ∀ (V : ValuationSubring A) (b : A), V.valuation (b - 1) < 1 → b ≠ 0 := by
    intro V b hb h0
    rw [h0, zero_sub, Valuation.map_neg, map_one] at hb
    exact lt_irrefl _ hb
  have hu0 := hnz W u hu1
  have hf'0 := hnz W' f' hf'1
  have ht1 : t1 ≠ 0 := by intro h0; rw [h0, zero_pow hr.ne_zero] at ht1r; exact hu0 ht1r.symm
  have ht2 : t2 ≠ 0 := by intro h0; rw [h0, zero_pow hr.ne_zero] at ht2r; exact hf'0 ht2r.symm
  set ω := y * t1 * t2⁻¹ with hωdef
  have hω0 : ω ≠ 0 := mul_ne_zero (mul_ne_zero hy0 ht1) (inv_ne_zero ht2)
  have hωr : ω ^ r = 1 := by
    rw [hωdef, mul_pow, mul_pow, ← hfdef, ht1r, inv_pow, ht2r, ← hfu, mul_inv_cancel₀ hf'0]
  have h1 := hroot ω hωr
  rw [hωdef, map_mul, map_mul, map_inv₀, hgy, hgt1, hgt2, mul_assoc ζ, mul_assoc ζ,
    ← hωdef] at h1
  apply hζ1
  have h2 : ζ * ω = 1 * ω := by rw [one_mul]; exact h1
  exact mul_right_cancel₀ hω0 h2

end G
end PadicSections
