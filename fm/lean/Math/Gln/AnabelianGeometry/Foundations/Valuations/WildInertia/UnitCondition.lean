import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.Statements

namespace PadicSections
namespace G

section
variable {A : Type} [Field A]

theorem valuation_le_one_of_sub_one_lt_one₂ (W : ValuationSubring A) {y : A} (hy : W.valuation (y - 1) < 1) :
    W.valuation y ≤ 1 := by
  have h := W.valuation.map_add (y - 1) 1
  rw [sub_add_cancel, map_one] at h
  exact h.trans (max_le hy.le le_rfl)

theorem valuation_mul_sub_one_lt_one₃ (W : ValuationSubring A) {x y : A} (hx : W.valuation (x - 1) < 1)
    (hy : W.valuation (y - 1) < 1) : W.valuation (x * y - 1) < 1 := by
  have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [e]
  refine W.valuation.map_add_lt ?_ hy
  rw [map_mul]
  calc W.valuation (x - 1) * W.valuation y ≤ W.valuation (x - 1) * 1 :=
        by gcongr; exact valuation_le_one_of_sub_one_lt_one₂ W hy
    _ = W.valuation (x - 1) := mul_one _
    _ < 1 := hx

theorem valuation_pow_sub_one_lt_one₄ (W : ValuationSubring A) {x : A} (hx : W.valuation (x - 1) < 1) :
    ∀ k : ℕ, W.valuation (x ^ k - 1) < 1
  | 0 => by simp
  | k + 1 => by rw [pow_succ]; exact valuation_mul_sub_one_lt_one₃ W (valuation_pow_sub_one_lt_one₄ W hx k) hx

theorem not_valuation_natCast_lt_one_of_ne_zero (p : ℕ) [hp : Fact p.Prime] [CharP A p] (W : ValuationSubring A) {n : ℕ}
    (hn : (n : A) ≠ 0) : ¬ W.valuation (n : A) < 1 := by
  intro hlt
  set φ := ZMod.castHom (dvd_refl p) A
  have hx : (n : ZMod p) ≠ 0 := by
    intro h0
    apply hn
    rw [← map_natCast φ n, h0, map_zero]
  have h1 : (n : A) * (((n : ZMod p)⁻¹).val : A) = 1 := by
    rw [← map_natCast φ n, ← map_natCast φ, ZMod.natCast_zmod_val, ← map_mul,
      mul_inv_cancel₀ hx, map_one]
  have hm : W.valuation ((((n : ZMod p)⁻¹).val : ℕ) : A) ≤ 1 := by
    have := W.valuation_le_one ⟨_, natCast_mem W (((n : ZMod p)⁻¹).val)⟩
    simpa using this
  have h2 := congrArg W.valuation h1
  rw [map_mul, map_one] at h2
  have : W.valuation (n : A) * W.valuation ((((n : ZMod p)⁻¹).val : ℕ) : A) < 1 :=
    calc _ ≤ W.valuation (n : A) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hlt
  rw [h2] at this
  exact lt_irrefl _ this

theorem root_of_unity_eq_one_of_charP_of_sub_one_lt_one (p : ℕ) [Fact p.Prime] [CharP A p] (W : ValuationSubring A) {n : ℕ}
    (hn : (n : A) ≠ 0) {ξ : A} (hξn : ξ ^ n = 1) (hξ : W.valuation (ξ - 1) < 1) : ξ = 1 := by
  by_contra hne
  have hS : ∑ i ∈ Finset.range n, ξ ^ i = 0 := by
    rw [geom_sum_eq hne n, hξn, sub_self, zero_div]
  have hT : ∑ i ∈ Finset.range n, (ξ ^ i - 1) = - (n : A) := by
    rw [Finset.sum_sub_distrib, hS]; simp
  have hlt : W.valuation (∑ i ∈ Finset.range n, (ξ ^ i - 1)) < 1 :=
    W.valuation.map_sum_lt one_ne_zero (fun i _ => valuation_pow_sub_one_lt_one₄ W hξ i)
  rw [hT, Valuation.map_neg] at hlt
  exact not_valuation_natCast_lt_one_of_ne_zero p W hn hlt

end

section
variable {E A : Type} [Field E] [Field A] [Algebra E A]

def IsPrincipalUnitCondition (W : ValuationSubring A) (g : GaloisClosureAutGroup E A) : Prop :=
  ∀ a : A, a ≠ 0 → W.valuation (g a * a⁻¹ - 1) < 1

theorem isPrincipalUnitCondition_one (W : ValuationSubring A) : IsPrincipalUnitCondition W (1 : GaloisClosureAutGroup E A) := by
  intro a ha
  simp [mul_inv_cancel₀ ha]

theorem isPrincipalUnitCondition_mul (W : ValuationSubring A) {g h : GaloisClosureAutGroup E A} (hg : IsPrincipalUnitCondition W g)
    (hh : IsPrincipalUnitCondition W h) : IsPrincipalUnitCondition W (g * h) := by
  intro a ha
  have hb : h a ≠ 0 := (map_ne_zero h).mpr ha
  have e : (g * h) a * a⁻¹ = (g (h a) * (h a)⁻¹) * (h a * a⁻¹) := by
    rw [AlgEquiv.mul_apply]; field_simp
  rw [e]
  exact valuation_mul_sub_one_lt_one₃ W (hg _ hb) (hh a ha)

theorem isPrincipalUnitCondition_pow (W : ValuationSubring A) {g : GaloisClosureAutGroup E A} (hg : IsPrincipalUnitCondition W g) :
    ∀ k : ℕ, IsPrincipalUnitCondition W (g ^ k)
  | 0 => by rw [pow_zero]; exact isPrincipalUnitCondition_one W
  | k + 1 => by rw [pow_succ]; exact isPrincipalUnitCondition_mul W (isPrincipalUnitCondition_pow W hg k) hg

end

end G
end PadicSections
