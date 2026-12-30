import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.RationalRepresentation

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem mem_iff_valuation_le_of_mul_eq {K : Type} [Field K] (W : ValuationSubring K) (y a b : K) (hb : b ≠ 0)
    (h : y * b = a) : y ∈ W ↔ W.valuation a ≤ W.valuation b := by
  have hvb : 0 < W.valuation b := by rw [zero_lt_iff]; exact (_root_.map_ne_zero _).2 hb
  rw [← ValuationSubring.valuation_le_one_iff, eq_div_of_mul_eq hb h, map_div₀, div_le_one₀ hvb]

theorem X_sub_const_ne_zero₂ (p : ℕ) [Fact p.Prime] (a : ClosureConstantField₂ p) :
    HE.ratFuncVariableInClosure (F := ZMod p) - a ≠ 0 := by
  intro h
  apply X_not_mem p
  rw [sub_eq_zero.1 h]
  exact a.2

theorem mem_iff_order_le_at_point (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (a : ClosureConstantField₂ p) (ha : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) < 1)
    (y : HE.Cl (RatFunc (ZMod p))) (f g : (ClosureConstantField₂ p)[X]) (hf : f ≠ 0)
    (hg : aeval (HE.ratFuncVariableInClosure (F := ZMod p)) g ≠ 0)
    (h : y * aeval (HE.ratFuncVariableInClosure (F := ZMod p)) g = aeval (HE.ratFuncVariableInClosure (F := ZMod p)) f) :
    y ∈ W ↔ rootMultiplicity a g ≤ rootMultiplicity a f := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have ht : 0 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) := by
    rw [zero_lt_iff]; exact (_root_.map_ne_zero _).2 (X_sub_const_ne_zero₂ p a)
  rw [mem_iff_valuation_le_of_mul_eq W y _ _ hg h, valuation_aeval_at_point p W a ha f hf, valuation_aeval_at_point p W a ha g hg0,
    pow_le_pow_iff_right_of_lt_one₀ ht ha]

theorem mem_iff_degree_le_at_infinity (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (hX : 1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p)))
    (y : HE.Cl (RatFunc (ZMod p))) (f g : (ClosureConstantField₂ p)[X]) (hf : f ≠ 0)
    (hg : aeval (HE.ratFuncVariableInClosure (F := ZMod p)) g ≠ 0)
    (h : y * aeval (HE.ratFuncVariableInClosure (F := ZMod p)) g = aeval (HE.ratFuncVariableInClosure (F := ZMod p)) f) :
    y ∈ W ↔ f.natDegree ≤ g.natDegree := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  rw [mem_iff_valuation_le_of_mul_eq W y _ _ hg h, valuation_aeval_at_infinity p W hX f hf, valuation_aeval_at_infinity p W hX g hg0,
    pow_le_pow_iff_right₀ hX]

theorem valuationSubrings_agree_on_kz_of_same_point (p : ℕ) [Fact p.Prime] (W W' : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (hsame : (∃ a : ClosureConstantField₂ p, W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) < 1 ∧
        W'.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) < 1) ∨
      (1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p)) ∧ 1 < W'.valuation (HE.ratFuncVariableInClosure (F := ZMod p))))
    (y : HE.Cl (RatFunc (ZMod p))) (hy : y ∈ HE.kz (F := ZMod p) p) : y ∈ W ↔ y ∈ W' := by
  obtain ⟨f, g, hg, h⟩ := exists_polynomial_quotient_of_mem_kz p y hy
  by_cases hf : f = 0
  · have hy0 : y = 0 := by
      rw [hf, map_zero] at h
      exact (mul_eq_zero.1 h).resolve_right hg
    simp [hy0]
  rcases hsame with ⟨a, ha, ha'⟩ | ⟨hX, hX'⟩
  · rw [mem_iff_order_le_at_point p W a ha y f g hf hg h, mem_iff_order_le_at_point p W' a ha' y f g hf hg h]
  · rw [mem_iff_degree_le_at_infinity p W hX y f g hf hg h, mem_iff_degree_le_at_infinity p W' hX' y f g hf hg h]

theorem linePlace_split (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (hX : HE.ratFuncVariableInClosure (F := ZMod p) ∈ W)
    (hno : ∀ a : ClosureConstantField₂ p, 1 ≤ W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a)) :
    ∀ n : ℕ, ∀ f : (ClosureConstantField₂ p)[X], f.natDegree = n → f ≠ 0 →
      W.valuation (aeval (HE.ratFuncVariableInClosure (F := ZMod p)) f) = 1 := by
  have : IsAlgClosed (ClosureConstantField₂ p) := IsAlgClosure.isAlgClosed (ZMod p)
  intro n
  induction n with
  | zero =>
    intro f hf hf0
    rw [eq_C_of_natDegree_eq_zero hf, aeval_C, IntermediateField.algebraMap_apply]
    refine val_L p W _ (f.coeff 0).2 ?_
    intro h
    apply hf0
    rw [eq_C_of_natDegree_eq_zero hf]
    simp only [ZeroMemClass.coe_eq_zero] at h
    simp [h]
  | succ n ih =>
    intro f hf hf0
    have hdeg : f.degree ≠ 0 := by
      rw [degree_eq_natDegree hf0, hf]; exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hdeg
    have hq := (mul_divByMonic_eq_iff_isRoot (p := f) (a := a)).2 ha
    have hq0 : f /ₘ (X - C a) ≠ 0 := by
      intro h; rw [h, mul_zero] at hq; exact hf0 hq.symm
    have hqd : (f /ₘ (X - C a)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C a), hf, natDegree_X_sub_C]; rfl
    have h1 := ih _ hqd hq0
    have h2 : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) = 1 := by
      refine le_antisymm ?_ (hno a)
      rw [ValuationSubring.valuation_le_one_iff]
      exact sub_mem hX (mem_valuationSubring_of_mem_closureConstantField₂ p W _ a.2)
    rw [← hq, map_mul, Valuation.map_mul, h1, mul_one]
    simpa using h2

theorem place_dichotomy_of_comap_kz (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (hW : W.comap (HE.kz (F := ZMod p) p).val.toRingHom ≠ ⊤) :
    1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p)) ∨
      ∃ a : ClosureConstantField₂ p, W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) < 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨hX, hno⟩ := hc
  have hXm : HE.ratFuncVariableInClosure (F := ZMod p) ∈ W := (ValuationSubring.valuation_le_one_iff _ _).1 hX
  apply hW
  ext y
  simp only [ValuationSubring.mem_top, iff_true, ValuationSubring.mem_comap]
  obtain ⟨f, g, hg, h⟩ := exists_polynomial_quotient_of_mem_kz p y y.2
  change (y : HE.Cl (RatFunc (ZMod p))) ∈ W
  by_cases hf : f = 0
  · have hy0 : (y : HE.Cl (RatFunc (ZMod p))) = 0 := by
      rw [hf, map_zero] at h
      exact (mul_eq_zero.1 h).resolve_right hg
    rw [hy0]; exact zero_mem _
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  rw [mem_iff_valuation_le_of_mul_eq W _ _ _ hg h, linePlace_split p W hXm hno _ f rfl hf,
    linePlace_split p W hXm hno _ g rfl hg0]

end G
end PadicSections
