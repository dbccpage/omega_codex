import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

namespace PadicSections.G.FrobeniusCongruenceExponent

open HE

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP (Cl K) p]

theorem lt_pow {u : ValuationSubring (Cl K)} {x : Cl K} (k : ℕ) :
    u.valuation (x ^ (p ^ k)) < 1 ↔ u.valuation x < 1 := by
  have hk : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  rw [map_pow]
  constructor
  · intro h
    by_contra h'
    exact absurd (one_le_pow₀ (le_of_not_gt h') : 1 ≤ u.valuation x ^ (p ^ k)) (not_le.mpr h)
  · intro h
    exact lt_of_le_of_lt (pow_le_of_le_one zero_le h.le hk) h

theorem lt_map {u : ValuationSubring (Cl K)} {g : GK K} (hg : ∀ a, g a ∈ u ↔ a ∈ u) (x : Cl K) :
    u.valuation (g x) < 1 ↔ u.valuation x < 1 := by
  rw [PadicSections.G.valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, PadicSections.G.valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, map_eq_zero_iff _ g.injective, ← map_inv₀, hg]

theorem add_lt {u : ValuationSubring (Cl K)} {x y : Cl K} (hx : u.valuation x < 1)
    (hy : u.valuation y < 1) : u.valuation (x + y) < 1 :=
  Valuation.map_add_lt _ hx hy

def IsFrobeniusCongruence (p : ℕ) (g : GK K) (u : ValuationSubring (Cl K)) (n : ℕ) : Prop :=
  (∀ a, g a ∈ u ↔ a ∈ u) ∧ ∀ a ∈ u, u.valuation (g a - a ^ (p ^ n)) < 1

theorem cg_of_fr {g : GK K} {u : ValuationSubring (Cl K)} {n : ℕ} (h : Fr p g u n) : IsFrobeniusCongruence p g u n :=
  h.2

theorem fr_of_cg {g : GK K} {u : ValuationSubring (Cl K)} {n : ℕ} (h : IsFrobeniusCongruence p g u n) (hn : 1 ≤ n) :
    Fr p g u n :=
  ⟨hn, h⟩

theorem cg_zero_iff {g : GK K} {u : ValuationSubring (Cl K)} : IsFrobeniusCongruence p g u 0 ↔ InertAt g u := by
  simp [IsFrobeniusCongruence, InertAt]

theorem cg_mul {g h : GK K} {u : ValuationSubring (Cl K)} {n m : ℕ} (hg : IsFrobeniusCongruence p g u n)
    (hh : IsFrobeniusCongruence p h u m) : IsFrobeniusCongruence p (g * h) u (n + m) := by
  refine ⟨fun a => by rw [AlgEquiv.mul_apply, hg.1, hh.1], fun a ha => ?_⟩
  rw [AlgEquiv.mul_apply]
  have hha : h a ∈ u := (hh.1 a).2 ha
  have e : g (h a) - a ^ (p ^ (n + m)) =
      (g (h a) - (h a) ^ (p ^ n)) + (h a - a ^ (p ^ m)) ^ (p ^ n) := by
    rw [sub_pow_char_pow, ← pow_mul, ← pow_add, add_comm m n]; ring
  rw [e]
  exact add_lt (hg.2 _ hha) ((lt_pow n).2 (hh.2 a ha))

theorem cg_div {g h : GK K} {u : ValuationSubring (Cl K)} {n m : ℕ} (hg : IsFrobeniusCongruence p g u n)
    (hh : IsFrobeniusCongruence p h u m) (hmn : m ≤ n) : IsFrobeniusCongruence p (g * h⁻¹) u (n - m) := by
  have hinv : ∀ a, h⁻¹ a ∈ u ↔ a ∈ u := fun a => by
    rw [← hh.1 (h⁻¹ a)]; simp
  refine ⟨fun a => by rw [AlgEquiv.mul_apply, hg.1, hinv], fun a ha => ?_⟩
  rw [AlgEquiv.mul_apply]
  set b := h⁻¹ a with hb
  have hbu : b ∈ u := (hinv a).2 ha
  have hhb : h b = a := by rw [hb]; simp
  rw [← lt_pow (p := p) m, sub_pow_char_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hmn]
  have e : (g b) ^ (p ^ m) - a ^ (p ^ n) = g (b ^ (p ^ m) - h b) + (g a - a ^ (p ^ n)) := by
    rw [map_sub, map_pow, hhb]; ring
  rw [e]
  refine add_lt ?_ (hg.2 a ha)
  rw [lt_map hg.1, ← neg_sub, Valuation.map_neg]
  exact hh.2 b hbu

theorem cg_one (u : ValuationSubring (Cl K)) : IsFrobeniusCongruence p (1 : GK K) u 0 := by
  refine ⟨fun a => by simp, fun a _ => ?_⟩
  simp

theorem cg_pow {g : GK K} {u : ValuationSubring (Cl K)} {n : ℕ} (hg : IsFrobeniusCongruence p g u n) :
    ∀ k : ℕ, IsFrobeniusCongruence p (g ^ k) u (n * k)
  | 0 => by simpa using cg_one (p := p) u
  | k + 1 => by
    rw [pow_succ', mul_add, mul_one, add_comm]
    exact cg_mul hg (cg_pow hg k)

end PadicSections.G.FrobeniusCongruenceExponent
