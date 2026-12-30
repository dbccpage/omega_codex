import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.ConstantRoot

namespace PadicSections
namespace G
namespace RootNearConstant

open GeomSumConstantValues FrobeniusRatioValuation Polynomial

variable {E : Type} [Field E]

theorem near_root (p : ℕ) [Fact p.Prime] [IsAlgClosed E] (W : ValuationSubring E) (c w : E)
    (hc : ∃ k, 1 ≤ k ∧ c ^ (p ^ k) = c) (hc0 : c ≠ 0) (j : ℕ) (hj : 1 ≤ j) (hw : w ∈ W)
    (hwc : W.valuation (w ^ (p ^ j - 1) - c) < 1) :
    ∃ g, (∃ k, 1 ≤ k ∧ g ^ (p ^ k) = g) ∧ W.valuation (w - g) < 1 := by
  have hp := (Fact.out : p.Prime)
  have hpj : 2 ≤ p ^ j := le_trans hp.two_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj)
  set P : E[X] := X ^ (p ^ j - 1) - C c with hP
  have hn : p ^ j - 1 ≠ 0 := by omega
  have hmon : P.Monic := monic_X_pow_sub_C c hn
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    (IsAlgClosed.card_roots_eq_natDegree)
  have hev : (P.roots.map fun a => w - a).prod = w ^ (p ^ j - 1) - c := by
    have := congrArg (Polynomial.eval w) hprod
    rw [eval_multiset_prod, Multiset.map_map] at this
    simpa [hP] using this
  have hroot : ∀ a ∈ P.roots, ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a := by
    intro a ha
    have h1 := (mem_roots hmon.ne_zero).1 ha
    have : a ^ (p ^ j - 1) = c := by
      have := h1.eq_zero; simp [hP, sub_eq_zero] at this; exact this
    exact const_root p c a hc hc0 j hj this
  by_contra hno
  push_neg at hno
  have hall : ∀ a ∈ P.roots, W.valuation (w - a) = 1 := by
    intro a ha
    have h1 := hno a (hroot a ha)
    have h2 : W.valuation (w - a) ≤ 1 :=
      (W.valuation_le_one_iff _).2 (W.sub_mem hw (const_mem p W a (hroot a ha)))
    exact le_antisymm h2 h1
  have : W.valuation ((P.roots.map fun a => w - a).prod) = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    exact hall a ha
  rw [hev] at this
  rw [this] at hwc
  exact lt_irrefl _ hwc

end RootNearConstant
end G
end PadicSections
