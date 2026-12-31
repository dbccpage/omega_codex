import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.ResidueFrobenius
import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.InertiaStatements

namespace PadicSections
namespace G

open Polynomial

theorem exists_constant_valuation_sub_lt_one {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) (W : ValuationSubring A) (hW : W ≠ ⊤) (a : A)
    (ha : a ∈ W) : ∃ c : A, IsFrobeniusPeriodicConstant p A c ∧ W.valuation (a - c) < 1 := by
  have : IsAlgClosed A := hS.2.2.2.2.isAlgClosed
  have hp : p.Prime := hS.1
  obtain ⟨N, hN, hv⟩ := exists_valuation_frobenius_pow_sub_lt_one hS W hW a ha
  have h2 : 1 < p ^ N := Nat.one_lt_pow (by omega) hp.one_lt
  let q : A[X] := X ^ (p ^ N) - X
  have hq : q.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h2)
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have hev : eval a q = (q.roots.map fun c => a - c).prod := by
    conv_lhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    simp
  by_contra H
  push Not at H
  have hge : 1 ≤ W.valuation (eval a q) := by
    rw [hev, map_multiset_prod, Multiset.map_map]
    refine Multiset.one_le_prod_of_one_le fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
    have hr : c ^ (p ^ N) - c = 0 := by
      have := (mem_roots hq.ne_zero).1 hc
      simpa [q] using this
    exact H c ⟨N, hN, sub_eq_zero.1 hr⟩
  have : eval a q = a ^ (p ^ N) - a := by simp [q]
  rw [this] at hge
  exact absurd hv (not_lt.mpr hge)

theorem fixesPlaceAndConstantsInInertia_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : FixesPlaceAndConstantsInInertia p ka E A := by
  intro hS W hW g hf hc
  refine ⟨hf, fun a ha => ?_⟩
  obtain ⟨c, hcC, hac⟩ := exists_constant_valuation_sub_lt_one hS W hW a ha
  have e : g a - a = g (a - c) - (a - c) := by rw [map_sub, hc c hcC]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ((val_lt_map hf _).2 hac) hac)

end G
end PadicSections
