import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityLocal.ResidueConstants

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

theorem exists_closureConstant_of_mem_valuationSubring {p : ℕ} (hp : p.Prime) {ka : Type} [Field ka] [Finite ka] [CharP ka p]
    [Algebra ka K] (hK : B.IsFunField ka K) (W : ValuationSubring (Cl K)) (hwt : W ≠ ⊤)
    (z : Cl K) (hzL : z ∈ constantExtensionSubfield p K) (hz : z ∈ W) :
    ∃ c : Cl K, c ∈ ClosureConstantField (K := K) p ∧ W.valuation (z - c) < 1 := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have : Algebra.IsAlgebraic (constantExtensionSubfield p K) (Cl K) := isAlgebraic_closure_over_subfield (constantExtensionSubfield p K) (fun a => constantExtensionSubfield_K a)
  exact exists_constant_congr_of_integral hp hK W (PlaceBelowValuation p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) W hwt)
    (placeBelowValuation_val p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) W hwt) ⟨z, hzL⟩ hz

theorem constantExtension_le {p : ℕ} (hp : p.Prime) {ka : Type} [Field ka] [Finite ka] [CharP ka p]
    [Algebra ka K] (hK : B.IsFunField ka K) (ph : GK K)
    (hph : ∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka)
    (x : B.HPlace ka K) (w0 : ValuationSubring (Cl K)) (i m : ℕ) (hm : 1 ≤ m)
    (hb : below (frobeniusTranslateValuation ph w0 i) = x.1) (hwt : frobeniusTranslateValuation ph w0 i ≠ ⊤)
    (heq : ∀ z ∈ constantExtensionSubfield p K, (frobeniusTranslateValuation ph w0 i).valuation z < 1 ↔
      (frobeniusTranslateValuation ph w0 (i + m)).valuation z < 1)
    (hfin : Finite (IsLocalRing.ResidueField x.1)) :
    Nat.card (IsLocalRing.ResidueField x.1) ≤ Nat.card ka ^ m := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  set W := frobeniusTranslateValuation ph w0 i
  have hq : 1 < Nat.card ka := Finite.one_lt_card
  have key : ∀ a ∈ x.1, x.1.valuation (a ^ (Nat.card ka ^ m) - a) < 1 := by
    intro a ha
    set A := algebraMap K (Cl K) a
    have haW : A ∈ W := by
      have : a ∈ below W := by rw [hb]; exact ha
      exact this
    obtain ⟨c, hckb, hc1⟩ := exists_closureConstant_of_mem_valuationSubring hp hK W hwt A (constantExtensionSubfield_K a) haW
    have hc2 := (heq (A - c) (Subfield.sub_mem _ (constantExtensionSubfield_K a) (constantExtensionSubfield_k p K hckb))).1 hc1
    have hc3 := (frobeniusTranslateValuation_add_lt_one_iff ph w0 i m _).1 hc2
    have hcs : c ∈ kSet (K := K) p := mem_constants_of_mem_closureConstantField hp hckb
    rw [map_sub, show (ph ^ m) A = A from AlgEquiv.commutes _ a,
      frobenius_pow_apply_constant ph hph m _ hcs] at hc3
    have hcc : W.valuation (c ^ (Nat.card ka ^ m) - c) < 1 := by
      have e : c ^ (Nat.card ka ^ m) - c = (A - c) - (A - c ^ (Nat.card ka ^ m)) := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc1 hc3)
    have hceq := closureConstant_eq_of_congr_valuation hp W (Subfield.pow_mem _ hckb _) hckb hcc
    have hint : W.valuation A ≤ 1 := (W.valuation_le_one_iff _).2 haW
    have hcint : W.valuation c ≤ 1 := valuation_le_one_of_valuation_sub_lt_one₂ hint (by
      rw [← neg_sub, Valuation.map_neg]; exact hc1)
    have hpw := valuation_pow_sub_pow_lt_one₁₁ hint hcint hc1 (Nat.card ka ^ m)
    rw [hceq] at hpw
    have h4 : W.valuation (algebraMap K (Cl K) (a ^ (Nat.card ka ^ m) - a)) < 1 := by
      rw [map_sub, map_pow]
      have e : A ^ (Nat.card ka ^ m) - A = (A ^ (Nat.card ka ^ m) - c) - (A - c) := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hpw hc1)
    exact (valuation_algebraMap_lt_one_iff_of_comap_eq₃ hb _).1 h4
  have : Fintype (IsLocalRing.ResidueField x.1) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  refine card_le_of_forall_pow_eq_self (Nat.one_lt_pow (by omega) hq) fun r => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := IsLocalRing.residue_surjective r
  rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  simpa using key a ha

end FunctionFieldLFunctionRoots
end G
end PadicSections
