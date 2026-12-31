import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.ResidueActionReduction

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem residueRootCongruentConstant_aeval_mem {k M : Type} [Field k] [Field M] [Algebra k M]
    (W : ValuationSubring M) (hkW : ∀ c : k, algebraMap k M c ∈ W) (a : M) (ha : a ∈ W)
    (p : k[X]) : aeval a p ∈ W := by
  induction p using Polynomial.induction_on with
  | C c => simpa using hkW c
  | add p q hp hq => simpa using W.add_mem _ _ hp hq
  | monomial n c _ =>
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    exact W.mul_mem _ _ (hkW c) (W.pow_mem ha _)

theorem residueRootCongruentConstant_const_one {k M : Type} [Field k] [Field M] [Algebra k M]
    (W : ValuationSubring M) (hkW : ∀ c : k, algebraMap k M c ∈ W) (c : k) (hc : c ≠ 0) :
    W.valuation (algebraMap k M c) = 1 := by
  refine le_antisymm (W.valuation_le_one ⟨_, hkW c⟩) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 : W.valuation (algebraMap k M c * algebraMap k M c⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one, Valuation.map_one]
  rw [Valuation.map_mul] at h1
  have h2 : W.valuation (algebraMap k M c) * W.valuation (algebraMap k M c⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hlt (W.valuation_le_one ⟨_, hkW c⁻¹⟩)
  exact absurd h1 (ne_of_lt h2)

theorem residueRootCongruentConstant_holds : ResidueRootCongruentConstant := by
  intro k M _ _ _ hk W hkW a ha f hf0 hfv
  by_contra hno
  push Not at hno
  have hroots : Multiset.card f.roots = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  rw [← hf, map_mul, aeval_C, map_multiset_prod, Multiset.map_map, Valuation.map_mul,
    map_multiset_prod, Multiset.map_map,
    residueRootCongruentConstant_const_one W hkW _ (leadingCoeff_ne_zero.2 hf0), one_mul] at hfv
  have hge : 1 ≤ (Multiset.map (W.valuation ∘ (aeval a) ∘ fun r => X - C r) f.roots).prod := by
    apply Multiset.one_le_prod_of_one_le
    intro x hx
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
    simpa using hno r
  exact absurd hfv (not_lt.2 hge)

theorem residuallyTranscendentalSubfield_holds : ResiduallyTranscendentalSubfield := by
  intro k M _ _ _ W hkW a ha hno x hx
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := a) x).1 hx
  by_cases hs : s = 0
  · simp [hs]
  have hsv : W.valuation (aeval a s) = 1 :=
    le_antisymm (W.valuation_le_one ⟨_, residueRootCongruentConstant_aeval_mem W hkW a ha s⟩)
      (not_lt.1 (hno s hs))
  have hrv : W.valuation (aeval a r) ≤ 1 :=
    W.valuation_le_one ⟨_, residueRootCongruentConstant_aeval_mem W hkW a ha r⟩
  show _ ∈ W
  rw [← W.valuation_le_one_iff, map_div₀, hsv, div_one]
  exact hrv

end G
end PadicSections

end
