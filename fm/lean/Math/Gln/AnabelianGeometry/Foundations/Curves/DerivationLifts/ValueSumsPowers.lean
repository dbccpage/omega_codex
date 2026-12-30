import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.RegularElements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem curve_value_sum_smul (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) {ι : Type} (s : Finset ι) (r : ι → Ω) (x : ι → C.F)
    (hx : ∀ k ∈ s, x k ∈ V.1) :
    C.vl V (∑ k ∈ s, r k • x k) = ∑ k ∈ s, r k * C.vl V (x k) ∧ (∑ k ∈ s, r k • x k) ∈ V.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using placeValue_zero_of_valuation_lt_one C V 0 (by simp)
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih (fun k hk => hx k (Finset.mem_insert_of_mem hk))
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      curve_value_smul_add p K k Ω hp hU C hC V _ _ _ (hx i (Finset.mem_insert_self i s)) h2, h1]
    refine ⟨rfl, V.1.add_mem _ _ ?_ h2⟩
    rw [Algebra.smul_def]; exact V.1.mul_mem _ _ (V.2.1 _) (hx i (Finset.mem_insert_self i s))

theorem curve_value_pow (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) (x : C.F) (hx : x ∈ V.1) (n : ℕ) :
    C.vl V (x ^ n) = C.vl V x ^ n := by
  induction n with
  | zero => have := curve_value_algebraMap C V 1; rw [map_one] at this; simpa using this
  | succ n ih =>
    rw [pow_succ, curve_value_mul p K k Ω hp hU C hC V _ _ (V.1.pow_mem hx n) hx, ih, pow_succ]

end PadicSections.G.Mv
