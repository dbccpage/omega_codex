import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.KernelLemmas
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.ProductOfLinearFunctions

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData

theorem apply_div_root_mem_kSet {K : Type} [Field K] {p N : ℕ} (hp : p.Prime) (hNp : ¬ p ∣ N) {y : Cl K}
    (hy0 : y ≠ 0) {b : K} (hy : y ^ N = algebraMap K (Cl K) b) (g : GK K) :
    g y / y ∈ kSet (K := K) p ∧ g y = (g y / y) * y := by
  refine ⟨ConstantsRootsOfUnity.kSet_of_pow_one hp hNp ?_, (div_mul_cancel₀ _ hy0).symm⟩
  rw [div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self (by rw [← hy]; exact pow_ne_zero _ hy0)]

theorem kummerCharacterInertia_pow {K : Type} [Field K] {p N : ℕ} (hp : p.Prime) (hNp : ¬ p ∣ N) {y : Cl K}
    (hy0 : y ≠ 0) {b : K} (hy : y ^ N = algebraMap K (Cl K) b) (g : GK K)
    (hg : ∀ x ∈ kSet (K := K) p, g x = x) (k : ℕ) : (g ^ k) y = (g y / y) ^ k * y := by
  obtain ⟨h1, h2⟩ := apply_div_root_mem_kSet hp hNp hy0 hy g
  generalize g y / y = ζ at h1 h2 ⊢
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hg ζ h1, h2, pow_succ]
    ring

theorem inertia_fixes_root_of_offFour {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Finite F] [CharP F p] {c : F}
    (hc0 : c ≠ 0) {N : ℕ} (hN : 1 ≤ N) (hNp : ¬ p ∣ N) {y : Cl (RatFunc F)} (hy0 : y ≠ 0)
    (e : Fin 3 → ℕ) (hy : y ^ N = algebraMap (RatFunc F) (Cl (RatFunc F)) (fz F c e))
    (w : ValuationSubring (Cl (RatFunc F))) (hw : OffFour c w) (g : GK (RatFunc F))
    (hg : ∀ x ∈ kSet (K := RatFunc F) p, g x = x) (hI : InertAt g w) : g y = y := by
  have hp : p.Prime := Fact.out
  haveI : CharP (Cl (RatFunc F)) p := (Algebra.charP_iff F (Cl (RatFunc F)) p).1 inferInstance
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
  have hz : w.valuation ratFuncVariableInClosure = 1 := le_antisymm (not_lt.1 hw4) (not_lt.1 hw1)
  have hcv : w.valuation (algebraMap F (Cl (RatFunc F)) c) = 1 := by
    haveI := Fintype.ofFinite F
    obtain ⟨f, -, hf⟩ := FiniteField.card F p
    refine valuation_eq_one_of_pow_pow_eq_self w hp (m := f) ?_ f.pos ?_
    · rw [← map_pow, ← hf, FiniteField.pow_card]
    · exact (map_ne_zero _).2 hc0
  have hv : ∀ b : Cl (RatFunc F), w.valuation b ≤ 1 → ¬ w.valuation (ratFuncVariableInClosure - b) < 1 →
      w.valuation (ratFuncVariableInClosure - b) = 1 := by
    intro b hb h
    refine le_antisymm ?_ (not_lt.1 h)
    exact le_trans (Valuation.map_sub _ _ _) (max_le hz.le hb)
  have h1 : w.valuation (ratFuncVariableInClosure - 1) = 1 := hv 1 (by rw [map_one]) hw2
  have h2 : w.valuation (ratFuncVariableInClosure - algebraMap F (Cl (RatFunc F)) c) = 1 := hv _ hcv.le hw3
  have hyv : w.valuation y = 1 := by
    have : w.valuation y ^ N = 1 := by
      rw [← map_pow, hy, algebraMap_fz_eq_prod_fF_pow, Fin.prod_univ_three]
      simp only [map_mul, map_pow]
      change w.valuation ratFuncVariableInClosure ^ e 0 * w.valuation (ratFuncVariableInClosure - 1) ^ e 1 *
        w.valuation (ratFuncVariableInClosure - algebraMap F (Cl (RatFunc F)) c) ^ e 2 = 1
      rw [hz, h1, h2]; simp
    exact (pow_eq_one_iff_left (by omega)).1 this
  obtain ⟨hz1, hz2⟩ := apply_div_root_mem_kSet hp hNp hy0 hy g
  have hyw : y ∈ w := (w.valuation_le_one_iff y).1 hyv.le
  have h3 := hI.2 y hyw
  rw [hz2, ← sub_one_mul, map_mul, hyv, mul_one] at h3
  by_contra hne
  have hne' : g y / y - 1 ≠ 0 := by
    intro h0
    apply hne
    rw [hz2, sub_eq_zero.1 h0, one_mul]
  obtain ⟨m, hm, hxm⟩ := sub_one_mem_kSet hz1
  exact absurd (valuation_eq_one_of_pow_pow_eq_self w hp hxm hm hne') (ne_of_lt h3)

end LFunctionModPrime
end G
end PadicSections
