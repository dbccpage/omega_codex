import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.RationalFunctionResidues
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.IrreducibleFactor
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumFunctionField.FrobeniusFixedFinite

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem adjoinResiduesAtRoots_holds : AdjoinResiduesAtRoots := by
  intro M k _ _ _ _ p hp _ v dk hdk hkc Q hQ y hy z hz hzv
  have hF : Fact p.Prime := ⟨hp⟩
  set s := dk * Q.natDegree.factorial
  have hq2 : 2 ≤ p ^ dk := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hk : ∀ c : k, algebraMap k M c ∈ v := fun c =>
    mem_valuationSubring_of_pow_eq_self₈ v hq2 (by rw [← map_pow, hkc])
  have hks : ∀ c : k, c ^ (p ^ s) = c := fun c => pow_pow_mul_eq_self_of_pow_pow_eq₅ p c dk _ (hkc c)
  have hN0 : p ^ s ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hsmall : ∀ w : M, v.valuation w < 1 → v.valuation (w ^ (p ^ s) - w) < 1 := by
    intro w hw
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ hw)
    rw [map_pow]; exact pow_lt_one₀ zero_le hw hN0
  have hX : Irreducible (X : Polynomial k) := Polynomial.irreducible_X
  by_cases hyv : y ∈ v
  · have hy1 := (v.valuation_le_one_iff _).2 hyv
    by_cases hy0 : v.valuation y < 1
    · exact valuation_pow_sub_lt_one_of_mem_adjoin p s v hk hks y hyv X hX (by simpa using hy0) (hsmall y hy0) z hz hzv
    · have hyeq : v.valuation y = 1 := le_antisymm hy1 (not_lt.mp hy0)
      rcases hy with h | ⟨a, ha, hya⟩
      · exact absurd hyeq h
      have halg : IsAlgebraic k a := ⟨Q, hQ, ha⟩
      obtain ⟨e', he', hae⟩ := FrobeniusFixedAlgebraic.exists_frobenius_pow_fixed_of_isAlgebraic p halg
      have hq2' : 2 ≤ p ^ e' := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hav : a ∈ v := mem_valuationSubring_of_pow_eq_self₈ v hq2' hae
      have hya1 : v.valuation (y - a) < 1 :=
        lt_of_le_of_ne ((v.valuation_le_one_iff _).2 (sub_mem hyv hav)) hya
      have hQy : v.valuation (aeval y Q) < 1 := by
        have := valuation_aeval_sub_aeval_le v hk y a hyv hav Q
        rw [ha, sub_zero] at this
        exact lt_of_le_of_lt this hya1
      obtain ⟨π, hπ, _, hπy⟩ := exists_irreducible_dvd_valuation_aeval_lt_one v hk y hyv Q hQ hQy
      have hK0 : ∀ x ∈ (algebraMap k M).fieldRange, x ∈ v →
          v.valuation (x ^ (p ^ dk) - x) < 1 := by
        rintro x ⟨c, rfl⟩ _
        rw [← map_pow, hkc, sub_self, map_zero]; exact zero_lt_one
      obtain ⟨j, hj1, hjD, hj⟩ := exists_valuation_pow_sub_lt_one_of_root p hp v (algebraMap k M).fieldRange dk
        Q.natDegree hK0 a hav (Q.map (algebraMap k M))
        (Polynomial.map_ne_zero hQ) (Polynomial.natDegree_map_le)
        (fun i => by rw [Polynomial.coeff_map]; exact ⟨_, rfl⟩)
        (by rw [Polynomial.eval_map_algebraMap]; exact ha)
      have has : v.valuation (a ^ (p ^ s) - a) < 1 := by
        rw [valuation_pow_sub_lt_one_iff_residue_pow_eq v a hav] at hj ⊢
        obtain ⟨c, hc⟩ := Nat.dvd_factorial hj1 hjD
        have := pow_pow_mul_eq_self_of_pow_pow_eq₅ p (IsLocalRing.residue v ⟨a, hav⟩) (dk * j) c hj
        rw [show s = dk * j * c by rw [mul_assoc, ← hc]]
        exact this
      have hys : v.valuation (y ^ (p ^ s) - y) < 1 := by
        have e1 : y ^ (p ^ s) - y = (y - a) ^ (p ^ s) + (a ^ (p ^ s) - a) - (y - a) := by
          rw [sub_pow_char_pow]; ring
        rw [e1]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ hya1)
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ has)
        rw [map_pow]; exact pow_lt_one₀ zero_le hya1 hN0
      exact valuation_pow_sub_lt_one_of_mem_adjoin p s v hk hks y hyv π hπ hπy hys z hz hzv
  ·
    have hy0 : y ≠ 0 := fun h => hyv (h ▸ v.zero_mem)
    have hti : y⁻¹ ∈ v := (v.mem_or_inv_mem y).resolve_left hyv
    have htl : v.valuation y⁻¹ < 1 := by
      have h1 := (v.valuation_le_one_iff _).2 hti
      refine lt_of_le_of_ne h1 (fun h => hyv ?_)
      have : v.valuation y = 1 := by
        rw [map_inv₀] at h; exact inv_eq_one.mp h
      exact (v.valuation_le_one_iff _).1 this.le
    have hz' : z ∈ IntermediateField.adjoin k {y⁻¹} := by
      have hle : IntermediateField.adjoin k {y} ≤ IntermediateField.adjoin k {y⁻¹} := by
        rw [IntermediateField.adjoin_simple_le_iff]
        have := IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k y⁻¹)
        simpa using this
      exact hle hz
    exact valuation_pow_sub_lt_one_of_mem_adjoin p s v hk hks y⁻¹ hti X hX (by simpa using htl) (hsmall _ htl) z hz' hzv

end KummerReductionSourceData
end G
end PadicSections
