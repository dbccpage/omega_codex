import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.ResiduePolynomial
import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.AlgebraicOverFiniteField

namespace PadicSections
namespace G

open Polynomial

theorem exists_valuation_frobenius_pow_sub_lt_one {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) (W : ValuationSubring A) (hW : W ≠ ⊤) (a : A)
    (ha : a ∈ W) : ∃ N : ℕ, 1 ≤ N ∧ W.valuation (a ^ (p ^ N) - a) < 1 := by
  have : Algebra.IsAlgebraic E A := hS.2.2.2.2.isAlgebraic
  have : Finite ka := hS.2.1
  have : Fintype ka := Fintype.ofFinite ka
  have : CharP ka p := hS.2.2.1
  have hka : ∀ c : ka, ((algebraMap E A).comp (algebraMap ka E)) c ∈ W := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    have h1 : c ^ (Fintype.card ka - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc
    have hm : Fintype.card ka - 1 ≠ 0 := by
      have := Fintype.one_lt_card (α := ka); omega
    refine mem_valuationSubring_of_pow_eq_one W hm ?_
    rw [← map_pow, h1, map_one]
  let φ : ka →+* W := ((algebraMap E A).comp (algebraMap ka E)).codRestrict W.toSubring hka
  let res := IsLocalRing.residue W
  let _ : Algebra ka (IsLocalRing.ResidueField W) := (res.comp φ).toAlgebra
  have hres0 : ∀ z : W, W.valuation (z : A) < 1 → res z = 0 := fun z hz =>
    (IsLocalRing.residue_eq_zero_iff z).2 ((ValuationSubring.valuation_lt_one_iff W z).2 hz)
  have L1 : ∀ b : E, ∀ hb : algebraMap E A b ∈ W, IsAlgebraic ka (res ⟨_, hb⟩) := by
    intro b hb
    obtain ⟨f, hf0, hfv⟩ := exists_polynomial_valuation_aeval_lt_one hS W hW b hb
    refine ⟨f, hf0, ?_⟩
    have hmem : algebraMap E A (aeval b f) ∈ W := (ValuationSubring.valuation_le_one_iff _ _).mp hfv.le
    have e1 : (⟨algebraMap E A (aeval b f), hmem⟩ : W) = eval₂ φ ⟨_, hb⟩ f := by
      apply Subtype.ext
      have h2 := Polynomial.hom_eval₂ f φ W.toSubring.subtype ⟨_, hb⟩
      have hc : W.toSubring.subtype.comp φ = (algebraMap E A).comp (algebraMap ka E) := by
        ext c; rfl
      rw [hc] at h2
      refine Eq.trans ?_ h2.symm
      show algebraMap E A (aeval b f) = _
      rw [aeval_def, Polynomial.hom_eval₂]
      rfl
    rw [aeval_def, RingHom.algebraMap_toAlgebra]
    have h3 := Polynomial.hom_eval₂ f φ res ⟨_, hb⟩
    rw [← h3, ← e1]
    exact hres0 _ hfv
  have hint : IsIntegral E a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  set g := minpoly E a with hgdef
  have hg : g.Monic := minpoly.monic hint
  have hga : aeval a g = 0 := minpoly.aeval E a
  obtain ⟨j, hj, hjmax⟩ := g.support.exists_max_image
    (fun i => W.valuation (algebraMap E A (g.coeff i))) (nonempty_support_iff.2 hg.ne_zero)
  set c := g.coeff j with hcdef
  have hc0 : c ≠ 0 := mem_support_iff.1 hj
  have hvc0 : W.valuation (algebraMap E A c) ≠ 0 := by simpa using hc0
  have hH : ∀ i, algebraMap E A (g.coeff i / c) ∈ W := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ (pos_iff_ne_zero.mpr hvc0)]
    by_cases hi : i ∈ g.support
    · exact hjmax i hi
    · rw [notMem_support_iff.1 hi, map_zero, map_zero]; exact zero_le
  have hjle : j < g.natDegree + 1 := Nat.lt_succ_of_le (le_natDegree_of_mem_supp j hj)
  let P : (IsLocalRing.ResidueField W)[X] :=
    ∑ i ∈ Finset.range (g.natDegree + 1), C (res ⟨_, hH i⟩) * X ^ i
  have hPc : ∀ n, P.coeff n = if n ∈ Finset.range (g.natDegree + 1) then res ⟨_, hH n⟩ else 0 := by
    intro n
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hPj : P.coeff j = 1 := by
    rw [hPc, if_pos (Finset.mem_range.2 hjle)]
    have : (⟨_, hH j⟩ : W) = 1 := by
      apply Subtype.ext
      show algebraMap E A (c / c) = 1
      rw [div_self hc0, map_one]
    rw [this, map_one]
  have hP0 : P ≠ 0 := by
    intro h0; have := hPj; rw [h0, coeff_zero] at this; exact zero_ne_one this
  have hPalg : ∀ n, IsAlgebraic ka (P.coeff n) := by
    intro n
    rw [hPc]
    split_ifs
    · exact L1 _ (hH n)
    · exact isAlgebraic_zero
  have hPa : aeval (res ⟨a, ha⟩) P = 0 := by
    simp only [P, map_sum, map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_self, RingHom.id_apply]
    simp only [← map_pow, ← map_mul, ← map_sum]
    apply hres0
    have hz : ((∑ i ∈ Finset.range (g.natDegree + 1), (⟨_, hH i⟩ : W) * ⟨a, ha⟩ ^ i : W) : A) =
        (algebraMap E A c)⁻¹ * aeval a g := by
      rw [aeval_eq_sum_range, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      change algebraMap E A (g.coeff i) / algebraMap E A c * a ^ i = _
      ring
    rw [hz, hga, mul_zero, map_zero]
    exact zero_lt_one
  have halg := isAlgebraic_of_root_of_isAlgebraic_coeff P hP0 hPalg _ hPa
  obtain ⟨N, hN, hNx⟩ := frobenius_exists_pow_char_pow_eq_self_of_isAlgebraic p _ halg
  refine ⟨N, hN, ?_⟩
  have : res (⟨a, ha⟩ ^ (p ^ N) - ⟨a, ha⟩) = 0 := by
    rw [map_sub, map_pow, hNx, sub_self]
  have hm := (ValuationSubring.valuation_lt_one_iff W _).1
    ((IsLocalRing.residue_eq_zero_iff _).1 this)
  simpa using hm

end G
end PadicSections
