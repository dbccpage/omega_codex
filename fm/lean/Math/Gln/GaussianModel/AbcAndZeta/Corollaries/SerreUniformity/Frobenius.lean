import Gln.ForMathlib.Modular.Galois.Kronecker
import Gln.ForMathlib.NumberField.Prime.Counting
import Gln.ForMathlib.Valuation.Interpolation
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Intersection
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Modular arithmeticModularFunctions NumberField IsDedekindDomain Finset
  Real Module
open scoped MatrixGroups Classical

namespace SerreUniformityTheory.SmallImagePoint

variable {p : ℕ} [Fact p.Prime] (S : SmallImagePoint p) {n : ℕ}

section Prime

variable {S} {l d : ℕ} {O : ValuationSubring ℂ} (hl : l.Prime) (l_lt : O.valuation l < 1)
  (unit : O.valuation S.badModulus = 1)
include hl l_lt unit

theorem valuation_sum_sub_heckeSum_le {Q : (S.levelField S.badModulus →ₐ[ℚ] ℂ) → S.conjugates}
    {Y : _ → MatMod S.badModulus} (f : arithmeticModularFunctions S.badModulus)
    (conj : ∀ τ : S.levelField _ →ₐ[ℚ] ℂ, τ (S.value f) = f.1 (Y τ) (Q τ)) :
    O.valuation (∑ τ, (f.1 (Y τ) (Q τ) - ∑ B ∈ heckeReps l,
      f.1 (reduce _ B * Y τ) (moebiusAct B (Q τ)))) ≤ O.valuation l := by
  have j_mem (τ) := S.jInvariant_conjugate_mem (Q τ) unit
  have fermat : O.valuation (∑ τ, f.1 (Y τ) (Q τ) - ∑ τ, f.1 (Y τ) (Q τ) ^ l) ≤ O.valuation l :=
    valuation_sum_sub_sum_pow_le hl l_lt (fun τ ↦ apply_mem_of_jInvariant_mem f.2 _ (j_mem τ))
      ((trace_eq_sum_embeddings (K := ℚ) ℂ).trans (sum_congr rfl fun τ _ ↦ conj τ))
  have kronecker := O.valuation.map_sum_le (s := univ) fun τ _ ↦
    valuation_pow_sub_heckeSum_le hl l_lt unit (j_mem τ) (Y τ) f.2
  simpa using O.valuation.map_add_le fermat kronecker

variable (le : l ≤ d) (hd : d ^ 2 ≤ p)
include le hd

theorem jInvariant_moebiusAct_ne (Q : S.conjugates) {B} (hB : B ∈ heckeReps l) :
    jInvariant (moebiusAct B Q) ≠ jInvariant S.P := fun eq ↦ by
  have link : IsIsogenousInDegree l (jInvariant Q) (jInvariant S.P) := by
    simpa only [det_of_mem_heckeReps hB, eq] using! (isIsogeny_moebiusAct hB Q).isIsogenousInDegree
  obtain ⟨linked, k, eq⟩ := exists_eq_sq_mul_isogenyDegree link
  obtain rfl : k = 1 := Nat.isUnit_iff.1 (hl.squarefree k ⟨_, by rw [eq, sq]⟩)
  obtain rfl : l = S.isogenyDegree Q := by simpa using eq
  have small : S.HasSmallIsogeny Q := ⟨linked, by grw [le, hd, ← Nat.le_self_pow three_ne_zero]⟩
  exact (O.valuation.map_natCast_eq_one_iff hl l_lt).1 unit
    (dvd_of_mul_left_dvd small.dvd_badModulus)

theorem exists_prod_valuation_sub_le : ∃ s : Finset ℂ, ↑s ⊆ S.congruentValues O d ∧
    ∏ y ∈ s, O.valuation (modularLambda S.P - y) ≤ O.valuation l := by
  choose σ Q Y hY conj using S.exists_isGaloisMatrix_of_embedding (N := S.badModulus)
  let B (o : Option (heckeReps l)) : MatInt := o.elim 1 (↑)
  let χ (i : (_ →ₐ[ℚ] ℂ) × Option (heckeReps l)) : arithmeticModularFunctions S.badModulus →* ℂ :=
    { toFun f := f.1 (reduce _ (B i.2) * Y i.1) (moebiusAct (B i.2) (Q i.1))
      map_one' := rfl, map_mul' _ _ := rfl }
  have χ_none (τ : S.levelField _ →ₐ[ℚ] ℂ) (f) : χ (τ, none) f = τ (S.value f) := by
    simp [χ, B, reduce, conj]
  have j_mem (τ) := S.jInvariant_conjugate_mem (Q τ) unit
  have integral : ∀ i f, χ i f ∈ O
    | (τ, none), f => apply_mem_of_jInvariant_mem f.2 _ (by simpa [B] using j_mem τ)
    | (τ, some B), f => apply_mem_of_jInvariant_mem f.2 _ (jInvariant_moebiusAct_mem B.2 (j_mem τ))
  have congruence (f) : O.valuation (∑ i, i.2.elim 1 (-1) * χ i f) ≤ O.valuation l := by
    simpa [χ, B, reduce, Fintype.sum_prod_type, ← sum_attach (heckeReps l), sub_eq_add_neg] using
      valuation_sum_sub_heckeSum_le hl l_lt unit f (conj · f)
  let i₀ := ((S.levelField S.badModulus).val, (none : Option (heckeReps l)))
  have base (f) : χ i₀ f = f.1 1 S.P := χ_none _ f
  have other : ∀ i ≠ i₀, ¬∀ f : arithmeticModularFunctions _, χ i f = f.1 1 S.P
    | (τ, none), ne, all =>
      ne (Prod.ext (S.eq_val_of_value fun f ↦ (χ_none τ f).symm.trans (all f)) rfl)
    | (τ, some B), _, all => jInvariant_moebiusAct_ne hl l_lt unit le hd (Q τ) B.2
        (all ⟨_, arithmeticModularFunctions.jInvariant_mem⟩)
  have degree : ∀ o, 0 < (B o).det ∧ (B o).det ≤ d
    | none => by simpa [B] using hl.one_le.trans le
    | some Z => by simpa [B, det_of_mem_heckeReps Z.2] using ⟨hl.pos, le⟩
  obtain ⟨f₀, hf₀, f₀_eq⟩ := exists_apply_eq_mul_modularLambda S.two_dvd_badModulus
  set u : ℂ := (6 * S.badModulus) ^ 12
  have u_unit : O.valuation u = 1 := by rw [map_pow, S.valuation_six_mul_badModulus unit, one_pow]
  have covers (i) (ne : i ≠ i₀) (near : ∀ f, O.valuation (χ i f - χ i₀ f) < 1) :
      ∃ y ∈ S.congruentValues O d, χ i ⟨f₀, hf₀⟩ = u * y := by
    obtain ⟨R, mem, same⟩ := exists_mem_congruentValues unit (hY i.1) ⟨(degree _).1, rfl⟩
      (le := (degree _).2) (near := fun f hf ↦ by simpa [base] using! near ⟨f, hf⟩)
      (ne := fun all ↦ other i ne fun f ↦ all f f.2)
    exact ⟨modularLambda R, mem, (same f₀ hf₀).trans (f₀_eq R)⟩
  obtain ⟨s, subset, prod_le⟩ : ∃ s : Finset ℂ, ↑s ⊆ S.congruentValues O d ∧
      O.valuation 1 * ∏ y ∈ s, O.valuation (χ i₀ ⟨f₀, hf₀⟩ - u * y) ≤ O.valuation l :=
    O.valuation.exists_map_mul_prod_sub_le (fun i f ↦ O.valuation_le_one ⟨_, integral i f⟩)
      congruence i₀ (x := fun _ ↦ ⟨f₀, hf₀⟩) covers
  have cancel (y) : O.valuation (χ i₀ ⟨f₀, hf₀⟩ - u * y) = O.valuation (modularLambda S.P - y) := by
    rw [(base _).trans (f₀_eq _), ← mul_sub, map_mul, u_unit, one_mul]
  exact ⟨s, subset, by simpa only [cancel, map_one, one_mul] using prod_le⟩

end Prime

theorem sq_le_referenceHeight (hn : 100 ≤ n) (hnp : n ^ 4 ≤ p) :
    (n ^ 2 : ℝ) ≤
      10 ^ 43 * S.referenceHeight * (finrank ℚ S.lambdaField + n * S.smallIsogenyCount) := by
  let a : ℝ := finrank ℚ S.lambdaField + n * S.smallIsogenyCount
  let N := primorial (n ^ 2)
  have chebyshev : (n ^ 2 / 4 : ℝ) ≤ log N :=
    calc (n ^ 2 / 4 : ℝ) ≤ Chebyshev.theta (n ^ 2) :=
          Chebyshev.sq_div_four_le_theta_sq (mod_cast hn)
      _ = log N := by rw [Chebyshev.theta_eq_log_primorial, ← Nat.cast_pow, Nat.floor_natCast]
  have n_pos : 0 < n := by omega
  have le_p : (1 * n) ^ 4 ≤ p := by rwa [one_mul]
  have each (Q) {v w : Fin 2 → GaloisField p 2} (hv : v ≠ 0) :
      S.HasCommonMultipleOfHeightLE (S.isogenousValues Q (lineTransporter p v w) (n ^ 2))
        (n / (1 : ℕ)) := by
    have of_mem (linked : S.IsIsogenousConjugate Q) : (1 * n) ^ 2 ≤ n ^ 2 * S.isogenyDegree Q := by
      simpa using Nat.le_mul_of_pos_right (n ^ 2) linked.isogenyDegree_ne_zero.bot_lt
    have of_le (le : p ≤ S.isogenyDegree Q) : (1 * n) ^ 6 ≤ n ^ 2 * S.isogenyDegree Q :=
      calc (1 * n) ^ 6 = n ^ 2 * n ^ 4 := by ring
        _ ≤ n ^ 2 * S.isogenyDegree Q := by grw [hnp, le]
    exact S.hasCommonMultipleOfHeightLE_isogenousValues n_pos one_pos le_p Q hv le_rfl (hW := n_pos)
      (fun linked _ ↦ of_mem linked) fun _ ↦ of_le
  have multiple : S.HasCommonMultipleOfHeightLE (S.congruentValues · (n ^ 2)) (12 * a) := by
    simpa [a, mul_comm] using S.hasCommonMultipleOfHeightLE_congruentValues n_pos one_pos le_p
      (by positivity) fun Q _ _ hv _ ↦ each Q hv
  have ord_le (v : HeightOneSpectrum (𝓞 ℚ)) : (v.ord (N : ℚ) : ℝ) ≤ v.ord (v.residueChar : ℚ) := by
    grw [v.ord_natCast, v.ord_residueChar, (squarefree_primorial _).natFactorization_le_one,
      Nat.cast_one, mul_one]
  have intersection : primeAverage (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ v.ord (N : ℚ)) ≤
      10 ^ 40 * S.referenceHeight * (12 * a) + 1 * log S.badModulus := by
    refine multiple.primeAverage_le (by fun_prop) zero_le_one (by simpa only [one_mul])
      fun v O hO unit pos ↦ ?_
    set l := v.residueChar
    have le : l ≤ n ^ 2 := v.residueChar_prime.dvd_primorial_iff.1 <|
      by_contra fun not_dvd ↦ by simp [N, v.ord_natCast_of_not_dvd not_dvd] at pos
    have lt : O.valuation l < 1 := lt_of_le_of_ne (O.valuation_le_one ⟨_, natCast_mem O _⟩)
      (by simp [l, valuation_natCast_eq_one_iff hO])
    obtain ⟨s, subset, prod_le⟩ : ∃ s : Finset ℂ, ↑s ⊆ S.congruentValues O (n ^ 2) ∧
        ∏ y ∈ s, O.valuation (modularLambda S.P - y) ≤ O.valuation l :=
      exists_prod_valuation_sub_le v.residueChar_prime lt unit le (by rwa [← pow_mul])
    exact ⟨l, s, ord_le v, subset, by simpa⟩
  have bad_le : log S.badModulus ≤ S.referenceHeight * a :=
    calc log S.badModulus ≤ S.referenceHeight :=
          le_add_of_nonneg_left (by positivity [absLogHeight₁_nonneg (jInvariant S.P)])
      _ ≤ S.referenceHeight * a := le_mul_of_one_le_right S.referenceHeight_nonneg <|
          le_add_of_le_of_nonneg (mod_cast finrank_pos) (by positivity)
  calc (n ^ 2 : ℝ) ≤ 4 * log N := by linarith only [chebyshev]
    _ ≤ 4 * (10 ^ 40 * S.referenceHeight * (12 * a) + log S.badModulus) := by
        grw [← primeAverage_ord_natCast (K := ℚ) N, intersection, one_mul]
    _ ≤ 10 ^ 43 * S.referenceHeight * a := by
        linarith only [bad_le, log_natCast_nonneg S.badModulus]

end SerreUniformityTheory.SmallImagePoint
