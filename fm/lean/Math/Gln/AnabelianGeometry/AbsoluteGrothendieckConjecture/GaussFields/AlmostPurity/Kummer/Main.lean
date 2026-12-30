import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Kummer.GeneratorImprovement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Kummer.IntegralGenerator

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial

theorem aeval_mem_subring_of_coeff_mem {N : Type*} [Field N] (K : Subfield N) (S : Subring N) (G : K[X])
    (x : N) (hc : ∀ i, algebraMap K N (G.coeff i) ∈ S) (hx : x ∈ S) : aeval x G ∈ S := by
  rw [aeval_eq_sum_range]
  refine S.sum_mem (fun i _ => ?_)
  rw [Algebra.smul_def]
  exact S.mul_mem (hc i) (S.pow_mem hx i)

theorem radicalExt_exists_integral_generator {N : Type*} [Field N] (p : ℕ) [hp : Fact p.Prime]
    (v : AddValuation N (WithTop ℝ)) (C K : Subfield N) [FiniteDimensional K N] [IsGalois K N]
    (y : N) (hC : isRootClosedConstantSet p v (C : Set N)) (hCK : C ≤ K)
    (hv : ∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) (hy : y ^ p ∈ K) (hyK : y ∉ K)
    (hKval : ∀ x ∈ (K : Set N), x ≠ 0 → ∃ c ∈ (C : Set N), v c = v x)
    (δ : ℝ) (hδ : 0 < δ) (hPow : integralIsPthPowerMod p v (K : Set N) δ)
    (ε' : ℚ) (hε'0 : 0 < ε') (hε'm : 4 * (((p : ℝ) - 1) * ε') < min δ (1 / ((p : ℝ) - 1))) :
    (∃ x : N, ∃ c ∈ (C : Set N), v c = ((((p : ℝ) - 1) * ε' : ℝ) : WithTop ℝ) ∧ 0 ≤ v x ∧
      IntermediateField.adjoin K {x} = IntermediateField.adjoin K {y} ∧
      (∀ i, 0 ≤ v (algebraMap K N ((minpoly K x).coeff i))) ∧
      ∃ u : N, v u = 0 ∧ ((minpoly K x).map (algebraMap K N)).derivative.eval x = c * u) ∧
    integralIsPthPowerMod p v ((IntermediateField.adjoin K {y} : IntermediateField K N) : Set N)
      (min δ (1 / ((p : ℝ) - 1)) - 2 * (((p : ℝ) - 1) * ε')) := by
  classical
  have hp0 : 0 < p := hp.out.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hP1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp2q : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
  have hvp1 : v (p : N) = ((1 : ℝ) : WithTop ℝ) := hC.2.2.2
  have hvp : (1 : WithTop ℝ) ≤ v (p : N) := by rw [hvp1, WithTop.coe_one]
  set m0 := min δ (1 / ((p : ℝ) - 1)) with hm0
  set κ : ℝ := ((p : ℝ) - 1) * ε' with hκ
  have hε'r : (0 : ℝ) < ε' := by exact_mod_cast hε'0
  have hκ0 : 0 < κ := by positivity
  have hm0δ : m0 ≤ δ := min_le_left _ _
  have hm0p : m0 ≤ 1 / ((p : ℝ) - 1) := min_le_right _ _
  have hinv1 : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one hP1]; linarith
  set ρq : ℚ := 1 / ((p : ℚ) - 1) - ε' with hρq
  have hρr : ((ρq : ℚ) : ℝ) = 1 / ((p : ℝ) - 1) - ε' := by rw [hρq]; push_cast; ring
  have hε'lt : (ε' : ℝ) < 1 / ((p : ℝ) - 1) := by
    have : (ε' : ℝ) ≤ κ := by rw [hκ]; nlinarith
    linarith
  set ρ : ℝ := ((ρq : ℚ) : ℝ) with hρ
  have hρ0 : 0 < ρ := by rw [hρr]; linarith
  have hρκ : ((p : ℝ) - 1) * ρ = 1 - κ := by rw [hρr, hκ]; field_simp
  have hρ1 : ((p : ℝ) - 1) * ρ < 1 := by rw [hρκ]; linarith
  have hy0 : y ≠ 0 := fun h => hyK (h ▸ K.zero_mem)
  have hτ0 : (0 : ℚ) < p * ρq := by
    have : (0 : ℝ) < ((p * ρq : ℚ) : ℝ) := by push_cast; rw [← hρ]; positivity
    exact_mod_cast this
  have hη0 : (0 : ℚ) < (p - 1) * ε' := by
    have : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    positivity
  have hτη : ∀ α : ℚ, α ≤ p * ρq → α + (p - 1) * ε' ≤ 1 + α / p := by
    intro α hα
    have hpq : (0 : ℚ) < p := by linarith
    have hp1q : (p : ℚ) - 1 ≠ 0 := by linarith
    have hρq' : ((p : ℚ) - 1) * ρq = 1 - (p - 1) * ε' := by rw [hρq]; field_simp
    have hβ : α / p ≤ ρq := by rw [div_le_iff₀ hpq]; linarith
    have key : ((p : ℚ) - 1) * (α / p) ≤ 1 - (p - 1) * ε' := by
      rw [← hρq']; exact mul_le_mul_of_nonneg_left hβ (by linarith)
    have e2 : α - α / p = ((p : ℚ) - 1) * (α / p) := by field_simp
    linarith
  obtain ⟨s, hsK, hs0, hs⟩ := exists_le_addValuation_mul_pow_sub_one v p C K hC hCK hKval δ hδ hPow (y ^ p) hy
    (pow_ne_zero _ hy0) (p * ρq) hτ0 ((p - 1) * ε') hη0 hτη
  set Y := y * s with hYdef
  have hY1 : (((p : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ v (Y ^ p - 1) := by
    rw [hYdef, mul_pow]; convert hs using 2; push_cast; rfl
  have hYK : Y ∉ K := by
    intro h; apply hyK
    have : y = Y * s⁻¹ := by rw [hYdef, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [this]; exact K.mul_mem h (K.inv_mem hsK)
  have hwK : Y ^ p ∈ K := by rw [hYdef, mul_pow]; exact K.mul_mem hy (K.pow_mem hsK p)
  obtain ⟨l, hlC, hlv⟩ := hC.2.2.1 ρq
  have hl : v l = (ρ : WithTop ℝ) := hlv
  obtain ⟨hx0, hadj, hcoef, hder, hu, hint2⟩ :=
    integral_generator_minpoly_properties v p C K hC hCK hv Y hYK hwK l hlC ρ hl hρ0 hρ1 hY1
  set x := (Y - 1) / l with hx
  set c1 : N := (p : N) * (l ^ (p - 1))⁻¹ with hc1
  have hlK : l ∈ K := hCK hlC
  have hl0 : l ≠ 0 := ne_zero_of_val v hl
  have hc1C : c1 ∈ C := C.mul_mem (natCast_mem C p) (C.inv_mem (C.pow_mem hlC _))
  have hc1v : v c1 = (κ : WithTop ℝ) := by
    rw [hc1, addValuation_mul_eq_coe v hvp1 (addValuation_inv_eq_coe v (addValuation_pow_eq_coe v hl (p - 1)))]
    congr 1
    rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
    linarith [hρκ]
  have hc10 : c1 ≠ 0 := ne_zero_of_val v hc1v
  have hyY : y = Y * s⁻¹ := by rw [hYdef, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
  have hadjYy : IntermediateField.adjoin K {Y} = IntermediateField.adjoin K {y} := by
    apply le_antisymm
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      exact IntermediateField.mul_mem _ (IntermediateField.mem_adjoin_simple_self K y)
        (IntermediateField.algebraMap_mem _ (⟨s, hsK⟩ : K))
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      rw [hyY]
      exact IntermediateField.mul_mem _ (IntermediateField.mem_adjoin_simple_self K Y)
        (IntermediateField.algebraMap_mem _ (⟨s⁻¹, K.inv_mem hsK⟩ : K))
  refine ⟨⟨x, c1, hc1C, hc1v, hx0, hadj.trans hadjYy, hcoef, Y ^ (p - 1), hu, hder⟩, ?_⟩
  have hyp445 : 0 < m0 := by linarith
  set θ1 := m0 - κ with hθ1
  have hθ1le : θ1 ≤ 1 := by linarith
  have hθ1pos : 0 < θ1 := by linarith
  set E := IntermediateField.adjoin K {Y} with hE
  set R : Subring N := E.toSubfield.toSubring with hR
  set S := pthPowerModValSubring v p hvp R θ1 hθ1le with hS
  obtain ⟨c', hc'C, hc'p⟩ := hC.1 c1 hc1C p hp0
  have hc'0 : c' ≠ 0 := fun h => hc10 (by rw [← hc'p, h, zero_pow hp0.ne'])
  have hc'K : c' ∈ K := hCK hc'C
  have hKE : ∀ b ∈ K, b ∈ E := fun b hb => IntermediateField.algebraMap_mem E (⟨b, hb⟩ : K)
  have hc'E : c' ∈ E := hKE c' hc'K
  have hxE : x ∈ E := by
    rw [← hadj]; exact IntermediateField.mem_adjoin_simple_self K x
  have hm0leOne : ((m0 : ℝ) : WithTop ℝ) ≤ 1 := by
    rw [← WithTop.coe_one]; exact withTop_coe_real_le_coe (by linarith)
  have hxS : x ∈ S := by
    refine ⟨hx0, ?_⟩
    have hlp : v (l ^ p) = (((p : ℕ) * ρ : ℝ) : WithTop ℝ) := addValuation_pow_eq_coe v hl p
    set a := (Y ^ p - 1) / l ^ p with ha
    have ha0 : 0 ≤ v a := by
      have := coe_sub_le_addValuation_div v hY1 hlp; rwa [sub_self, WithTop.coe_zero] at this
    have haK : a ∈ K := K.div_mem (K.sub_mem hwK K.one_mem) (K.pow_mem hlK p)
    obtain ⟨b0, hb0K, hb00, hb0⟩ := hPow a haK ha0
    have htv : (ρ : WithTop ℝ) ≤ v (l * x) := by
      have := add_le_addValuation_mul_withTop v (le_of_eq hl.symm) hx0; rwa [add_zero] at this
    have hM := le_addValuation_one_add_pow_sub_terms v p hvp hρ0.le htv
    have htY : 1 + l * x = Y := by rw [hx, mul_div_cancel₀ _ hl0]; ring
    rw [htY] at hM
    have hlpow : l ^ p = l ^ (p - 1) * l := by rw [← pow_succ, Nat.sub_add_cancel hp0]
    have hL1 : l ^ (p - 1) ≠ 0 := pow_ne_zero _ hl0
    set M := Y ^ p - 1 - (p : N) * (l * x) - (l * x) ^ p with hMdef
    have hgen : ∀ X : N, (Y ^ p - 1) / l ^ p = X ^ p + (p : N) * (l ^ (p - 1))⁻¹ * X +
        (Y ^ p - 1 - (p : N) * (l * X) - (l * X) ^ p) / l ^ p := by
      intro X
      rw [mul_pow, hlpow]
      field_simp
      linear_combination (X ^ p) * hlpow
    have hexp : a = x ^ p + c1 * x + M / l ^ p := hgen x
    have hMv := coe_sub_le_addValuation_div v hM hlp
    have hMm : (m0 : WithTop ℝ) ≤ v (M / l ^ p) := by
      refine le_trans (withTop_coe_real_le_coe ?_) hMv
      have h1 : ρ ≤ 1 / ((p : ℝ) - 1) := by linarith
      have h2 : ((p : ℝ) - 1) * (1 / ((p : ℝ) - 1)) = 1 := by field_simp
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (p : ℝ) - 2) (by linarith : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) - ρ)]
    have hxneg : 0 ≤ v (-x) := by rwa [v.map_neg]
    have hkey : c1 * x - (b0 + -x) ^ p = (a - b0 ^ p) - M / l ^ p - ((-x) ^ p + x ^ p) -
        ((b0 + -x) ^ p - b0 ^ p - (-x) ^ p) := by
      rw [hexp]; ring
    have hkv : (m0 : WithTop ℝ) ≤ v (c1 * x - (b0 + -x) ^ p) := by
      rw [hkey]
      refine le_addValuation_sub v (le_addValuation_sub v (le_addValuation_sub v
        (le_trans (withTop_coe_real_le_coe hm0δ) hb0) hMm) ?_) ?_
      · exact le_trans hm0leOne (one_le_addValuation_frobenius_neg_add v p hvp hx0)
      · exact le_trans hm0leOne (one_le_addValuation_frobenius_add_sub v p hvp hb00 hxneg)
    set z := (b0 + -x) / c' with hz
    have hzp : x - z ^ p = (c1 * x - (b0 + -x) ^ p) / c1 := by
      rw [hz, div_pow, hc'p]; field_simp
    have hzb : ((θ1 : ℝ) : WithTop ℝ) ≤ v (x - z ^ p) := by
      rw [hzp]; exact coe_sub_le_addValuation_div v hkv hc1v
    have hzE : z ∈ E := E.div_mem (E.add_mem (hKE b0 hb0K) (E.neg_mem hxE)) hc'E
    have hz0 : 0 ≤ v z := by
      apply nonneg_of_pow v hp0
      have e : z ^ p = x - (x - z ^ p) := by ring
      rw [e]
      exact le_addValuation_sub v hx0 (le_trans (by exact_mod_cast hθ1pos.le) hzb)
    exact ⟨z, hzE, hz0, hzb⟩
  intro ℓ hℓ hℓv
  have hℓE : ℓ ∈ E := by rw [hadjYy]; exact hℓ
  obtain ⟨G, hGc, hG⟩ := hint2 ℓ hℓE hℓv
  have hGS : ∀ i, algebraMap K N (G.coeff i) ∈ S := by
    intro i
    refine ⟨hGc i, ?_⟩
    obtain ⟨b, hbK, hb0, hb⟩ := hPow (algebraMap K N (G.coeff i)) (G.coeff i).2 (hGc i)
    exact ⟨b, hKE b hbK, hb0, le_trans (withTop_coe_real_le_coe (by linarith)) hb⟩
  have hmemS : c1 * ℓ ∈ S := by rw [hG]; exact aeval_mem_subring_of_coeff_mem K S G x hGS hxS
  obtain ⟨_, t, htR, ht0, ht⟩ := hmemS
  have htE : t ∈ E := htR
  have hbound : (((m0 - 2 * κ) : ℝ) : WithTop ℝ) ≤ v (ℓ - (t / c') ^ p) := by
    have e : ℓ - (t / c') ^ p = (c1 * ℓ - t ^ p) / c1 := by
      rw [div_pow, hc'p]; field_simp
    rw [e]
    have := coe_sub_le_addValuation_div v ht hc1v
    convert this using 2
    rw [hθ1]; ring
  refine ⟨t / c', ?_, ?_, hbound⟩
  · have : t / c' ∈ E := E.div_mem htE hc'E
    rw [hadjYy] at this; exact this
  · apply nonneg_of_pow v hp0
    have e : (t / c') ^ p = ℓ - (ℓ - (t / c') ^ p) := by ring
    rw [e]
    exact le_addValuation_sub v hℓv (le_trans (by exact_mod_cast (by linarith : (0 : ℝ) ≤ m0 - 2 * κ)) hbound)

theorem almostPurity_kummer_step_holds : almostPurityKummerStep := by
  intro N _ _ p hp v C K _ _ y hC hCK hv hy hyK hP
  obtain ⟨hKval, δ, hδ, hPow⟩ := hP
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hP1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set m0 := min δ (1 / ((p : ℝ) - 1)) with hm0
  have hyp445 : 0 < m0 := lt_min hδ (by positivity)
  have hvg := exists_val_eq_of_finite_galois v C K hC.1 hKval hv
  have hpick : ∀ B : ℝ, 0 < B → ∃ ε' : ℚ, 0 < ε' ∧ ((p : ℝ) - 1) * ε' < B ∧
      4 * (((p : ℝ) - 1) * ε') < m0 := by
    intro B hB
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn
      (show (0 : ℝ) < min (B / ((p : ℝ) - 1)) (m0 / (4 * ((p : ℝ) - 1))) by positivity)
    refine ⟨q, by exact_mod_cast hq0, ?_, ?_⟩
    · have h := lt_of_lt_of_le hq (min_le_left _ _)
      rw [lt_div_iff₀ hP1] at h; linarith
    · have h := lt_of_lt_of_le hq (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h; linarith
  constructor
  · refine ⟨fun z _ hz => hvg z hz, ?_⟩
    obtain ⟨ε', h0, _, h2⟩ := hpick 1 one_pos
    exact ⟨m0 - 2 * (((p : ℝ) - 1) * ε'), by linarith,
      (radicalExt_exists_integral_generator p v C K y hC hCK hv hy hyK hKval δ hδ hPow ε' h0 h2).2⟩
  · intro ε hε
    obtain ⟨ε', h0, h1, h2⟩ := hpick ε hε
    obtain ⟨x, c, hcC, hcv, hx0, hadj, hcoef, u, hu, hder⟩ :=
      (radicalExt_exists_integral_generator p v C K y hC hCK hv hy hyK hKval δ hδ hPow ε' h0 h2).1
    exact ⟨x, c, hcC, by rw [hcv]; exact WithTop.coe_lt_coe.mpr h1, hx0, hadj, hcoef, u, hu, hder⟩

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
