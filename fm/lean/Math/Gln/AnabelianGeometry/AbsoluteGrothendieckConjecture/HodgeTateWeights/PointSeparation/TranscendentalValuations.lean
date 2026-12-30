import Mathlib

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
open Polynomial
noncomputable section

theorem exists_valuationSubring_eval_eq_zero_iff {k K : Type} [Field k] [Field K] [Algebra k K] (θ : K) (hθ : Transcendental k θ) (t : k) :
    ∃ V : ValuationSubring K, ∀ q : k[X], aeval θ q ∈ V ∧ (q.eval t = 0 ↔ V.valuation (aeval θ q) < 1) := by
  classical
  let ψ : k[X] →+* K := (aeval θ : k[X] →ₐ[k] K).toRingHom
  have hinj : Function.Injective ψ := transcendental_iff_injective.mp hθ
  let A : Subring K := ψ.range
  let e : k[X] ≃+* A := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  let ft : k[X] →+* k := evalRingHom t
  let P0 : Ideal A := Ideal.comap e.symm.toRingHom (RingHom.ker ft)
  have : (RingHom.ker ft).IsPrime := RingHom.ker_isPrime ft
  have : P0.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨hle, hloc⟩ := (LocalSubring.ofPrime A P0).exists_le_valuationSubring.choose_spec
  refine ⟨(LocalSubring.ofPrime A P0).exists_le_valuationSubring.choose, fun q => ?_⟩
  set V := (LocalSubring.ofPrime A P0).exists_le_valuationSubring.choose
  have hA : ψ q ∈ A := ⟨q, rfl⟩
  have hV : ψ q ∈ V := hle (LocalSubring.le_ofPrime A P0 hA)
  refine ⟨hV, ?_⟩
  have hP : (⟨ψ q, hA⟩ : A) ∈ P0 ↔ ft q = 0 := by
    have : e.symm ⟨ψ q, hA⟩ = q := e.symm_apply_apply q
    show ft (e.symm ⟨ψ q, hA⟩) = 0 ↔ _
    rw [this]
  let b : (LocalSubring.ofPrime A P0).toSubring := algebraMap A _ ⟨ψ q, hA⟩
  constructor
  · intro h0
    have hm : b ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P0 _).mpr (hP.mpr h0)
    have hnu : ¬ IsUnit (Subring.inclusion hle b) := fun hu => hm (isUnit_of_map_unit _ _ hu)
    have h1 : ¬ V.valuation (ψ q) = 1 := fun h => hnu ((V.valuation_eq_one_iff ⟨ψ q, hV⟩).mpr h)
    exact lt_of_le_of_ne (V.valuation_le_one ⟨ψ q, hV⟩) h1
  · intro hlt
    by_contra h0
    have hu : IsUnit b := IsLocalization.map_units _ (⟨⟨ψ q, hA⟩, fun h => h0 (hP.mp h)⟩ : P0.primeCompl)
    have h1 : V.valuation (aeval θ q) = 1 :=
      (V.valuation_eq_one_iff ⟨ψ q, hV⟩).mp (hu.map (Subring.inclusion hle))
    rw [h1] at hlt
    exact lt_irrefl _ hlt

variable {K : Type} [Field K] (O : ValuationSubring K)

theorem valuation_aeval_le_of_coeff_le {L : Type} [Field L] [Algebra L K] {δ : K} (hδ : δ ∈ O) (f : L[X]) (B : O.ValueGroup)
    (hB : ∀ n, O.valuation (algebraMap L K (f.coeff n)) ≤ B) : O.valuation (aeval δ f) ≤ B := by
  rw [aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro n _
  rw [Algebra.smul_def, map_mul, map_pow]
  calc _ ≤ B * 1 := mul_le_mul' (hB n) (pow_le_one' ((O.valuation_le_one_iff δ).mpr hδ) n)
    _ = B := mul_one B

theorem eq_zero_of_isAlgebraic_of_valuation_le_pow (L : Subfield K) (γ : O.ValueGroup) (hγ0 : γ ≠ 0) (hγ1 : γ < 1)
    (hL : ∀ c ∈ L, c ≠ 0 → ∃ m e : ℕ, O.valuation c = γ ^ m * γ⁻¹ ^ e)
    {δ : K} (hδ : IsAlgebraic L δ) (hO : δ ∈ O) (hsm : ∀ n : ℕ, O.valuation δ ≤ γ ^ n) : δ = 0 := by
  by_contra h0
  have hi : IsIntegral L δ := hδ.isIntegral
  set f := minpoly L δ with hfdef
  have hf0 : f.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hi h0
  have hpos : (0 : O.ValueGroup) < γ := zero_lt_iff.mpr hγ0
  have hinv : 1 ≤ γ⁻¹ := (one_le_inv₀ hpos).mpr hγ1.le
  have hb : ∀ n, ∃ E : ℕ, O.valuation (algebraMap L K (f.coeff n)) ≤ γ⁻¹ ^ E := by
    intro n
    by_cases hc : f.coeff n = 0
    · exact ⟨0, by rw [hc, map_zero, map_zero]; exact zero_le'⟩
    have hc' : ((f.coeff n : L) : K) ≠ 0 := by simpa using hc
    obtain ⟨m, e, he⟩ := hL _ (f.coeff n).2 hc'
    refine ⟨e, ?_⟩
    rw [show algebraMap L K (f.coeff n) = ((f.coeff n : L) : K) from rfl, he]
    calc γ ^ m * γ⁻¹ ^ e ≤ 1 * γ⁻¹ ^ e := mul_le_mul' (pow_le_one' hγ1.le m) le_rfl
      _ = _ := one_mul _
  choose E hE using hb
  set E0 := (Finset.range (f.natDegree + 1)).sup E
  have hB : ∀ n, O.valuation (algebraMap L K (f.divX.coeff n)) ≤ γ⁻¹ ^ E0 := by
    intro n
    rw [coeff_divX]
    by_cases hn : n + 1 ≤ f.natDegree
    · exact le_trans (hE (n + 1))
        (pow_le_pow_right₀ hinv (Finset.le_sup (f := E) (Finset.mem_range.mpr (by omega))))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero]; exact zero_le'
  have hrel : aeval δ f.divX * δ + algebraMap L K (f.coeff 0) = 0 := by
    have h := minpoly.aeval L δ
    rw [← hfdef, ← divX_mul_X_add f, map_add, map_mul, aeval_X, aeval_C] at h
    exact h
  have hc0 : algebraMap L K (f.coeff 0) = -(aeval δ f.divX * δ) := eq_neg_of_add_eq_zero_right hrel
  have hc0' : ((f.coeff 0 : L) : K) ≠ 0 := by simpa using hf0
  obtain ⟨m, e, he⟩ := hL _ (f.coeff 0).2 hc0'
  have hlow : γ ^ m ≤ O.valuation (algebraMap L K (f.coeff 0)) := by
    rw [show algebraMap L K (f.coeff 0) = ((f.coeff 0 : L) : K) from rfl, he]
    calc γ ^ m = γ ^ m * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul' le_rfl (one_le_pow₀ hinv)
  have hup : O.valuation (algebraMap L K (f.coeff 0)) ≤ γ⁻¹ ^ E0 * γ ^ (E0 + (m + 1)) := by
    rw [hc0, Valuation.map_neg, map_mul]
    exact mul_le_mul' (valuation_aeval_le_of_coeff_le O hO _ _ hB) (hsm _)
  have hsimp : γ⁻¹ ^ E0 * γ ^ (E0 + (m + 1)) = γ ^ m * γ := by
    rw [pow_add, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hγ0), one_mul, pow_succ]
  have h3 : γ ^ m ≤ γ ^ m * γ := by rw [← hsimp]; exact le_trans hlow hup
  have h4 : (γ ^ m)⁻¹ * γ ^ m ≤ (γ ^ m)⁻¹ * (γ ^ m * γ) := mul_le_mul' le_rfl h3
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hγ0), one_mul] at h4
  exact absurd h4 (not_le.mpr hγ1)

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
