import Gln.Functoriality.SmallRank.NumberFields.Landherr.UnimodularBinaryForms
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs

open scoped NumberField TensorProduct ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial UnitaryTraceComparison.LandherrPencil
set_option linter.unusedSectionVars false
namespace UnitaryBaseChange.LandherrOddDegree

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem thetaU (w : Pl E) (hu : conjPlace E w = w → ∃ b : 𝓞 E, w.valuation E (star (b : E) - b) = 1) :
    ∃ θ : E, w.valuation E θ ≤ 1 ∧
    w.valuation E (star θ) ≤ 1 ∧ w.valuation E (star θ - θ) = 1 ∧
    (conjPlace E w ≠ w → w.valuation E θ < 1) := by
  by_cases hw : conjPlace E w = w
  · obtain ⟨b, hb⟩ := hu hw
    exact ⟨b, w.valuation_le_one b, by rw [v_star, hw]; exact w.valuation_le_one b, hb,
      fun h => (h hw).elim⟩
  · obtain ⟨t, h1, h2⟩ : ∃ t ∈ w.asIdeal, t ∉ (conjPlace E w).asIdeal := by
      by_contra! h
      exact hw (HeightOneSpectrum.ext (w.isMaximal.eq_of_le (conjPlace E w).isPrime.ne_top h).symm)
    have a : w.valuation E (t : E) < 1 := (w.valuation_lt_one_iff_mem t).2 h1
    have b : w.valuation E (star (t : E)) = 1 := by
      rw [v_star]
      exact le_antisymm ((conjPlace E w).valuation_le_one t)
        (not_lt.1 fun h => h2 (((conjPlace E w).valuation_lt_one_iff_mem t).1 h))
    exact ⟨t, a.le, b.le, by rw [Valuation.map_sub_eq_of_lt_left _ (b ▸ a), b], fun _ => a⟩

variable {M : Type} [Field M] [NumberField M] [StarRing M]

theorem hasseU [Algebra E M] [StarModule E M] (unr : UnitaryLift.Unr E)
    {a : M} (ha : star a = a) (h0 : a ≠ 0) (hpos : ∀ φ : M →+* ℂ, 0 < φ a)
    (hval : ∀ (w : Pl E) (V : Valuation M ℤᵐ⁰) (e : ℕ), e ≠ 0 → conjPlace E w = w →
      (∀ x, V (algebraMap E M x) = w.valuation E x ^ e) → ∃ β : M, V a = V (β * star β)) :
    ∃ y : M, a = star y * y := by
  have hs : ∀ x, algebraMap E M (star x) = star (algebraMap E M x) := algebraMap_star_comm
  obtain ⟨δ, hδ⟩ : ∃ δ : M, star δ - δ ≠ 0 := by
    by_contra! h
    refine IsCMField.complexConj_ne_one E (AlgEquiv.ext fun e => (algebraMap E M).injective ?_)
    exact (hs e).trans (sub_eq_zero.1 (h _))
  obtain ⟨e, -, -⟩ := bas hδ
  have : Algebra.IsQuadraticExtension (fx M) M := ⟨by simpa using Module.finrank_eq_card_basis e⟩
  have : NumberField (fx M) := inferInstance
  refine (ClassFieldsTheory.hasseNorm (fx M) M inferInstance ⟨a, ha⟩ (fun h => h0 (congrArg Subtype.val h))
    (fun u => ?_) fun φ => ?_).elim fun y hy => ?_
  rotate_right
  · rw [(norm_represented_by_binaryForm hδ y).2] at hy
    exact ⟨y, by rw [mul_comm]; exact (congrArg Subtype.val hy).symm⟩
  · have := u.isMaximal
    obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) u.asIdeal
    let U : Pl M := ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot P⟩
    obtain ⟨e₁, n₁, k₁⟩ := under (fx M) u U hl
    obtain ⟨e₂, n₂, k₂⟩ := under E (U.under (𝓞 E)) U ⟨rfl⟩
    set w := U.under (𝓞 E)
    set V := U.valuation M
    obtain ⟨t, t1, t2, t3, t4⟩ := thetaU w (unr w)
    set θ := algebraMap E M t with hθ
    have a1 : V θ ≤ 1 := by rw [k₂]; exact pow_le_one' t1 _
    have a2 : V (star θ) ≤ 1 := by rw [← hs, k₂]; exact pow_le_one' t2 _
    have a3 : V (star θ - θ) = 1 := by rw [← hs, ← map_sub, k₂, t3, one_pow]
    have a4 : star θ - θ ≠ 0 := fun h => by simp [h] at a3
    have le : ∀ x : fx M, V x ≤ 1 → Valued.v (algebraMap _ (Ew (fx M) u) x) ≤ 1 := fun x h => by
      rw [v_alg, ← pow_le_one_iff n₁, ← k₁]; exact h
    have eq : ∀ x : fx M, V x = 1 → Valued.v (algebraMap _ (Ew (fx M) u) x) = 1 := fun x h => by
      rw [v_alg, ← pow_eq_one_iff_of_nonneg zero_le n₁, ← k₁]; exact h
    have hD := eq (tr θ ^ 2 - 4 * nm θ) (by
      rw [show ((tr θ ^ 2 - 4 * nm θ : fx M) : M) = (star θ - θ) ^ 2 by
        change (θ + star θ) ^ 2 - 4 * (θ * star θ) = _; ring, map_pow, a3, one_pow])
    rw [map_sub, map_pow, map_mul, map_ofNat] at hD
    have hcv := Valued.continuous_valuation_of_surjective (u.valuedAdicCompletion_surjective (fx M))
    suffices h : ∃ x y : Ew (fx M) u, x ^ 2 + algebraMap _ _ (tr θ) * x * y + algebraMap _ _ (nm θ) * y ^ 2 =
        algebraMap (fx M) _ ⟨a, ha⟩ by
      obtain ⟨x, y, h⟩ := h
      exact h ▸ exists_norm_tensor_eq_binaryForm a4 _ x y
    by_cases hw : conjPlace E w = w
    · obtain ⟨β, hβ⟩ := hval w V e₂ n₂ hw k₂
      have b0 : V (β * star β) ≠ 0 := by rw [← hβ]; simpa using h0
      have b1 : nm β ≠ 0 := fun h => b0 (by rw [show β * star β = 0 from congrArg Subtype.val h, map_zero])
      obtain ⟨x, y, h⟩ := unit_form (int_cpt u) hcv
        (Nat.finite_of_card_ne_zero ((card_res u).trans_ne (Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot)))
        (le (tr θ) (Valuation.map_add_le _ a1 a2)) (le (nm θ) (by
          change V (_ * _) ≤ 1; rw [map_mul]; exact mul_le_one' a1 a2)) hD
        (eq (⟨a, ha⟩ / nm β) (by change V (a / (β * star β)) = 1; rw [map_div₀, hβ, div_self b0]))
      obtain ⟨x', y', h'⟩ := (norm_represented_by_binaryForm a4 β).1
      have h'' := congrArg (algebraMap _ (Ew (fx M) u)) h'
      simp only [map_add, map_mul, map_pow] at h''
      rw [← div_mul_cancel₀ (⟨a, ha⟩ : fx M) b1, map_mul, ← h, ← h'']
      generalize algebraMap _ (Ew (fx M) u) x' = x'
      generalize algebraMap _ (Ew (fx M) u) y' = y'
      exact ⟨x * x' - algebraMap _ _ (nm θ) * y * y', x * y' + y * x' + algebraMap _ _ (tr θ) * y * y', by ring⟩
    · refine split_form (int_cpt u) hcv ?_ hD
      rw [v_alg, ← pow_lt_one_iff n₁, ← k₁]
      change V (_ * _) < 1
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (by rw [k₂]; exact pow_lt_one' (t4 hw) n₂) a2
  · let _ := φ.toAlgebra
    let _ := (Complex.ofRealHom.comp φ).toAlgebra
    let χ : M →ₐ[fx M] ℂ := IsAlgClosed.lift
    have h := hpos χ
    have e : (χ : M →+* ℂ) a = (φ ⟨a, ha⟩ : ℂ) := χ.commutes ⟨a, ha⟩
    rw [e, Complex.zero_lt_real] at h
    obtain ⟨z, hz⟩ := exists_norm_tensor_eq_binaryForm hδ ℝ √(φ ⟨a, ha⟩) 0
    exact ⟨z, by rw [hz]; simp [Real.sq_sqrt h.le]⟩

end UnitaryBaseChange.LandherrOddDegree
