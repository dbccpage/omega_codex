import Gln.Functoriality.SmallRank.NumberFields.Landherr.UnimodularBinaryForms
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.CyclicAlgebra
import Gln.Functoriality.SmallRank.NumberFields.Landherr.ReducedCharacteristicPolynomial
section
open scoped NumberField TensorProduct ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup UnitaryTraceComparison.LandherrPencil
set_option linter.unusedSectionVars false
namespace UnitaryBaseChange.Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem theta' (hU : UnitaryLift.Unr E) (w : Pl E) : ∃ θ : E, w.valuation E θ ≤ 1 ∧
    w.valuation E (star θ) ≤ 1 ∧ w.valuation E (star θ - θ) = 1 ∧
    (conjPlace E w ≠ w → w.valuation E θ < 1) := by
  by_cases hw : conjPlace E w = w
  · obtain ⟨b, hb⟩ := hU w hw
    refine ⟨b, w.valuation_le_one b, by rw [v_star, hw]; exact w.valuation_le_one b, hb, fun h => (h hw).elim⟩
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

theorem hasse2' [Algebra E M] [StarModule E M] (hU : UnitaryLift.Unr E)
    {a : M} (ha : star a = a) (h0 : a ≠ 0) (hpos : ∀ χ : M →+* ℂ, (∀ x : fx M, (χ x).im = 0) → 0 < χ a)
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
    obtain ⟨t, t1, t2, t3, t4⟩ := theta' hU w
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
    have h := hpos χ fun x => by
      have : (χ : M →+* ℂ) x = (φ x : ℂ) := χ.commutes x
      rw [this, Complex.ofReal_im]
    have e : (χ : M →+* ℂ) a = (φ ⟨a, ha⟩ : ℂ) := χ.commutes ⟨a, ha⟩
    rw [e, Complex.zero_lt_real] at h
    obtain ⟨z, hz⟩ := exists_norm_tensor_eq_binaryForm hδ ℝ √(φ ⟨a, ha⟩) 0
    exact ⟨z, by rw [hz]; simp [Real.sq_sqrt h.le]⟩

end UnitaryBaseChange.Sf
end
section
open scoped NumberField TensorProduct Matrix ComplexConjugate
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}

def skolemNoetherEndo (ι : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E) : Matrix (Fin N) (Fin N) E →ₐ[E] Matrix (Fin N) (Fin N) E where
  toFun X := ι (star (ι.symm (X.map (starRingEnd E))ᵀ))
  map_one' := by simp
  map_mul' X Y := by
    show ι (star (ι.symm ((X * Y).map (starRingEnd E))ᵀ)) = ι (star (ι.symm (X.map (starRingEnd E))ᵀ)) * ι (star (ι.symm (Y.map (starRingEnd E))ᵀ))
    rw [Matrix.map_mul, Matrix.transpose_mul, map_mul, star_mul, map_mul]
  map_zero' := by simp
  map_add' X Y := by simp [Matrix.transpose_add, Matrix.map_add]
  commutes' c := by
    have e : ((algebraMap E (Matrix (Fin N) (Fin N) E) c).map (starRingEnd E))ᵀ =
        algebraMap E (Matrix (Fin N) (Fin N) E) (star c) := by
      ext a b
      rw [Matrix.transpose_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
      by_cases h : a = b
      · subst h; simp; rfl
      · simp [h, Ne.symm h]
    simp only [e, AlgEquiv.commutes]
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, star_star, ← Algebra.algebraMap_eq_smul_one,
      AlgEquiv.commutes]

theorem exists_star_eq_conj_conjTranspose (hN : 0 < N) (ι : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E) :
    ∃ g : (Matrix (Fin N) (Fin N) E)ˣ, ∀ X, ι (star (ι.symm X)) = g.val * (X.map (starRingEnd E))ᵀ * g⁻¹.val := by
  obtain ⟨g, hg⟩ := SimpleTraceFormula.BrauerLocalSplitting.sn hN (skolemNoetherEndo ι)
  refine ⟨g, fun X => ?_⟩
  set A := (X.map (starRingEnd E))ᵀ
  have e : (A.map (starRingEnd E))ᵀ = X := by ext a b; simp [A]
  have h1 : skolemNoetherEndo ι A = ι (star (ι.symm X)) := by
    show ι (star (ι.symm (A.map (starRingEnd E))ᵀ)) = _; rw [e]
  have h2 := hg A
  rw [show A.map (algebraMap E E) = A by ext; simp, h1] at h2
  calc ι (star (ι.symm X)) = ι (star (ι.symm X)) * g.val * g⁻¹.val := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = g.val * A * g⁻¹.val := by rw [h2]

theorem hermitianSign_arc (hN : 0 < N) (ι : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E) (A : Arc (E := E) 𝔅 N) (i : A.I) :
    ∃ G : (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ b, A.ψ i b = G.val * (ι b).map (A.φ i) * G⁻¹.val := by
  let _ := (A.φ i).toAlgebra
  let f : Matrix (Fin N) (Fin N) E →ₐ[E] Matrix (Fin N) (Fin N) ℂ :=
    { (A.ψ i).comp (ι.symm : Matrix (Fin N) (Fin N) E →+* 𝔅) with
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
        rw [show ((ι.symm : Matrix (Fin N) (Fin N) E →+* 𝔅) (algebraMap E _ c)) = algebraMap E 𝔅 c from
          ι.symm.commutes c, A.scal]
        rfl }
  obtain ⟨G, hG⟩ := SimpleTraceFormula.BrauerLocalSplitting.sn hN f
  refine ⟨G, fun b => ?_⟩
  have h2 := hG (ι b)
  have h3 : f (ι b) = A.ψ i b := by
    show A.ψ i (ι.symm (ι b)) = _; rw [AlgEquiv.symm_apply_apply]
  rw [h3] at h2
  have h4 : (ι b).map (algebraMap E ℂ) = (ι b).map (A.φ i) := rfl
  rw [h4] at h2
  calc A.ψ i b = A.ψ i b * G.val * G⁻¹.val := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [← h2]

end UnitaryBaseChange.Sf
end
end
section
open scoped NumberField
open NumberField IsDedekindDomain AutomorphyLiftingStatement UnitaryTraceComparison.LandherrPencil
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem ex_theta : ∃ θ : 𝓞 E, star (θ : E) ≠ θ := by
  obtain ⟨δ, hδ⟩ : ∃ δ : E, star δ ≠ δ := by
    by_contra! h
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext fun e => h e)
  obtain ⟨y, y0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2
    (Algebra.IsAlgebraic.isAlgebraic δ)).exists_integral_multiple
  refine ⟨⟨_, hy⟩, fun h => hδ ?_⟩
  have hy' : (algebraMap ℤ E y) ≠ 0 := by simpa using y0
  have hs : star (algebraMap ℤ E y) = algebraMap ℤ E y := by simp
  have h' : star (algebraMap ℤ E y * δ) = algebraMap ℤ E y * δ := by
    have := h
    simp only [zsmul_eq_mul] at this
    simpa using this
  rw [star_mul', hs] at h'
  exact mul_left_cancel₀ hy' h'

theorem star_int (x : 𝓞 E) : IsIntegral ℤ (star (x : E)) :=
  ((IsCMField.ringOfIntegersComplexConj E) x).2

theorem ex_z (S : Finset (Pl E)) : ∃ z : 𝓞 E, (∀ w ∈ S, w.valuation E (z : E) = 1) ∧
    (∀ w, conjPlace E w = w → w.valuation E (z : E) = 1) ∧ ∀ φ : E →+* ℂ, 1 < ‖φ z‖ := by
  classical
  obtain ⟨θ, hθ⟩ := ex_theta (E := E)
  let Δ : 𝓞 E := θ - ⟨_, star_int θ⟩
  have hΔ : (Δ : E) ≠ 0 := by
    change (θ : E) - star (θ : E) ≠ 0; exact sub_ne_zero.2 (Ne.symm hθ)
  have hΔ' : Δ ≠ 0 := fun h => hΔ (by rw [h]; rfl)
  let c : ℕ := Ideal.absNorm (Ideal.span {Δ}) * ∏ w ∈ S, Ideal.absNorm w.asIdeal
  have c0 : c ≠ 0 := mul_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 (by simpa using hΔ'))
    (Finset.prod_ne_zero_iff.2 fun w _ => Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  have hcΔ : (c : 𝓞 E) ∈ Ideal.span {Δ} := by
    rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have hcS : ∀ w ∈ S, (c : 𝓞 E) ∈ w.asIdeal := fun w hw => by
    rw [Nat.cast_mul, Nat.cast_prod, ← Finset.mul_prod_erase S _ hw]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _))
  have θ0 : ∀ φ : E →+* ℂ, 0 < ‖φ θ‖ := fun φ => norm_pos_iff.2 ((map_ne_zero φ).2 fun h =>
    hθ (by rw [h, star_zero]))
  obtain ⟨k, hk⟩ := (Filter.eventually_all.2 fun φ : E →+* ℂ =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero c0))
      (θ0 φ))).eventually_gt_atTop (2 : ℝ)).exists
  let m : ℕ := c * k
  have vn : ∀ (w : Pl E) (n : ℕ), w.valuation E (n : E) ≤ 1 := fun w n => by
    simpa using w.valuation_le_one (K := E) (n : 𝓞 E)
  have vmem : ∀ (w : Pl E) (n : ℕ), w.valuation E (n : E) < 1 ↔ (n : 𝓞 E) ∈ w.asIdeal := fun w n => by
    simpa using w.valuation_lt_one_iff_mem (K := E) (n : 𝓞 E)
  have e0 : ((1 + (m : 𝓞 E) * θ : 𝓞 E) : E) = 1 + (m : E) * θ := by push_cast; rfl
  have hz1 : ∀ w : Pl E, w.valuation E (m : E) < 1 → w.valuation E (1 + (m : E) * θ) = 1 := fun w h =>
    Valuation.map_one_add_of_lt _ (by rw [map_mul]; exact mul_lt_one_of_lt_of_le h (w.valuation_le_one θ))
  have hcm : ∀ w : Pl E, w.valuation E (c : E) < 1 → w.valuation E (m : E) < 1 := fun w h => by
    rw [show (m : E) = (c : E) * (k : E) by push_cast [m]; ring, map_mul]
    exact mul_lt_one_of_lt_of_le h (vn w k)
  refine ⟨1 + (m : 𝓞 E) * θ, fun w hw => ?_, fun w hw => ?_, fun φ => ?_⟩
  · rw [e0]; exact hz1 w (hcm w ((vmem w c).2 (hcS w hw)))
  · rw [e0]
    by_contra hne
    have hlt : w.valuation E (1 + (m : E) * θ) < 1 := lt_of_le_of_ne
      (by rw [← e0]; exact w.valuation_le_one _) hne
    have hs : w.valuation E (star (1 + (m : E) * θ)) < 1 := by rw [v_star, hw]; exact hlt
    have e : (1 + (m : E) * θ) - star (1 + (m : E) * θ) = (m : E) * Δ := by
      simp only [Δ]; push_cast
      rw [star_add, star_mul', star_one, star_natCast]
      rw [show ((θ - ⟨star (θ : E), star_int θ⟩ : 𝓞 E) : E) = (θ : E) - star (θ : E) from rfl]; ring
    have h1 : w.valuation E ((m : E) * Δ) < 1 := by rw [← e]; exact Valuation.map_sub_lt _ hlt hs
    have hm : w.valuation E (m : E) < 1 := by
      rcases lt_or_eq_of_le (vn w m) with h2 | h2
      · exact h2
      · rw [map_mul, h2, one_mul] at h1
        have hΔP : Δ ∈ w.asIdeal := (w.valuation_lt_one_iff_mem _).1 h1
        exact hcm w ((vmem w c).2 ((Ideal.span_singleton_le_iff_mem _).2 hΔP hcΔ))
    exact hne (hz1 w hm)
  · rw [e0, map_add, map_one, map_mul, map_natCast]
    have h2 := hk φ
    have h3 : ‖(m : ℂ) * φ θ‖ = (k : ℝ) * ((c : ℝ) * ‖φ θ‖) := by
      rw [norm_mul, Complex.norm_natCast]; push_cast [m]; ring
    have h4 := norm_sub_norm_le ((m : ℂ) * φ θ) (-(1 : ℂ))
    rw [sub_neg_eq_add, norm_neg, norm_one, add_comm] at h4
    linarith

end UnitaryBaseChange.Sf
end
end
section
open scoped NumberField ComplexConjugate
open NumberField IsDedekindDomain AutomorphyLiftingStatement UnitaryTraceComparison.LandherrPencil NumberField.mixedEmbedding
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem cov_mixed : ∃ R : ℝ, ∀ t : mixedSpace E, ∃ β : 𝓞 E, ‖t - mixedEmbedding E β‖ ≤ R := by
  classical
  let b := latticeBasis E
  refine ⟨∑ j, ‖b j‖, fun t => ?_⟩
  let r := b.repr t
  refine ⟨∑ j, (⌊r j⌋ : ℤ) • RingOfIntegers.basis E j, ?_⟩
  have e1 : t = ∑ j, r j • b j := (b.sum_repr t).symm
  have e2 : mixedEmbedding E ((∑ j, (⌊r j⌋ : ℤ) • RingOfIntegers.basis E j : 𝓞 E) : E) =
      ∑ j, ((⌊r j⌋ : ℤ) : ℝ) • b j := by
    simp only [b, latticeBasis_apply, integralBasis_apply, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  rw [e2, e1, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_smul, _root_.norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Int.floor_le (r j), Int.lt_floor_add_one (r j)]

theorem isComplex_all (w : InfinitePlace E) : w.IsComplex :=
  (IsCMField.to_isTotallyComplex (K := E)).isComplex w

theorem cov_emb {I : Type} (φ : I → (E →+* ℂ)) (hinj : Function.Injective fun i => InfinitePlace.mk (φ i)) :
    ∃ R : ℝ, ∀ t : I → ℂ, ∃ β : 𝓞 E, ∀ i, ‖φ i β - t i‖ ≤ R := by
  classical
  obtain ⟨R, hR⟩ := cov_mixed (E := E)
  refine ⟨R, fun t => ?_⟩
  let t' : mixedSpace E := (fun _ => 0, fun w => if h : ∃ i, InfinitePlace.mk (φ i) = w.1 then
    (if w.1.embedding = φ h.choose then t h.choose else conj (t h.choose)) else 0)
  obtain ⟨β, hβ⟩ := hR t'
  refine ⟨β, fun i => ?_⟩
  let w : {w : InfinitePlace E // w.IsComplex} := ⟨InfinitePlace.mk (φ i), isComplex_all _⟩
  have h : ∃ i', InfinitePlace.mk (φ i') = w.1 := ⟨i, rfl⟩
  have hc : h.choose = i := hinj h.choose_spec
  have hle : ‖(mixedEmbedding E (β : E)).2 w - t'.2 w‖ ≤ R := by
    refine le_trans ?_ hβ
    rw [norm_sub_rev]
    exact (norm_le_pi_norm (t' - mixedEmbedding E (β : E)).2 w).trans (norm_snd_le _)
  rw [mixedEmbedding_apply_isComplex] at hle
  simp only [t', dif_pos h, hc] at hle
  split_ifs at hle with he
  · rwa [he] at hle
  · rcases InfinitePlace.embedding_mk_eq (φ i) with e | e
    · exact (he e).elim
    · rw [e] at hle
      rwa [show ComplexEmbedding.conjugate (φ i) (β : E) - conj (t i) = conj (φ i β - t i) by
        simp [ComplexEmbedding.conjugate_coe_eq], Complex.norm_conj] at hle

theorem norm_le_one_iff_valuation_le_one₄ {w : Pl E} (x : DefiniteUnitaryGroup.Ew E w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem norm_lt_one_iff_valued_lt_one {w : Pl E} (x : DefiniteUnitaryGroup.Ew E w) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff

theorem sa_add {I : Type} [Fintype I] (φ : I → (E →+* ℂ)) (hinj : Function.Injective fun i => InfinitePlace.mk (φ i))
    (z : 𝓞 E) (hz : ∀ i, 1 < ‖φ i z‖) (T : Finset (Pl E)) (hzT : ∀ w ∈ T, w.valuation E (z : E) = 1)
    (hzs : ∀ w, conjPlace E w = w → w.valuation E (z : E) = 1) (a : (w : Pl E) → DefiniteUnitaryGroup.Ew E w) (c : I → ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α : E, (∀ w ∈ T, ‖algebraMap E (DefiniteUnitaryGroup.Ew E w) α - a w‖ ≤ ε) ∧ (∀ i, ‖φ i α - c i‖ ≤ ε) ∧
      ∀ w, conjPlace E w = w → w ∉ T → w.valuation E α ≤ 1 := by
  classical
  obtain ⟨q, hq1, hq2⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (F := E) (fun w => if w ∈ T then a w else 0)
    (Filter.eventually_cofinite.2 (T.finite_toSet.subset fun w hw => by
      by_contra h; exact hw (show ‖(if w ∈ T then a w else 0 : DefiniteUnitaryGroup.Ew E w)‖ ≤ 1 by rw [if_neg (mt Finset.mem_coe.2 h), norm_zero]; exact zero_le_one))) T (half_pos hε)
  have hqi : ∀ w ∉ T, ‖algebraMap E (DefiniteUnitaryGroup.Ew E w) q‖ ≤ 1 := fun w hw => by
    have := hq2 w hw
    rwa [if_neg hw, zero_sub, norm_neg] at this
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ w ∈ T, (SymplecticTransfer.qv w)⁻¹ ^ e ≤ ε / 2 := by
    have := fun w : Pl E => (tendsto_pow_atTop_nhds_zero_of_lt_one (SymplecticTransfer.inv_residueCard_pos₂ w).le
      (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))).eventually (ge_mem_nhds (half_pos hε))
    exact ((Filter.eventually_all_finset T).2 fun w _ => this w).exists
  let m : ℕ := ∏ w ∈ T, Ideal.absNorm w.asIdeal ^ e
  have m0 : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ =>
    pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  have hmT : ∀ w ∈ T, ‖algebraMap E (DefiniteUnitaryGroup.Ew E w) (m : E)‖ ≤ ε / 2 := fun w hw => by
    have hmem : (m : 𝓞 E) ∈ w.asIdeal ^ e := by
      rw [Nat.cast_prod, ← Finset.mul_prod_erase T _ hw]
      exact Ideal.mul_mem_right _ _ (by rw [Nat.cast_pow]; exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) e)
    have := SymplecticTransfer.IteratedFiniteDifferences.norm_pow_ideal w e _ hmem
    exact (by simpa using this : ‖algebraMap E (DefiniteUnitaryGroup.Ew E w) (m : E)‖ ≤ _).trans (he w hw)
  obtain ⟨R, hR⟩ := cov_emb φ hinj
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ i, (m : ℝ) * max R 0 * ‖φ i z‖⁻¹ ^ k ≤ ε := by
    have := fun i => ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (norm_nonneg (φ i z)))
      (inv_lt_one_of_one_lt₀ (hz i))).const_mul ((m : ℝ) * max R 0)).eventually
        (ge_mem_nhds (by rw [mul_zero]; exact hε))
    exact (Filter.eventually_all.2 this).exists
  obtain ⟨β, hβ⟩ := hR fun i => (φ i z) ^ k * (c i - φ i q) / m
  let δ : E := ((z : E) ^ k)⁻¹ * m * β
  have nz : ∀ w : Pl E, w.valuation E (z : E) = 1 → ‖algebraMap E (DefiniteUnitaryGroup.Ew E w) (z : E)‖ = 1 := fun w h => by
    have h1 : Valued.v (algebraMap E (DefiniteUnitaryGroup.Ew E w) (z : E)) = 1 := by rw [DefiniteUnitaryGroup.v_alg]; exact h
    exact le_antisymm ((norm_le_one_iff_valuation_le_one₄ _).2 h1.le) (not_lt.1 fun h2 => by rw [norm_lt_one_iff_valued_lt_one, h1] at h2; exact lt_irrefl _ h2)
  refine ⟨q + δ, fun w hw => ?_, fun i => ?_, fun w hw hwT => ?_⟩
  · have h1 := hq1 w hw
    rw [if_pos hw, norm_sub_rev] at h1
    have h2 : ‖algebraMap E (DefiniteUnitaryGroup.Ew E w) δ‖ ≤ ε / 2 := by
      simp only [δ, map_mul, map_inv₀, map_pow, norm_mul, norm_inv, norm_pow, nz w (hzT w hw), one_pow,
        inv_one, one_mul]
      calc _ ≤ ε / 2 * 1 := mul_le_mul (hmT w hw) (SymplecticTransfer.norm_toCompletion_integer_le_one β) (norm_nonneg _) (by linarith)
        _ = ε / 2 := mul_one _
    rw [map_add, add_sub_right_comm]
    calc _ ≤ ‖algebraMap E (DefiniteUnitaryGroup.Ew E w) q - a w‖ + ‖algebraMap E (DefiniteUnitaryGroup.Ew E w) δ‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε
  · have u0 : φ i z ≠ 0 := fun h => by have := hz i; rw [h, norm_zero] at this; linarith
    have m0' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have e : φ i (q + δ) - c i = ((φ i z) ^ k)⁻¹ * m * (φ i β - (φ i z) ^ k * (c i - φ i q) / m) := by
      simp only [δ, map_add, map_mul, map_inv₀, map_pow, map_natCast]
      field_simp
      ring
    rw [e, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc _ ≤ (‖φ i z‖ ^ k)⁻¹ * m * max R 0 :=
          mul_le_mul_of_nonneg_left ((hβ i).trans (le_max_left _ _)) (by positivity)
      _ = (m : ℝ) * max R 0 * ‖φ i z‖⁻¹ ^ k := by rw [inv_pow]; ring
      _ ≤ ε := hk i
  · have hq' : w.valuation E q ≤ 1 := by rw [← DefiniteUnitaryGroup.v_alg]; exact (norm_le_one_iff_valuation_le_one₄ _).1 (hqi w hwT)
    have hδ : w.valuation E δ ≤ 1 := by
      simp only [δ, map_mul, map_inv₀, map_pow, hzs w hw, one_pow, inv_one, one_mul]
      exact mul_le_one' (by simpa using w.valuation_le_one (K := E) (m : 𝓞 E)) (w.valuation_le_one β)
    exact (Valuation.map_add _ _ _).trans (max_le hq' hδ)

end UnitaryBaseChange.Sf
end
end
section
open scoped NumberField TensorProduct Matrix ComplexConjugate
open NumberField Matrix IsDedekindDomain AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
variable (ι : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E)

def finiteAdeleScalarMatrixAt (w : Pl E) : AutomorphicRepresentationsGL.FiniteAdeles₄ E →ₐ[E] Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w) where
  toRingHom := (algebraMap (DefiniteUnitaryGroup.Ew E w) (Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w))).comp (DefiniteUnitaryGroup.ev w).toRingHom
  commutes' r := by
    show algebraMap (DefiniteUnitaryGroup.Ew E w) (Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w)) (DefiniteUnitaryGroup.ev w (algebraMap E _ r)) = _
    rw [AlgHom.commutes]; rfl

def localMatrixCoordinates (w : Pl E) : 𝔅 →ₐ[E] Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w) :=
  (AlgHom.mapMatrix (Algebra.ofId E (DefiniteUnitaryGroup.Ew E w))).comp ι.toAlgHom

theorem kap_comm (w : Pl E) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (b : 𝔅) : Commute (finiteAdeleScalarMatrixAt (N := N) w a) (localMatrixCoordinates ι w b) :=
  Algebra.commute_algebraMap_left (DefiniteUnitaryGroup.ev w a) _

def kap (w : Pl E) : FiniteAdelicAlgebra E 𝔅 →+* Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w) :=
  (Algebra.TensorProduct.lift (finiteAdeleScalarMatrixAt (N := N) w) (localMatrixCoordinates ι w) (kap_comm ι w)).toRingHom

theorem kap_tmul (w : Pl E) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (b : 𝔅) :
    kap ι w (a ⊗ₜ b) = DefiniteUnitaryGroup.ev w a • (ι b).map (algebraMap E (DefiniteUnitaryGroup.Ew E w)) := by
  show finiteAdeleScalarMatrixAt (N := N) w a * localMatrixCoordinates ι w b = _
  rw [Algebra.smul_def]; rfl

theorem kap_rat (w : Pl E) (b : 𝔅) :
    kap ι w ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ b) = (ι b).map (algebraMap E (DefiniteUnitaryGroup.Ew E w)) := by
  rw [kap_tmul, map_one, one_smul]

theorem kap_star {g : (Matrix (Fin N) (Fin N) E)ˣ}
    (hg : ∀ X, ι (star (ι.symm X)) = g.val * (X.map (starRingEnd E))ᵀ * g⁻¹.val)
    (w : Pl E) (hw : conjPlace E w = w) (y : FiniteAdelicAlgebra E 𝔅) :
    kap ι w (star y) = g.val.map (algebraMap E (DefiniteUnitaryGroup.Ew E w)) *
      ((kap ι w y).map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw))ᵀ * g⁻¹.val.map (algebraMap E (DefiniteUnitaryGroup.Ew E w)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [star_add, map_add, hx, hy, map_add, Matrix.map_add _ (map_add _), Matrix.transpose_add, mul_add, add_mul]
  | tmul a b =>
    have e1 : star (a ⊗ₜ[E] b) = star a ⊗ₜ[E] star b := rfl
    have e2 : DefiniteUnitaryGroup.ev w (star a) = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw (DefiniteUnitaryGroup.ev w a) := DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) hw a
    have e3 : ι (star b) = g.val * ((ι b).map (starRingEnd E))ᵀ * g⁻¹.val := by
      rw [← hg, AlgEquiv.symm_apply_apply]
    have e4 : ((ι b).map (starRingEnd E)).map (algebraMap E (DefiniteUnitaryGroup.Ew E w)) =
        ((ι b).map (algebraMap E (DefiniteUnitaryGroup.Ew E w))).map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw) := by
      rw [Matrix.map_map, Matrix.map_map]; congr 1; funext e; exact (DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star (UnitaryLift.cA E) hw e).symm
    rw [e1, kap_tmul, kap_tmul, e2, e3]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, e4]
    have e5 : (DefiniteUnitaryGroup.ev w a • (ι b).map (algebraMap E (DefiniteUnitaryGroup.Ew E w))).map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw) =
        DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw (DefiniteUnitaryGroup.ev w a) • ((ι b).map (algebraMap E (DefiniteUnitaryGroup.Ew E w))).map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw) := by
      ext i j; simp [Matrix.map_apply, smul_eq_mul, map_mul]
    rw [e5, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

end UnitaryBaseChange.Sf
end
end
section
open scoped NumberField TensorProduct Matrix ComplexConjugate ComplexOrder
open NumberField Matrix IsDedekindDomain AutomorphyLiftingStatement UnitaryTraceComparison.LandherrPencil
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
variable (ι : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E) {g : (Matrix (Fin N) (Fin N) E)ˣ}
  (hg : ∀ X, ι (star (ι.symm X)) = g.val * (X.map (starRingEnd E))ᵀ * g⁻¹.val)

theorem det_map' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (Fin N) (Fin N) R) :
    (M.map f).det = f M.det := (RingHom.map_det f M).symm

include hg

theorem det_star (b : 𝔅) : (ι (star b)).det = star (ι b).det := by
  have := hg (ι b)
  rw [AlgEquiv.symm_apply_apply] at this
  rw [this, det_mul, det_mul, det_transpose, det_map', mul_comm, ← mul_assoc, ← det_mul,
    Units.inv_mul, det_one, one_mul]
  rfl

theorem det_loc (w : Pl E) (hw : conjPlace E w = w) (y : FiniteAdelicAlgebra E 𝔅) :
    (kap ι w (star y * y)).det = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw (kap ι w y).det * (kap ι w y).det := by
  rw [map_mul, kap_star ι hg w hw, det_mul, det_mul, det_mul, det_transpose]
  simp only [det_map']
  have : algebraMap E (DefiniteUnitaryGroup.Ew E w) g.val.det * algebraMap E (DefiniteUnitaryGroup.Ew E w) g⁻¹.val.det = 1 := by
    rw [← map_mul, ← det_mul, Units.mul_inv, det_one, map_one]
  linear_combination (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw (kap ι w y).det * (kap ι w y).det) * this

omit hg in
theorem det_pos (hN : 0 < N) (A : Arc (E := E) 𝔅 N) {h : 𝔅}
    (hy : ∀ i, ∃ y : GL (Fin N) ℂ, A.S i * A.ψ i h = y.valᴴ * A.S i * y.val) (χ : E →+* ℂ) :
    0 < χ (ι h).det := by
  obtain ⟨i, hi⟩ := A.bij.2 (InfinitePlace.mk χ)
  obtain ⟨y, hy⟩ := hy i
  obtain ⟨G, hG⟩ := hermitianSign_arc hN ι A i
  have hS : (A.S i).det ≠ 0 := by
    rw [Arc.S, det_diagonal, Finset.prod_ne_zero_iff]
    intro a _
    exact_mod_cast Units.ne_zero (A.sg i a)
  have h1 : A.φ i (ι h).det = ((‖y.val.det‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : (A.ψ i h).det = A.φ i (ι h).det := by
      rw [hG h, det_mul, det_mul, det_map', mul_comm, ← mul_assoc, ← det_mul, Units.inv_mul, det_one, one_mul]
    have e2 := congrArg Matrix.det hy
    rw [det_mul, det_mul, det_mul, det_conjTranspose] at e2
    rw [← e1]
    have e3 : (A.ψ i h).det = star y.val.det * y.val.det := by
      apply mul_left_cancel₀ hS
      rw [e2]; ring
    rw [e3, Complex.star_def, Complex.conj_mul']
    push_cast; rfl
  have hpos : (0 : ℂ) < ((‖y.val.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.zero_lt_real]
    exact pow_pos (norm_pos_iff.2 (Matrix.isUnits_det_units y).ne_zero) 2
  rcases InfinitePlace.mk_eq_iff.1 hi with e | e
  · rw [← e, h1]; exact hpos
  · rw [← e]
    change 0 < conj (A.φ i (ι h).det)
    rw [h1, Complex.conj_ofReal]; exact hpos

omit hg in
theorem rat_val (b : 𝔅ˣ) : (rat (E := E) b).val = (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b.val := rfl

theorem det_norm (hN : 0 < N) (hU : UnitaryLift.Unr E) (A : Arc (E := E) 𝔅 N) (h : 𝔅ˣ) (hh : star h = h)
    (x : FiniteAdelicUnits₃ E 𝔅) (hx : rat h = star x * x)
    (hy : ∀ i, ∃ y : GL (Fin N) ℂ, A.S i * A.ψ i h = y.valᴴ * A.S i * y.val) :
    ∃ d : E, (ι h).det = star d * d := by
  have hdet : star (ι h).det = (ι h).det := by rw [← det_star ι hg, ← Units.coe_star, hh]
  have h0 : (ι h).det ≠ 0 := by
    have := congrArg Matrix.det (congrArg ι (h.mul_inv))
    rw [map_mul, det_mul, map_one, det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  refine hasse2' (M := E) hU hdet h0 (fun χ _ => det_pos ι hN A hy χ) fun w V e he hw hV => ?_
  set X := kap ι w x.val
  have hX : X.det ≠ 0 := by
    have := congrArg Matrix.det (congrArg (kap ι w) (x.mul_inv))
    rw [map_mul, det_mul, map_one, det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have e1 : algebraMap E (DefiniteUnitaryGroup.Ew E w) (ι h).det = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw X.det * X.det := by
    rw [← det_loc ι hg w hw, ← Units.coe_star, ← Units.val_mul, ← hx, rat_val, kap_rat, det_map']
  have hne : Valued.v X.det ≠ 0 := (map_ne_zero _).2 hX
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer E
  refine ⟨π ^ (-WithZero.log (Valued.v X.det)), ?_⟩
  have hβ : w.valuation E (π ^ (-WithZero.log (Valued.v X.det))) = Valued.v X.det := by
    conv_rhs => rw [← WithZero.exp_log hne]
    generalize WithZero.log (Valued.v X.det) = n
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1; simp
  have hv : ∀ z : E, V z = w.valuation E z ^ e := fun z => hV z
  rw [hv, hv]
  congr 1
  rw [← DefiniteUnitaryGroup.v_alg, e1, map_mul, DefiniteUnitaryGroup.valuation_localConj, map_mul, v_star, hw, hβ]

end UnitaryBaseChange.Sf
end
end
section
open scoped NumberField TensorProduct Matrix ComplexConjugate
open NumberField Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}

theorem minpoly_irr (hN : 0 < N) (ι : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E) (x : 𝔅) (h : Irreducible (ι x).charpoly) :
    Irreducible (minpoly E x) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial 𝔅 := ι.symm.injective.nontrivial
  have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  have h1 : aeval x (ι x).charpoly = 0 := by
    apply ι.injective
    have e2 : aeval (ι x) (ι x).charpoly = ι (aeval x (ι x).charpoly) := by
      rw [Polynomial.aeval_algEquiv]; rfl
    rw [map_zero, ← e2]; exact Matrix.aeval_self_charpoly _
  have hd : minpoly E x ∣ (ι x).charpoly := minpoly.dvd E x h1
  have ha : Associated (minpoly E x) (ι x).charpoly :=
    ((h.dvd_iff.1 hd).resolve_left (minpoly.not_isUnit E x)).symm
  rwa [eq_of_monic_of_associated (minpoly.monic hint) (Matrix.charpoly_monic _) ha]

theorem exists_field_adjoin_algHom_aeval (x : 𝔅) (hirr : Irreducible (minpoly E x)) [Nontrivial 𝔅] :
    ∃ (M : Type) (_ : Field M) (_ : Algebra E M) (_ : FiniteDimensional E M)
    (ι : M →ₐ[E] 𝔅) (α : M), ι α = x ∧ ∀ m, ∃ p : E[X], ι m = aeval x p ∧ m = aeval α p := by
  have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  set p := minpoly E x with hp
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hp0 : p ≠ 0 := minpoly.ne_zero hint
  let φ : AdjoinRoot p →ₐ[E] 𝔅 := Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [hp]
  have hφ : φ (AdjoinRoot.root p) = x := by
    change aeval x X = x
    simp
  refine ⟨AdjoinRoot p, inferInstance, inferInstance, (AdjoinRoot.powerBasis hp0).finite, φ, _, hφ, fun m => ?_⟩
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective m
  exact ⟨q, rfl, (AdjoinRoot.aeval_eq q).symm⟩

theorem exists_starField_algHom_injective {x : 𝔅} (hx : star x = x) (hirr : Irreducible (minpoly E x)) [Nontrivial 𝔅] :
    ∃ (M : Type) (_ : Field M) (_ : Algebra E M)
    (_ : FiniteDimensional E M) (_ : StarRing M) (_ : StarModule E M) (ι : M →ₐ[E] 𝔅) (α : M),
    ι α = x ∧ (∀ m, ι (star m) = star (ι m)) ∧ Function.Injective ι := by
  obtain ⟨M, _, _, _, ι, α, h, h'⟩ := exists_field_adjoin_algHom_aeval (E := E) x hirr
  have hi : Function.Injective ι := ι.toRingHom.injective
  have : ∀ m, ∃ m', ι m' = star (ι m) := fun m => by
    obtain ⟨p, e, -⟩ := h' m
    rw [e]
    clear e
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by simp [ha, hb]⟩
    | monomial k c => exact ⟨star c • α ^ k, by simp [aeval_monomial, ← Algebra.smul_def, h, hx]⟩
  choose s hs using this
  let _ : StarRing M :=
    { star := s
      star_involutive := fun m => hi (by rw [hs, hs, star_star])
      star_mul := fun a b => hi (by simp only [map_mul, hs, star_mul])
      star_add := fun a b => hi (by simp only [map_add, hs, star_add]) }
  have hs' : ∀ m, ι (star m) = star (ι m) := hs
  exact ⟨M, _, _, ‹_›, _, ⟨fun c m => hi (by simp only [map_smul, hs', star_smul])⟩, ι, α, h, hs', hi⟩

theorem eig_near {M : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} (h : ∀ a b, ‖M a b - (1 : Matrix (Fin N) (Fin N) ℂ) a b‖ ≤ ε)
    {z : ℂ} (hz : M.charpoly.IsRoot z) : ‖z - 1‖ ≤ N * ε := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hz
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  have e1 : Matrix.scalar (Fin N) z - M = (z - 1) • (1 : Matrix (Fin N) (Fin N) ℂ) - (M - 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [e1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  obtain ⟨b0, -⟩ : ∃ b, v b ≠ 0 := by
    by_contra h0; push_neg at h0; exact hv0 (funext h0)
  have : Nonempty (Fin N) := ⟨b0⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun b => ‖v b‖
  have hva : 0 < ‖v a‖ := by
    by_contra h0; push_neg at h0
    exact hv0 (funext fun b => norm_le_zero_iff.1 ((ha b).trans h0))
  have e2 : (z - 1) * v a = ∑ b, (M - 1) a b * v b := by
    have := congrFun hv a
    simpa [Matrix.mulVec, dotProduct] using this
  have h3 : ‖z - 1‖ * ‖v a‖ ≤ N * ε * ‖v a‖ := by
    rw [← norm_mul, e2]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖(M - 1) a b * v b‖ ≤ ∑ _b : Fin N, ε * ‖v a‖ := Finset.sum_le_sum fun b _ => by
          rw [norm_mul]
          exact mul_le_mul (by simpa using h a b) (ha b) (norm_nonneg _) ((norm_nonneg _).trans (by simpa using h a b))
      _ = N * ε * ‖v a‖ := by simp; ring
  exact le_of_mul_le_mul_right h3 hva

end UnitaryBaseChange.Sf
end
end
section
open scoped NumberField TensorProduct Matrix ComplexConjugate Topology
open NumberField Matrix Polynomial IsDedekindDomain AutomorphyLiftingStatement UnitaryTraceComparison.LandherrPencil
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem near {K : Type} [NormedField K] {n : ℕ} {Y : Type} [TopologicalSpace Y]
    {Φ : (Fin n → Fin n → K) → Y} {t : Fin n → Fin n → K} (h : ContinuousAt Φ t)
    {U : Set Y} (hU : U ∈ 𝓝 (Φ t)) :
    ∃ ε > 0, ∀ B : Fin n → Fin n → K, (∀ i j, ‖B i j - t i j‖ < ε) → Φ B ∈ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (h.preimage_mem_nhds hU)
  refine ⟨ε, hε, fun B hB => hb ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  exact fun i => (dist_pi_lt_iff hε).2 fun j => by rw [dist_eq_norm]; exact hB i j

theorem exists_eps_entrywise_pair_mem_of_nhds {K K' : Type} [NormedField K] [NormedField K'] {n : ℕ} {Y : Type} [TopologicalSpace Y]
    {Φ : (Fin n → Fin n → K) × (Fin n → Fin n → K') → Y} {t : Fin n → Fin n → K}
    {t' : Fin n → Fin n → K'} (h : ContinuousAt Φ (t, t')) {U : Set Y} (hU : U ∈ 𝓝 (Φ (t, t'))) :
    ∃ ε > 0, ∀ B B', (∀ i j, ‖B i j - t i j‖ < ε) → (∀ i j, ‖B' i j - t' i j‖ < ε) → Φ (B, B') ∈ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (h.preimage_mem_nhds hU)
  refine ⟨ε, hε, fun B B' hB hB' => hb ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
  exact ⟨fun i => (dist_pi_lt_iff hε).2 fun j => by rw [dist_eq_norm]; exact hB i j,
    fun i => (dist_pi_lt_iff hε).2 fun j => by rw [dist_eq_norm]; exact hB' i j⟩

theorem ex_split : ∃ w0 : Pl E, conjPlace E w0 ≠ w0 := by
  obtain ⟨z, -, hs, hz⟩ := ex_z (E := E) ∅
  have hnu : ¬ IsUnit z := fun hu => by
    have h1 := (NumberField.isUnit_iff_norm (x := z)).1 hu
    have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (z : E)
    have h3 : ‖algebraMap ℚ ℂ (Algebra.norm ℚ (z : E))‖ = 1 := by
      have h4 : |Algebra.norm ℚ (z : E)| = 1 := by simpa using h1
      rw [eq_ratCast (algebraMap ℚ ℂ), Complex.norm_ratCast]
      exact_mod_cast h4
    rw [h2, norm_prod] at h3
    have : 1 < ∏ σ : E →ₐ[ℚ] ℂ, ‖σ (z : E)‖ := by
      have : Nonempty (E →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
      have := Finset.prod_lt_prod_of_nonempty₀ (s := (Finset.univ : Finset (E →ₐ[ℚ] ℂ))) (f := fun _ => (1 : ℝ))
        (g := fun σ => ‖σ (z : E)‖) (fun _ _ => one_pos) (fun σ _ => hz σ.toRingHom) Finset.univ_nonempty
      simpa using this
    linarith
  obtain ⟨P, hP, hzP⟩ := Ideal.exists_le_maximal (Ideal.span {z}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  let w : Pl E := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E)⟩
  refine ⟨w, fun hw => ?_⟩
  have := hs w hw
  have h2 : w.valuation E (z : E) < 1 := (w.valuation_lt_one_iff_mem z).2 (hzP (Ideal.mem_span_singleton_self z))
  rw [this] at h2
  exact lt_irrefl _ h2

end UnitaryBaseChange.Sf
end
end
