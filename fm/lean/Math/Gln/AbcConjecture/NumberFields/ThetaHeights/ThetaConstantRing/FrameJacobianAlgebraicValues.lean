module

public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.FrameAlgebraic

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

open MvPolynomial AbcNumberFields.ThetaHeights

private theorem aeval_smul_of_isHomogeneous {σ : Type*} {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsHomogeneous m) (κ : ℂ) (v : σ → ℂ) :
    aeval (κ • v) p = κ ^ m * aeval v p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : (d.sum fun _ e => e) = m := by
    simpa [Finsupp.weight_apply] using hp (mem_support_iff.mp hd)
  rw [Finsupp.sum] at hdeg
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
  have hpow : (d.prod fun _ e => κ ^ e) = κ ^ m := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hpow]
  ring

private theorem eval_map_aeval_smul {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)} {k : ℕ}
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) (κ : ℂ) (v : σ → ℂ) (W : ℂ) :
    (q.map (aeval (R := ℚ) (κ • v)).toRingHom).eval W =
      ∑ i ∈ Finset.range (q.natDegree + 1),
        κ ^ (k * (q.natDegree - i)) * aeval v (q.coeff i) * W ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_smul_of_isHomogeneous (hq i)]

private theorem eq_zero_of_eval_map_aeval_zero {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)}
    {k : ℕ} (hk : 0 < k) (hmon : q.Monic)
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) (v : σ → ℂ) {W : ℂ}
    (h : (q.map (aeval (R := ℚ) ((0 : ℂ) • v)).toRingHom).eval W = 0) : W = 0 := by
  rw [eval_map_aeval_smul hq, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at h
  · simp only [Nat.sub_self, mul_zero, pow_zero, hmon.coeff_natDegree, map_one, one_mul] at h
    exact eq_zero_of_pow_eq_zero h
  · intro i hi
    have : k * (q.natDegree - i) ≠ 0 :=
      (Nat.mul_pos hk (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))).ne'
    rw [zero_pow this, zero_mul, zero_mul]

private theorem eval_map_aeval_div_pow {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)} {k : ℕ}
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) {κ : ℂ} (hκ : κ ≠ 0)
    (v : σ → ℂ) {W : ℂ} (h : (q.map (aeval (R := ℚ) (κ • v)).toRingHom).eval W = 0) :
    (q.map (aeval (R := ℚ) v).toRingHom).eval (W / κ ^ k) = 0 := by
  rw [eval_map_aeval_smul hq] at h
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  have hmul : κ ^ (k * q.natDegree) *
      ∑ i ∈ Finset.range (q.natDegree + 1), aeval v (q.coeff i) * (W / κ ^ k) ^ i = 0 := by
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsplit : k * q.natDegree = k * (q.natDegree - i) + k * i := by
      rw [← mul_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hsplit, pow_add, div_pow, ← pow_mul]
    field_simp
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hκ)

theorem frameAlgebraic_of_integral {g M : ℕ}
    (h : ∀ f : Frame g M, ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (frameDegree g * (q.natDegree - i))) ∧
      ∀ τ, Siegel τ →
        (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) = 0) :
    FrameAlgebraic g M := by
  intro τ hτ L _ _ i y ⟨κ, hκ⟩
  choose q hmon hhom hroot using h
  have hk : 0 < frameDegree g := by unfold frameDegree; omega
  have hroot' (f : Frame g M) :
      ((q f).map (aeval (R := ℚ) (κ • (i ∘ y))).toRingHom).eval (frameJacobian M τ f) = 0 := by
    rw [← hκ]
    exact hroot f τ hτ
  let := i.toAlgebra
  let α : Frame g M → ℂ := fun f => frameJacobian M τ f / κ ^ frameDegree g
  have hint (f : Frame g M) : IsIntegral L (α f) := by
    by_cases hκ0 : κ = 0
    · simp [α, hκ0, zero_pow hk.ne', isIntegral_zero]
    refine ⟨(q f).map (aeval (R := ℚ) y).toRingHom, (hmon f).map _, ?_⟩
    have key := eval_map_aeval_div_pow (hhom f) hκ0 (i ∘ y) (hroot' f)
    rw [Polynomial.eval_map] at key
    rw [Polynomial.eval₂_map]
    convert key using 2
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun c => ?_) <;>
      simp [RingHom.algebraMap_toAlgebra]
  let L' := IntermediateField.adjoin L (Set.range α)
  have : FiniteDimensional L L' :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨f, rfl⟩; exact hint f)
  have : NumberField L' := NumberField.of_module_finite L L'
  refine ⟨L', inferInstance, inferInstance, inferInstance, L'.val.toRingHom,
    fun f => ⟨α f, IntermediateField.subset_adjoin L _ ⟨f, rfl⟩⟩, RingHom.ext fun _ => rfl,
    κ ^ frameDegree g, funext fun f => ?_⟩
  change frameJacobian M τ f = κ ^ frameDegree g * (frameJacobian M τ f / κ ^ frameDegree g)
  by_cases hκ0 : κ = 0
  · have hW := eq_zero_of_eval_map_aeval_zero hk (hmon f) (hhom f) (i ∘ y) (hκ0 ▸ hroot' f)
    simp [hW]
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ hκ0)]

theorem frame_algebraic_out_of_holds : FrameAlgebraicOutOf := by
  intro H g hg
  obtain ⟨M₀, hM₀, hH⟩ := H g hg
  exact ⟨M₀, hM₀, fun M hM hdvd => frameAlgebraic_of_integral (hH M hM hdvd)⟩

end AbcNumberFields.ThetaHeights.Ring
