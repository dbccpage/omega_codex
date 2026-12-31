import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.LogarithmLipschitz

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding NumberField.InfinitePlace
variable (K : Type) [Field K] [NumberField K]

open Classical in
theorem wf_W : ∃ (W : logSpace K → ℝ) (R C : ℝ), 0 ≤ R ∧ 0 ≤ C ∧ (∀ v, 0 ≤ W v ∧ W v ≤ 1) ∧ (∀ v, W v ≠ 0 → ‖v‖ ≤ R) ∧
    (∀ v v', |W v - W v'| ≤ C * ‖v - v'‖) ∧ ∀ v, HasSum (fun u : (𝓞 K)ˣ => W (logEmbedding K (Additive.ofMul u) + v)) 1 := by
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_lipschitz_partition_of_unity (Fin (rank K))
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let φ : logSpace K ≃L[ℝ] (Fin (rank K) → ℝ) := b.equivFun.toContinuousLinearEquiv
  let _i : Fintype (torsion K) := Fintype.ofFinite _
  let h : ℝ := Fintype.card (torsion K)
  have h0 : (1 : ℝ) ≤ h := by
    have : 1 ≤ Fintype.card (torsion K) := Fintype.card_pos
    simp only [h]; exact_mod_cast this
  have hp : 0 < h := by linarith
  have hi : 0 ≤ h⁻¹ := inv_nonneg.2 hp.le
  have hi1 : h⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h0
  refine ⟨fun v => h⁻¹ * T (φ v), ‖(φ.symm : (Fin (rank K) → ℝ) →L[ℝ] logSpace K)‖,
    Fintype.card (Fin (rank K)) * ‖(φ : logSpace K →L[ℝ] (Fin (rank K) → ℝ))‖, norm_nonneg _, by positivity,
    fun v => ⟨mul_nonneg hi (h1 _).1, mul_le_one₀ hi1 (h1 _).1 (h1 _).2⟩, fun v hv => ?_, fun v v' => ?_, fun v => ?_⟩
  · have a := h2 _ (right_ne_zero_of_mul hv)
    have a2 := (φ.symm : (Fin (rank K) → ℝ) →L[ℝ] logSpace K).le_opNorm (φ v)
    rw [ContinuousLinearEquiv.coe_coe, φ.symm_apply_apply] at a2
    exact a2.trans (mul_le_of_le_one_right (norm_nonneg _) a)
  · have a2 := (φ : logSpace K →L[ℝ] (Fin (rank K) → ℝ)).le_opNorm (v - v')
    rw [ContinuousLinearEquiv.coe_coe, map_sub] at a2
    rw [← mul_sub, abs_mul, abs_of_nonneg hi, mul_assoc]
    refine (mul_le_of_le_one_left (abs_nonneg _) hi1).trans ((h3 _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left a2 (by positivity)
  · let f : torsion K × (Fin (rank K) → ℤ) → (𝓞 K)ˣ := fun z => z.1 * ∏ i, (fundSystem K i) ^ (z.2 i)
    have hf : Function.Bijective f := by
      rw [Function.bijective_iff_existsUnique]
      intro u
      simpa only [eq_comm] using exist_unique_eq_mul_prod K u
    rw [← (Equiv.ofBijective f hf).hasSum_iff]
    have e : ∀ z, φ (logEmbedding K (Additive.ofMul (f z))) = fun i => (z.2 i : ℝ) := by
      intro z
      have : logEmbedding K (Additive.ofMul (f z)) = ∑ i, (z.2 i : ℝ) • b i := by
        simp only [f, ofMul_mul, map_add, ofMul_prod, map_sum, ofMul_zpow, map_zsmul, logEmbedding_fundSystem,
          logEmbedding_eq_zero_iff.2 z.1.2, zero_add, b, Module.Basis.ofZLatticeBasis_apply, Int.cast_smul_eq_zsmul]
      rw [this]
      ext j
      simp [φ, Finsupp.single_apply]
    have s1 : HasSum (fun _ : torsion K => h⁻¹) 1 := by
      have := hasSum_fintype (fun _ : torsion K => h⁻¹)
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hp.ne'] at this
    have s2 := s1.mul (h4 (φ v)) <| s1.summable.mul_of_nonneg (h4 (φ v)).summable (fun _ => hi) (fun _ => (h1 _).1)
    rw [one_mul] at s2
    show HasSum (fun z => h⁻¹ * T (φ (logEmbedding K (Additive.ofMul (f z)) + v))) 1
    simp only [map_add, e, add_comm _ (φ v)]
    exact s2

variable {K}

theorem log_mixedEmbedding_norm_eq_sum {x : mixedSpace K} (hx : ∀ w, normAtPlace w x ≠ 0) :
    Real.log (mixedEmbedding.norm x) = ∑ w, (mult w : ℝ) * Real.log (normAtPlace w x) := by
  rw [mixedEmbedding.norm_apply, Real.log_prod (fun w _ => pow_ne_zero _ (hx w))]
  simp only [Real.log_pow]

theorem wf_sum : ∑ w : InfinitePlace K, (mult w : ℝ) = Module.finrank ℚ K := by
  rw [← sum_mult_eq]; push_cast; rfl

open Classical in
theorem wf_le (w : InfinitePlace K) (x : mixedSpace K) : normAtPlace w x ≤ ‖x‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w x) (Finset.mem_univ w)

open Classical in
theorem wf_sub (w : InfinitePlace K) (x y : mixedSpace K) : |normAtPlace w x - normAtPlace w y| ≤ ‖x - y‖ := by
  have a := normAtPlace_add_le w (x - y) y
  have b := normAtPlace_add_le w (y - x) x
  have c := wf_le w (x - y)
  have d := wf_le w (y - x)
  rw [norm_sub_rev] at d
  rw [sub_add_cancel] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩
end ProPGrothendieck.MeasureValuedCocycles
