import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Slopes
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O}

omit [IsDomain O] [IsDiscreteValuationRing O] in
private theorem unit {L : Type} [NormedField L] (f : O →+* L) (hf : ∀ x, ‖f x‖ ≤ 1) (u : Oˣ) : ‖f u‖ = 1 := by
  have : ‖f u‖ * ‖f ↑u⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  nlinarith [hf u, hf ↑u⁻¹, norm_nonneg (f u)]

section
variable {K : Type} [NormedField K] [Algebra O K] [IsFractionRing O K]

theorem norm_map_eq_of_norm_uniformizer_eq (hπ : Irreducible π) (hi : ∀ x, ‖algebraMap O K x‖ ≤ 1) {L : Type} [NormedField L]
    (f : K →+* L) (hf : ∀ x, ‖f (algebraMap O K x)‖ ≤ 1) (e : ‖f (algebraMap O K π)‖ = ‖algebraMap O K π‖)
    (x : K) : ‖f x‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  rw [Units.smul_def, Algebra.smul_def, map_mul, norm_mul, norm_mul, map_zpow₀, norm_zpow, norm_zpow, e,
    unit _ hi, show ‖f (algebraMap O K u)‖ = 1 from unit (f.comp (algebraMap O K)) hf u]

theorem exists_norm_eq_norm_uniformizer_zpow₂ (hπ : Irreducible π) (hi : ∀ x, ‖algebraMap O K x‖ ≤ 1) (x : K) (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖algebraMap O K π‖ ^ n := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  exact ⟨n, by rw [Units.smul_def, Algebra.smul_def, norm_mul, norm_zpow, unit _ hi, one_mul]⟩

theorem exists_algebraMap_eq_of_norm_le_one (hπ : Irreducible π) (hi : ∀ x, ‖algebraMap O K x‖ ≤ 1) (h1 : ‖algebraMap O K π‖ < 1)
    (x : K) (h : ‖x‖ ≤ 1) : ∃ y, algebraMap O K y = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, map_zero _⟩
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  rw [Units.smul_def, Algebra.smul_def] at h ⊢
  rw [norm_mul, norm_zpow, unit _ hi, one_mul, zpow_le_one_iff_right_of_lt_one₀
    (norm_pos_iff.2 (by simpa using hπ.ne_zero)) h1] at h
  lift n to ℕ using h
  exact ⟨u * π ^ n, by simp⟩

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
theorem norm_algebraMap_le_pow_of_pow_dvd (hi : ∀ x, ‖algebraMap O K x‖ ≤ 1) {n : ℕ} {x : O} (h : π ^ n ∣ x) :
    ‖algebraMap O K x‖ ≤ ‖algebraMap O K π‖ ^ n := by
  obtain ⟨y, rfl⟩ := h
  rw [map_mul, map_pow, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (hi y)

private theorem completeSpace_fractionField [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (hπ : Irreducible π)
    (hi : ∀ x, ‖algebraMap O K x‖ ≤ 1) (h1 : ‖algebraMap O K π‖ < 1) : CompleteSpace K := by
  have p0 : algebraMap O K π ≠ 0 := by simpa using hπ.ne_zero
  have hp := norm_pos_iff.2 p0
  have sm : ∀ n (x y : O), x ≡ y [SMOD ((IsLocalRing.maximalIdeal O) ^ n • ⊤ : Submodule O O)] ↔
      π ^ n ∣ x - y := fun n x y => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hπ.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
  refine Metric.complete_of_convergent_controlled_sequences (fun n => ‖algebraMap O K π‖ ^ n)
    (fun n => by positivity) fun u hu => ?_
  simp only [dist_eq_norm] at hu
  choose a ha using fun n => exists_algebraMap_eq_of_norm_le_one hπ hi h1 (u n - u 0) (by simpa using (hu 0 n 0 n.zero_le le_rfl).le)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal O) inferInstance (f := a) fun {m n} h => by
    obtain ⟨y, hy⟩ := exists_algebraMap_eq_of_norm_le_one hπ hi h1 ((u m - u n) / algebraMap O K π ^ m) (by
      rw [norm_div, norm_pow]; exact div_le_one_of_le₀ (hu m m n le_rfl h).le (by positivity))
    refine (sm _ _ _).2 ⟨y, IsFractionRing.injective O K ?_⟩
    rw [map_sub, ha, ha, map_mul, hy, map_pow]; field_simp; ring
  refine ⟨u 0 + algebraMap O K L, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le h1))⟩
  have := norm_algebraMap_le_pow_of_pow_dvd hi ((sm _ _ _).1 (hL n))
  rwa [map_sub, ha, sub_sub] at this
end

open scoped algebraMap in
theorem exists_complete_normed_fractionField [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (hπ : Irreducible π) (si : O ≃+* O)
    (hp : si π = π) {r : NNReal} (hr : 1 < r) :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : Algebra O K) (_ : IsFractionRing O K)
      (_ : IsUltrametricDist K) (_ : CompleteSpace K) (σ : K ≃+* K), (∀ x, ‖algebraMap O K x‖ ≤ 1) ∧
      ‖algebraMap O K π‖ = (r : ℝ)⁻¹ ∧ (∀ x, ‖σ x‖ = ‖x‖) ∧ ∀ x, σ (algebraMap O K x) = algebraMap O K (si x) := by
  let v := IsDiscreteValuationRing.maximalIdeal O
  let _ : NormedField (FractionRing O) := (v.adicAbv hr).toNormedField
  have hi : ∀ x, ‖algebraMap O (FractionRing O) x‖ ≤ 1 := fun x => v.adicAbv_coe_le_one hr x
  have e : ‖algebraMap O (FractionRing O) π‖ = (r : ℝ)⁻¹ := by
    change ((WithZeroMulInt.toNNReal (ne_zero_of_lt hr) (v.valuation (FractionRing O) (π : FractionRing O)) : NNReal) : ℝ) = _
    rw [v.valuation_of_algebraMap, v.intValuation_singleton hπ.ne_zero hπ.maximalIdeal_eq,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    change ((r ^ (-1 : ℤ) : NNReal) : ℝ) = _
    simp
  have hr' : (1 : ℝ) < r := hr
  let σ : FractionRing O ≃+* FractionRing O := IsFractionRing.ringEquivOfRingEquiv si
  have hσ : ∀ x, σ (algebraMap O _ x) = algebraMap O _ (si x) := IsFractionRing.ringEquivOfRingEquiv_algebraMap si
  exact ⟨FractionRing O, { non_trivial := ⟨(algebraMap O _ π)⁻¹, by rwa [norm_inv, e, inv_inv]⟩ }, inferInstance,
    inferInstance, IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (v.isNonarchimedean_adicAbv hr),
    completeSpace_fractionField hπ hi (e ▸ inv_lt_one_of_one_lt₀ hr'), σ, hi, e,
    norm_map_eq_of_norm_uniformizer_eq hπ hi σ.toRingHom (fun x => (congrArg norm (hσ x)).trans_le (hi _))
      (congrArg norm ((hσ π).trans (by rw [hp]))), hσ⟩

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
