import Gln.GaussianModel.Foundations.Ideles.FiniteCompletions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Arithmetic
open NumberField GaussianFoundations.Ideles Filter Topology
variable {E : Type} [Field E] [NumberField E] (v : Place E) {p : ℕ} [Fact p.Prime]

theorem exists_below : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 E) ∈ v.asIdeal := by
  have := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  exact ⟨_, CharP.prime_ringChar (𝓞 E ⧸ v.asIdeal), Ideal.Quotient.eq_zero_iff_mem.1 (by simp)⟩

theorem isCompact_integers : IsCompact (v.adicCompletionIntegers E : Set (v.adicCompletion E)) :=
  isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace (v.adicCompletionIntegers E)))

instance instLocallyCompactSpaceAdicCompletionRingOfIntegers : LocallyCompactSpace (v.adicCompletion E) :=
  (isCompact_integers v).locallyCompactSpace_of_mem_nhds_of_addGroup ((Valued.isOpen_valuationSubring _).mem_nhds (zero_mem _))

variable {v} (m : (p : 𝓞 E) ∈ v.asIdeal)
include m

theorem norm_rat_le {r : ℚ} (h : ‖(r : ℚ_[p])‖ ≤ 1) : ‖(r : v.adicCompletion E)‖ ≤ 1 := by
  have := (PadicInt.norm_natCast_eq_one_iff.1 (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den r h))).cast (R := 𝓞 E)
  have := mt (norm_int_lt_iff v _).1 (Ideal.IsPrime.notMem_of_isCoprime_of_mem this m)
  rw [Rat.cast_def, norm_div]
  exact div_le_one_of_le₀ ((IsUltrametricDist.norm_intCast_le_one ..).trans (by simpa using this)) (norm_nonneg _)

theorem exists_padic : ∃ f : ℚ_[p] →+* v.adicCompletion E, Continuous f := by
  let e := (Rat.castHom ℚ_[p]).rangeRestrictFieldEquiv
  let i := (Rat.castHom ℚ_[p]).fieldRange.subtype
  have ind : IsUniformInducing i := isUniformInducing_val _
  have dense : DenseRange i := (Padic.denseRange_ratCast p).mono (Set.range_subset_iff.2 fun r => ⟨e r, rfl⟩)
  have ne := (Fact.out : p.Prime).ne_zero
  have c : UniformContinuous ((Rat.castHom (v.adicCompletion E)).comp e.symm.toRingHom) := by
    refine uniformContinuous_of_tendsto_zero (NormedAddGroup.tendsto_nhds_zero.2 fun ε pos => ?_)
    obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one pos (by simpa using (norm_int_lt_iff v _).2 m : ‖(p : v.adicCompletion E)‖ < 1)
    filter_upwards [ind.uniformContinuous.continuous.tendsto 0 (Metric.closedBall_mem_nhds _ (show 0 < ‖(p : ℚ_[p]) ^ k‖ from norm_pos_iff.2 (by simp [ne])))] with x h
    obtain ⟨r, rfl⟩ := e.surjective x
    have h : ‖(r : ℚ_[p])‖ ≤ _ := mem_closedBall_zero_iff.1 h
    have := norm_rat_le m (r := r / p ^ k) (by push_cast; rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))
    push_cast at this
    rw [norm_div, div_le_one (norm_pos_iff.2 (by simp [ne])), norm_pow] at this
    simpa using this.trans_lt l
  exact ⟨IsDenseInducing.extendRingHom ind dense c, (uniformContinuous_uniformly_extend ind dense c).continuous⟩

theorem exists_coordinates : ∃ (d : ℕ) (l : v.adicCompletion E →+ Fin d → ℚ_[p]), Continuous l ∧ Function.Injective l := by
  obtain ⟨f, c⟩ := exists_padic m
  let := f.toAlgebra
  have := continuousSMul_of_algebraMap ℚ_[p] (v.adicCompletion E) c
  have := FiniteDimensional.of_locallyCompactSpace ℚ_[p] (E := v.adicCompletion E)
  let e := (Module.finBasis ℚ_[p] (v.adicCompletion E)).equivFunL
  exact ⟨_, e.toAddMonoidHom, e.continuous, e.injective⟩

theorem exists_algebra : ∃ _ : Algebra ℤ_[p] (v.adicCompletionIntegers E), Module.Finite ℤ_[p] (v.adicCompletionIntegers E) := by
  obtain ⟨f, c⟩ := exists_padic m
  let := f.toAlgebra
  have := continuousSMul_of_algebraMap ℚ_[p] (v.adicCompletion E) c
  have := FiniteDimensional.of_locallyCompactSpace ℚ_[p] (E := v.adicCompletion E)
  let e := (Module.finBasis ℚ_[p] (v.adicCompletion E)).equivFunL
  have int (x : ℤ_[p]) : f x ∈ v.adicCompletionIntegers E := PadicInt.denseRange_natCast.induction_on x
    ((isCompact_integers v).isClosed.preimage (c.comp continuous_subtype_val)) fun k => by simp
  let A := ((f.comp PadicInt.Coe.ringHom).codRestrict _ int).toAlgebra
  obtain ⟨C, b⟩ := (isCompact_integers v).exists_bound_of_continuousOn e.continuous.continuousOn
  obtain ⟨t, l⟩ := NormedField.exists_lt_norm ℚ_[p] C
  have ne : t ≠ 0 := norm_pos_iff.1 (((norm_nonneg _).trans (b 0 (zero_mem _))).trans_lt l)
  have (x : v.adicCompletionIntegers E) (i) : ∃ y : ℤ_[p], y = e x i / t :=
    ⟨⟨_, by rw [norm_div]; exact div_le_one_of_le₀ ((norm_le_pi_norm _ i).trans ((b x x.2).trans l.le)) (norm_nonneg _)⟩, rfl⟩
  choose g h using this
  refine ⟨A, .of_injective (⟨⟨g, fun x y => ?_⟩, fun a x => ?_⟩ : _ →ₗ[ℤ_[p]] _) fun x y q => Subtype.ext (e.injective (funext fun i => ?_))⟩
  · exact funext fun i => PadicInt.ext (by simp [h, add_div])
  · have : (a • x).1 = (a : ℚ_[p]) • x.1 := rfl
    exact funext fun i => PadicInt.ext (by simp [h, this, mul_div_assoc])
  · rw [← div_left_inj' ne, ← h, ← h]
    exact congrArg _ (congrFun q i)

end ArthurParameters.Arithmetic
