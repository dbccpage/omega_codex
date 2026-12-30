import Gln.ForMathlib.NumberTheory.SphericalFunctions.Hermite

open Finset Matrix IsLocalRing

namespace Science.SphericalFunctions

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : ℕ} {ϖ : Kˣ}

variable (R) in
private theorem exists_ker_smul_eq (g : GL (Fin n) K) :
    ∃ N : ℕ, ∀ k ∈ (GeneralLinearGroup.map (n := Fin n)
        (Ideal.Quotient.mk (maximalIdeal R ^ N))).ker,
      g⁻¹ * GeneralLinearGroup.map (algebraMap R K) k * g ∈ maximalCompact R K n := by
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    fun p : Fin n × Fin n => g.1 p.1 p.2
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    fun p : Fin n × Fin n => (g⁻¹).1 p.1 p.2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨N, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero (b * a).2) hπ
  have key : ∀ k ∈ (GeneralLinearGroup.map (n := Fin n)
      (Ideal.Quotient.mk (maximalIdeal R ^ N))).ker, ∀ i j,
      (g⁻¹ * GeneralLinearGroup.map (algebraMap R K) k * g).1 i j ∈ (algebraMap R K).range := by
    intro k hk i j
    have h₁ (i j) : ∃ c, (k.1 - 1) i j = c * (b * a) := by
      have := (GeneralLinearGroup.ext_iff _ _).1 (MonoidHom.mem_ker.1 hk) i j
      have h₂ : (k.1 - 1) i j ∈ maximalIdeal R ^ N := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, sub_eq_zero]
        refine this.trans ?_
        simp only [Units.val_one, one_apply]
        split_ifs <;> simp
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h₂
      obtain ⟨c, hc⟩ := h₂
      exact ⟨c * u⁻¹, by rw [← Submonoid.coe_mul, hu, ← hc, mul_assoc, Units.inv_mul_cancel_left]⟩
    have h₂ : (g⁻¹ * GeneralLinearGroup.map (algebraMap R K) k * g).1 =
        1 + (g⁻¹).1 * (k.1 - 1).map (algebraMap R K) * g.1 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), mul_sub, sub_mul,
        mul_one, Units.inv_mul, add_sub_cancel]
      rfl
    rw [h₂, Matrix.add_apply, mul_apply]
    refine add_mem ?_ (sum_mem fun l _ => ?_)
    · rw [one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    rw [mul_apply, sum_mul]
    refine sum_mem fun l' _ => ?_
    obtain ⟨c, hc⟩ := h₁ l' l
    have := (algebraMap R K).range.mul_mem ((algebraMap R K).range.mul_mem (hb (i, l')) ⟨c, rfl⟩)
      (ha (l, j))
    convert this using 1
    simp only [map_apply, hc, map_mul, Algebra.smul_def]
    ring
  refine ⟨N, fun k hk => (mem_maximalCompact_iff _).2 ⟨key k hk, ?_⟩⟩
  simpa only [_root_.mul_inv_rev, inv_inv, map_inv, mul_assoc] using key k⁻¹ (inv_mem hk)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem orbit_eq_range (g : GL (Fin n) K) :
    MulAction.orbit (maximalCompact R K n) (g : _ ⧸ maximalCompact R K n) =
      Set.range fun k : GL (Fin n) R =>
        ((GeneralLinearGroup.map (algebraMap R K) k * g :) : _ ⧸ maximalCompact R K n) := by
  ext y
  exact ⟨fun ⟨⟨_, k, rfl⟩, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨⟨_, k, rfl⟩, h⟩⟩

private theorem integral_comp {Γ Y : Type*} [MeasurableSpace Γ] (μ : MeasureTheory.Measure Γ)
    [MeasureTheory.IsProbabilityMeasure μ] {f : Γ → Y} {s : Finset Y} (hs : ∀ k, f k ∈ s)
    (hm : ∀ y, MeasurableSet (f ⁻¹' {y}))
    (ht : ∀ y ∈ s, ∀ y' ∈ s, μ (f ⁻¹' {y}) = μ (f ⁻¹' {y'})) (W : Y → ℂ) :
    ∫ k, W (f k) ∂μ = (#s : ℂ)⁻¹ • ∑ y ∈ s, W y := by
  classical
  have h (W : Y → ℂ) : ∫ k, W (f k) ∂μ = ∑ y ∈ s, μ.real (f ⁻¹' {y}) • W y := by
    have (k : Γ) : W (f k) = ∑ y ∈ s, (f ⁻¹' {y}).indicator (fun _ => W y) k := by
      simp [Set.indicator_apply, hs]
    simp only [this]
    rw [MeasureTheory.integral_finsetSum _ fun y _ =>
      (MeasureTheory.integrable_const _).indicator (hm y)]
    exact sum_congr rfl fun y _ => MeasureTheory.integral_indicator_const _ (hm y)
  rw [h, smul_sum]
  refine sum_congr rfl fun y hy => ?_
  have h₁ := h fun _ => 1
  rw [sum_congr rfl (g := fun _ => μ.real (f ⁻¹' {y}) • (1 : ℂ)) fun y' hy' => by
    rw [MeasureTheory.Measure.real, ht y' hy' y hy, MeasureTheory.Measure.real]] at h₁
  simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, sum_const, nsmul_eq_mul,
    Complex.real_smul, mul_one, Complex.ofReal_one] at h₁
  rw [Complex.real_smul, smul_eq_mul, inv_eq_of_mul_eq_one_right h₁.symm]

variable [Finite (IsLocalRing.ResidueField R)]

theorem finite_orbit (g : GL (Fin n) K) :
    (MulAction.orbit (maximalCompact R K n) (g : _ ⧸ maximalCompact R K n)).Finite := by
  obtain ⟨N, hN⟩ := exists_ker_smul_eq R g
  have : Finite (R ⧸ maximalIdeal R) := ‹_›
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) N
  set H := (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk (maximalIdeal R ^ N))).ker
  have : Finite (GL (Fin n) R ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range fun q : GL (Fin n) R ⧸ H =>
    ((GeneralLinearGroup.map (algebraMap R K) q.out * g :) : _ ⧸ maximalCompact R K n)).subset ?_
  rw [orbit_eq_range]
  rintro _ ⟨k, rfl⟩
  refine ⟨k, QuotientGroup.eq.2 ?_⟩
  have := hN _ (QuotientGroup.eq.1 (Quotient.out_eq (k : GL (Fin n) R ⧸ H)))
  simpa only [_root_.mul_inv_rev, map_inv, map_mul, mul_assoc] using this

theorem integral_eq_heckeOperator [TopologicalSpace R] [IsTopologicalRing R]
    (hR : ∀ N : ℕ, IsOpen (IsLocalRing.maximalIdeal R ^ N : Ideal R).carrier)
    [MeasurableSpace (GL (Fin n) R)] [BorelSpace (GL (Fin n) R)]
    (μ : MeasureTheory.Measure (GL (Fin n) R)) [MeasureTheory.IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {W : GL (Fin n) K → ℂ}
    (hK : ∀ k ∈ maximalCompact R K n, ∀ g, W (g * k) = W g) (g : GL (Fin n) K) :
    ∫ k, W (GeneralLinearGroup.map (algebraMap R K) k * g) ∂μ =
      (Nat.card (MulAction.orbit (maximalCompact R K n) (g : _ ⧸ maximalCompact R K n)) : ℂ)⁻¹ •
        heckeOperator (maximalCompact R K n) g W 1 := by
  obtain ⟨N, hN⟩ := exists_ker_smul_eq R g
  set H := (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk (maximalIdeal R ^ N))).ker
  have hH : IsOpen (H : Set (GL (Fin n) R)) := by
    have : (H : Set (GL (Fin n) R)) = ⋂ i, ⋂ j, (fun k => k.1 i j - (1 : Matrix _ _ R) i j) ⁻¹'
        (maximalIdeal R ^ N : Ideal R).carrier := by
      ext k
      simp only [H, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_preimage,
        GeneralLinearGroup.ext_iff]
      refine forall₂_congr fun i j => ?_
      refine Iff.trans ?_ Ideal.Quotient.eq
      rw [GeneralLinearGroup.map_apply, Units.val_one, one_apply, one_apply]
      split_ifs <;> simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (hR N).preimage ?_
    exact (Units.continuous_val.matrix_elem i j).sub continuous_const
  set f := fun k : GL (Fin n) R =>
    ((GeneralLinearGroup.map (algebraMap R K) k * g :) : _ ⧸ maximalCompact R K n) with hf
  have hfin := finite_orbit (R := R) g
  have hm (y) : MeasurableSet (f ⁻¹' {y}) := by
    refine (isOpen_iff_forall_mem_open.2 fun k hk => ⟨(k⁻¹ * ·) ⁻¹' H, fun k' hk' => ?_,
      hH.preimage (continuous_const_mul _), by simp⟩).measurableSet
    refine (QuotientGroup.eq.2 ?_).symm.trans hk
    simpa only [_root_.mul_inv_rev, map_inv, map_mul, mul_assoc] using hN _ hk'
  have ht (k : GL (Fin n) R) : μ (f ⁻¹' {f k}) = μ (f ⁻¹' {f 1}) := by
    rw [← MeasureTheory.measure_preimage_mul μ k]
    congr 1
    ext k'
    simp only [hf, Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.eq, _root_.mul_inv_rev,
      map_mul, map_one, mul_assoc, inv_mul_cancel_left, one_mul]
  have := integral_comp μ (f := f) (s := hfin.toFinset)
    (fun k => by rw [Set.Finite.mem_toFinset, orbit_eq_range]; exact ⟨k, rfl⟩) hm
    (fun y hy y' hy' => by
      rw [Set.Finite.mem_toFinset, orbit_eq_range] at hy hy'
      obtain ⟨k, rfl⟩ := hy
      obtain ⟨k', rfl⟩ := hy'
      exact (ht k).trans (ht k').symm) fun y => W y.out
  rw [heckeOperator, finsum_mem_eq_finite_toFinset_sum _ hfin, Nat.card_eq_card_finite_toFinset hfin]
  simp only [one_mul]
  rw [← this]
  congr 1
  funext k
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (maximalCompact R K n)
    (GeneralLinearGroup.map (algebraMap R K) k * g)
  rw [hf, hh, hK _ h.2]

end Science.SphericalFunctions
