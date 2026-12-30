import Gln.ForMathlib.NumberTheory.Buildings.Orthogonal

open Module
open scoped Pointwise

namespace Science.Buildings

section Field

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V] {ι κ : Type*}

theorem Lattice.ext {L L' : Lattice R K V} (h : ∀ v, v ∈ L.1 ↔ v ∈ L'.1) : L = L' :=
  Subtype.ext (Submodule.ext h)

theorem Lattice.mem_units_smul {a : Kˣ} {L : Lattice R K V} {v : V} :
    v ∈ (a • L).1 ↔ a⁻¹ • v ∈ L.1 :=
  ⟨fun ⟨w, hw, h⟩ => by rwa [← show a • w = v from h, inv_smul_smul],
    fun h => ⟨_, h, smul_inv_smul a v⟩⟩

private theorem Lattice.mem_equiv_smul {g : V ≃ₗ[K] V} {L : Lattice R K V} {v : V} :
    v ∈ (g • L).1 ↔ g.symm v ∈ L.1 :=
  ⟨fun ⟨w, hw, h⟩ => by simpa [← h] using hw, fun h => ⟨_, h, by simp⟩⟩

theorem Lattice.toClass_eq_iff {L L' : Lattice R K V} :
    L.toClass = L'.toClass ↔ ∃ a : Kˣ, a • L' = L :=
  Quotient.eq''

@[simp] theorem Lattice.toClass_units_smul (a : Kˣ) (L : Lattice R K V) :
    (a • L).toClass = L.toClass :=
  toClass_eq_iff.2 ⟨a, rfl⟩

theorem Lattice.smul_toClass (g : V ≃ₗ[K] V) (L : Lattice R K V) :
    g • L.toClass = (g • L).toClass := rfl

theorem Lattice.toClass_surjective :
    Function.Surjective (Lattice.toClass : Lattice R K V → LatticeClass R K V) :=
  Quotient.mk''_surjective

theorem Lattice.smul_ofBasis [Finite ι] (g : V ≃ₗ[K] V) (b : Basis ι K V) :
    g • ofBasis R b = ofBasis R (b.map g) := Subtype.ext <| by
  change Submodule.map _ (Submodule.span _ _) = Submodule.span _ _
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

private theorem Lattice.ofBasis_reindex [Finite ι] [Finite κ] (b : Basis ι K V) (e : ι ≃ κ) :
    ofBasis R (b.reindex e) = ofBasis R b := Subtype.ext <| by
  change Submodule.span _ _ = Submodule.span _ _
  rw [b.range_reindex]

theorem Lattice.finite (L : Lattice R K V) : Module.Finite K V := by
  obtain ⟨s, hs⟩ := L.2.fg
  refine ⟨s, ?_⟩
  rw [← L.2.span_eq_top, ← hs, Submodule.span_span_of_tower]

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

theorem Lattice.ofBasis_basis (L : Lattice R K V) : ofBasis R L.basis = L := Subtype.ext <| by
  have : ⇑L.basis = L.1.subtype ∘ Module.Free.chooseBasis R L.1 := funext fun i => by simp [basis]
  change Submodule.span _ _ = _
  rw [this, Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_subtype_top]

theorem Lattice.exists_ofBasis [Finite ι] (b₀ : Basis ι K V) (L : Lattice R K V) :
    ∃ b : Basis ι K V, ofBasis R b = L :=
  ⟨L.basis.reindex (L.basis.indexEquiv b₀), (ofBasis_reindex _ _).trans L.ofBasis_basis⟩

variable (R K) in
theorem isUltrametricDist_normedField : letI := normedField R K; IsUltrametricDist K :=
  letI := normedField R K
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (IsDedekindDomain.HeightOneSpectrum.isNonarchimedean_adicAbv _ _)

variable (R K) in
theorem integers_normedField : letI := normedField R K
    haveI := isUltrametricDist_normedField R K
    Fact ((NormedField.valuation (K := K)).Integers R) :=
  letI := normedField R K
  haveI := isUltrametricDist_normedField R K
  ⟨IsFractionRing.injective R K,
    fun r => IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_le_one (K := K) _ one_lt_two r,
    fun _ hc => IsDiscreteValuationRing.exists_lift_of_le_one
      ((WithZeroMulInt.toNNReal_le_one_iff one_lt_two).1 hc)⟩

end Field

variable {R K V : Type*} [CommRing R] [IsDomain R] [NormedField K] [IsUltrametricDist K]
  [Algebra R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [hR : Fact ((NormedField.valuation (K := K)).Integers R)] {ι κ : Type*}

omit [IsDomain R] in
theorem norm_le_one_iff {c : K} : ‖c‖ ≤ 1 ↔ c ∈ Set.range (algebraMap R K) :=
  ⟨fun h => hR.out.exists_of_le_one h, fun ⟨r, h⟩ => h ▸ hR.out.map_le_one r⟩

variable [IsFractionRing R K]

theorem Lattice.mem_ofBasis [Finite ι] {b : Basis ι K V} {v : V} :
    v ∈ (ofBasis R b).1 ↔ ∀ i, ‖b.repr v i‖ ≤ 1 :=
  (b.mem_span_iff_repr_mem R v).trans (forall_congr' fun _ => norm_le_one_iff.symm)

theorem Lattice.exists_forall_le [Finite ι] [Nonempty ι] (b : Basis ι K V) (x : UltraNorm K V) :
    ∃ k, ∀ v ∈ (ofBasis R b).1, x v ≤ x (b k) := by
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => x (b i)
  exact ⟨k, fun v hv => x.le_of_repr b (apply_nonneg _ _) fun i =>
    (mul_le_of_le_one_left (apply_nonneg _ _) (mem_ofBasis.1 hv i)).trans (hk i)⟩

variable [IsDiscreteValuationRing R]

theorem generates_of_irreducible {π : R} (hπ : Irreducible π) : Generates (algebraMap R K π) where
  ne_zero := by simpa using hπ.ne_zero
  lt_one := hR.out.valuation_irreducible_lt_one hπ
  exists_zpow a ha := by
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ ha
    have : ‖algebraMap R K u‖ = 1 := congrArg NNReal.toReal (hR.out.valuation_unit u)
    exact ⟨m, by rw [Units.smul_def, Algebra.smul_def, norm_mul, this, one_mul, norm_zpow]⟩

namespace Lattice

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] hR in
private theorem exists_ofBasis_eq [Finite ι] (b : Basis ι K V) {v : V} (hv : v ≠ 0) :
    ∃ c : Kˣ, UltraNorm.ofBasis b 1 (fun _ => one_pos) v = ‖(c : K)‖ := by
  have : Nonempty ι := not_isEmpty_iff.1 fun _ => hv (b.ext_elem fun i => isEmptyElim i)
  obtain ⟨i, hi⟩ := (UltraNorm.isOrthogonal_ofBasis b 1 fun _ => one_pos).exists_eq v
  exact ⟨Units.mk0 (b.repr v i) fun h0 => (UltraNorm.pos _ hv).ne' (by simpa [h0] using hi),
    by simpa using hi⟩

theorem mem_iff_gauge {L : Lattice R K V} {v : V} : v ∈ L.1 ↔ L.gauge v ≤ 1 := by
  conv_lhs => rw [← L.ofBasis_basis]
  simp [gauge, mem_ofBasis, (UltraNorm.isOrthogonal_ofBasis _ _ _).le_iff zero_le_one]

omit hR in
theorem exists_gauge_eq (L : Lattice R K V) {v : V} (hv : v ≠ 0) :
    ∃ c : Kˣ, L.gauge v = ‖(c : K)‖ := by
  rw [gauge]
  exact exists_ofBasis_eq _ hv

omit hR in
theorem formsBounded_gauge (L : Lattice R K V) : L.gauge.FormsBounded := by
  rw [gauge]
  exact (UltraNorm.isOrthogonal_ofBasis _ _ _).formsBounded

omit [IsUltrametricDist K] in
private theorem le_of_ball {x y : UltraNorm K V} (hx : ∀ v ≠ 0, ∃ c : Kˣ, x v = ‖(c : K)‖)
    (h : ∀ v, x v ≤ 1 → y v ≤ 1) (v : V) : y v ≤ x v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  obtain ⟨c, hc⟩ := hx v hv
  have := h ((c : K)⁻¹ • v) (by simp [x.map_smul, hc])
  rwa [y.map_smul, norm_inv, inv_mul_le_iff₀ (by simp), mul_one, ← hc] at this

theorem le_iff_gauge {L L' : Lattice R K V} : L.1 ≤ L'.1 ↔ ∀ v, L'.gauge v ≤ L.gauge v :=
  ⟨fun h => le_of_ball (fun _ => L.exists_gauge_eq) fun _ hv =>
    mem_iff_gauge.1 (h (mem_iff_gauge.2 hv)),
    fun h v hv => mem_iff_gauge.2 ((h v).trans (mem_iff_gauge.1 hv))⟩

private theorem gauge_eq {L : Lattice R K V} {x : UltraNorm K V}
    (hx : ∀ v ≠ 0, ∃ c : Kˣ, x v = ‖(c : K)‖) (h : ∀ v, v ∈ L.1 ↔ x v ≤ 1) : L.gauge = x :=
  UltraNorm.ext fun v => le_antisymm
    (le_of_ball hx (fun _ hv => mem_iff_gauge.1 ((h _).2 hv)) v)
    (le_of_ball (fun _ => L.exists_gauge_eq) (fun _ hv => (h _).1 (mem_iff_gauge.2 hv)) v)

theorem gauge_injective : Function.Injective (gauge : Lattice R K V → UltraNorm K V) :=
  fun _ _ h => Lattice.ext fun v => by rw [mem_iff_gauge, mem_iff_gauge, h]

theorem gauge_equiv_smul (g : V ≃ₗ[K] V) (L : Lattice R K V) : (g • L).gauge = g • L.gauge :=
  gauge_eq (fun _ hv => L.exists_gauge_eq (by simpa using hv)) fun _ =>
    mem_equiv_smul.trans mem_iff_gauge

theorem gauge_units_smul (a : Kˣ) (L : Lattice R K V) (v : V) :
    (a • L).gauge v = ‖(a : K)‖⁻¹ * L.gauge v := by
  have : a • L = LinearEquiv.smulOfUnit a • L := Lattice.ext fun v => by
    rw [mem_units_smul, mem_equiv_smul]
    rfl
  rw [this, gauge_equiv_smul, ← norm_inv, ← UltraNorm.map_smul, ← Units.val_inv_eq_inv_val]
  rfl

theorem mem_units_smul_iff_gauge {a : Kˣ} {L : Lattice R K V} {v : V} :
    v ∈ (a • L).1 ↔ L.gauge v ≤ ‖(a : K)‖ := by
  rw [mem_iff_gauge, gauge_units_smul, inv_mul_le_iff₀ (by simp), mul_one]

private theorem gauge_ofBasis [Finite ι] (b : Basis ι K V) :
    (ofBasis R b).gauge = UltraNorm.ofBasis b 1 fun _ => one_pos :=
  gauge_eq (fun _ => exists_ofBasis_eq b) fun v => by
    simp [mem_ofBasis, (UltraNorm.isOrthogonal_ofBasis _ _ _).le_iff zero_le_one]

private theorem isOrthogonal_gauge_ofBasis [Finite ι] (b : Basis ι K V) :
    (ofBasis R b).gauge.IsOrthogonal b :=
  gauge_ofBasis (R := R) b ▸ UltraNorm.isOrthogonal_ofBasis b _ _

@[simp] theorem gauge_ofBasis_basis [Finite ι] (b : Basis ι K V) (i : ι) :
    (ofBasis R b).gauge (b i) = 1 := by
  simp [gauge_ofBasis]

theorem toClass_eq_iff_gauge {L L' : Lattice R K V} :
    L.toClass = L'.toClass ↔ ∃ c : ℝ, ∀ v, L.gauge v = c * L'.gauge v := by
  refine toClass_eq_iff.trans ⟨fun ⟨a, h⟩ => ⟨_, h ▸ gauge_units_smul a L'⟩, fun ⟨c, h⟩ => ?_⟩
  by_cases hV : ∃ v : V, v ≠ 0
  · obtain ⟨v, hv⟩ := hV
    obtain ⟨a, ha⟩ := L.exists_gauge_eq hv
    obtain ⟨a', ha'⟩ := L'.exists_gauge_eq hv
    refine ⟨a' / a, gauge_injective (UltraNorm.ext fun w => ?_)⟩
    have := h v
    rw [ha, ha'] at this
    rw [gauge_units_smul, h w, Units.val_div_eq_div_val, norm_div, inv_div, this,
      mul_div_cancel_right₀ _ (by simp)]
  · push Not at hV
    exact ⟨1, Lattice.ext fun v => by simp [hV v]⟩

theorem isOrthogonal_gauge_iff [Finite ι] {b : Basis ι K V} {L : Lattice R K V} :
    L.gauge.IsOrthogonal b ↔ ∃ c : ι → Kˣ, ofBasis R (b.unitsSMul c) = L := by
  refine ⟨fun h => ?_, ?_⟩
  · choose c hc using fun i => L.exists_gauge_eq (b.ne_zero i)
    refine ⟨c⁻¹, gauge_injective ((isOrthogonal_gauge_ofBasis _).ext (h.unitsSMul _) fun i => ?_)⟩
    rw [gauge_ofBasis_basis]
    simp [Basis.unitsSMul_apply, Units.smul_def, UltraNorm.map_smul, hc]
  · rintro ⟨c, rfl⟩
    exact (UltraNorm.isOrthogonal_unitsSMul c).1 (isOrthogonal_gauge_ofBasis _)

theorem exists_toClass_eq_iff [Finite ι] {b : Basis ι K V} {L : Lattice R K V} :
    (∃ c : ι → Kˣ, (ofBasis R (b.unitsSMul c)).toClass = L.toClass) ↔ L.gauge.IsOrthogonal b := by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun h => (isOrthogonal_gauge_iff.1 h).imp fun _ => congrArg _⟩
  obtain ⟨a, ha⟩ := toClass_eq_iff.1 hc.symm
  have := (isOrthogonal_gauge_iff (R := R) (b := b)).2 ⟨c, rfl⟩
  refine UltraNorm.isOrthogonal_iff.2 fun v i => ?_
  rw [← ha, gauge_units_smul, gauge_units_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (this.repr_le v i) (by positivity)

theorem exists_ball [Finite ι] {x : UltraNorm K V} {b : Basis ι K V} (hb : x.IsOrthogonal b)
    {t : ℝ} (ht : 0 < t) :
    ∃ c : ι → Kˣ, ∀ v, v ∈ (ofBasis R (b.unitsSMul c)).1 ↔ x v ≤ t := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ := generates_of_irreducible (K := K) hπ
  have h₁ := (one_lt_inv₀ hϖ.pos).2 hϖ.lt_one
  choose m hm using fun i => exists_mem_Ico_zpow (div_pos ht (x.basis_pos b i)) h₁
  refine ⟨fun i => (Units.mk0 _ hϖ.ne_zero)⁻¹ ^ m i, fun v => ?_⟩
  rw [mem_ofBasis, hb.le_iff ht.le]
  refine forall_congr' fun i => ?_
  rw [Basis.repr_unitsSMul, ← le_div_iff₀ (x.basis_pos b i), Units.smul_def, smul_eq_mul, norm_mul,
    Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (Units.ne_zero _)), mul_one,
    Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_inv_eq_inv_val, norm_inv, Units.val_mk0]
  refine ⟨fun h => h.trans (hm i).1, fun h => ?_⟩
  rcases eq_or_ne (b.repr v i) 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  · obtain ⟨k, hk⟩ := hϖ.exists_zpow _ h0
    rw [hk, ← neg_neg k, zpow_neg, ← inv_zpow] at h ⊢
    exact zpow_le_zpow_right₀ h₁.le (Int.lt_add_one_iff.1
      ((zpow_lt_zpow_iff_right₀ h₁).1 (h.trans_lt (hm i).2)))

end Lattice

end Science.Buildings
