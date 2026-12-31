import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.PolyradiusGaussNorm

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries Filter Topology

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {σ τ : Type}

theorem finsupp_prod_one_pow_eq_one (t : σ →₀ ℕ) : t.prod (fun (_ : σ) (n : ℕ) => (1 : ℝ) ^ n) = 1 := by
  simp [Finsupp.prod]

theorem restricted_iff_tendsto_norm_coeff_cofinite (f : MvPowerSeries σ K) :
    IsInUnitTateAlgebra f ↔ Tendsto (fun I : σ →₀ ℕ => ‖coeff I f‖) cofinite (nhds 0) := by
  unfold IsInUnitTateAlgebra IsRestricted
  simp only [finsupp_prod_one_pow_eq_one, mul_one]

theorem norm_coeff_le_unitGaussNorm {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (I : σ →₀ ℕ) : ‖coeff I f‖ ≤ gn f := by
  have := norm_coeff_mul_prod_pow_le_gaussNorm hf I
  simp only [finsupp_prod_one_pow_eq_one, mul_one] at this
  exact this

theorem unitGaussNorm_le_of_norm_coeff_le {f : MvPowerSeries σ K} {b : ℝ} (hb : 0 ≤ b) (h : ∀ I : σ →₀ ℕ, ‖coeff I f‖ ≤ b) :
    gn f ≤ b :=
  gaussNorm_le_of_norm_coeff_mul_prod_pow_le hb fun t => by simpa only [finsupp_prod_one_pow_eq_one, mul_one] using h t

theorem unitGaussNorm_nonneg (f : MvPowerSeries σ K) : 0 ≤ gn f := polyradius_gaussNorm_nonneg _ f

theorem exists_norm_coeff_eq_unitGaussNorm {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) : ∃ I : σ →₀ ℕ, ‖coeff I f‖ = gn f := by
  by_cases hf0 : f = 0
  · refine ⟨0, ?_⟩
    subst hf0
    simp [gn, gaussNorm_zero]
  obtain ⟨t₀, ht₀⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero f).mp hf0
  have hf' := (restricted_iff_tendsto_norm_coeff_cofinite f).mp hf
  have hε : 0 < ‖coeff t₀ f‖ := norm_pos_iff.mpr ht₀
  have hfin : {t | ¬ ‖coeff t f‖ < ‖coeff t₀ f‖}.Finite :=
    Filter.eventually_cofinite.mp (hf'.eventually (gt_mem_nhds hε))
  have hne : (hfin.toFinset).Nonempty := ⟨t₀, by simp⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun t => ‖coeff t f‖) hne
  have hall : ∀ t, ‖coeff t f‖ ≤ ‖coeff m f‖ := by
    intro t
    by_cases ht : ‖coeff t f‖ < ‖coeff t₀ f‖
    · exact ht.le.trans (hmax t₀ (by simp))
    · exact hmax t (by simpa using ht)
  exact ⟨m, le_antisymm (norm_coeff_le_unitGaussNorm hf m) (unitGaussNorm_le_of_norm_coeff_le (norm_nonneg _) hall)⟩

theorem unitGaussNorm_lt_of_norm_coeff_lt {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) {b : ℝ} (h : ∀ I : σ →₀ ℕ, ‖coeff I f‖ < b) :
    gn f < b := by
  obtain ⟨I, hI⟩ := exists_norm_coeff_eq_unitGaussNorm hf
  rw [← hI]; exact h I

theorem eq_zero_of_unitGaussNorm_eq_zero {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (h : gn f = 0) : f = 0 :=
  (gaussNorm_eq_zero_iff _ _ f norm_zero (fun a => norm_nonneg a) (fun x hx => norm_eq_zero.mp hx)
    (fun _ => one_pos) (hasGaussNorm_of_isRestricted hf)).mp h

theorem unitGaussNorm_zero : gn (0 : MvPowerSeries σ K) = 0 := gaussNorm_zero _ _ norm_zero

theorem unitGaussNorm_C (c : K) : gn (C c : MvPowerSeries σ K) = ‖c‖ := by
  classical
  have hR : IsInUnitTateAlgebra (C c : MvPowerSeries σ K) := isRestricted_C _ c
  refine le_antisymm (unitGaussNorm_le_of_norm_coeff_le (norm_nonneg c) fun I => ?_) ?_
  · rw [coeff_C]; split_ifs <;> simp
  · have := norm_coeff_le_unitGaussNorm hR 0
    simpa using this

theorem unitGaussNorm_one : gn (1 : MvPowerSeries σ K) = 1 := by
  rw [← map_one (C (σ := σ) (R := K)), unitGaussNorm_C, norm_one]

theorem unitGaussNorm_X (i : σ) : gn (X i : MvPowerSeries σ K) = 1 := by
  classical
  have hR : IsInUnitTateAlgebra (X i : MvPowerSeries σ K) := by
    rw [X_def]; exact isRestricted_monomial _ _ _
  refine le_antisymm (unitGaussNorm_le_of_norm_coeff_le zero_le_one fun I => ?_) ?_
  · rw [coeff_X]; split_ifs <;> simp
  · have := norm_coeff_le_unitGaussNorm hR (Finsupp.single i 1)
    simpa [coeff_X] using this

theorem unitGaussNorm_neg (f : MvPowerSeries σ K) : gn (-f) = gn f :=
  gaussNorm_neg _ _ (fun x => norm_neg x) f

theorem unitGaussNorm_add_le_max {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) :
    gn (f + h) ≤ max (gn f) (gn h) :=
  gaussNorm_add_le_max _ _ f h (fun _ => zero_le_one) (fun a => norm_nonneg a)
    (IsUltrametricDist.isNonarchimedean_norm) (hasGaussNorm_of_isRestricted hf) (hasGaussNorm_of_isRestricted hh)

theorem unitGaussNorm_C_mul (c : K) (f : MvPowerSeries σ K) : gn (C c * f) = ‖c‖ * gn f := by
  unfold gn gaussNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  congr 1
  funext t
  dsimp only
  rw [coeff_C_mul, norm_mul, mul_assoc]

theorem unitGaussNorm_mul_le {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) :
    gn (f * h) ≤ gn f * gn h := polyradius_gaussNorm_mul_le (fun _ => one_pos) hf hh

theorem restrictedSeries_zero : IsInUnitTateAlgebra (0 : MvPowerSeries σ K) := isRestricted_zero _
theorem restrictedSeries_one : IsInUnitTateAlgebra (1 : MvPowerSeries σ K) := isRestricted_one _
theorem restrictedSeries_C (c : K) : IsInUnitTateAlgebra (C c : MvPowerSeries σ K) := isRestricted_C _ c
theorem restrictedSeries_monomial (I : σ →₀ ℕ) (c : K) : IsInUnitTateAlgebra (monomial I c : MvPowerSeries σ K) :=
  isRestricted_monomial _ I c
theorem restrictedSeries_X (i : σ) : IsInUnitTateAlgebra (X i : MvPowerSeries σ K) := by
  rw [X_def]; exact isRestricted_monomial _ _ _
theorem restrictedSeries_add {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) : IsInUnitTateAlgebra (f + h) :=
  isRestricted.add _ hf hh
theorem restrictedSeries_neg {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) : IsInUnitTateAlgebra (-f) := isRestricted.neg _ hf
theorem restrictedSeries_sub {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) : IsInUnitTateAlgebra (f - h) := by
  rw [sub_eq_add_neg]; exact isRestricted.add _ hf (isRestricted.neg _ hh)
theorem restrictedSeries_mul {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) : IsInUnitTateAlgebra (f * h) :=
  isRestricted.mul _ hf hh
theorem restrictedSeries_pow {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (n : ℕ) : IsInUnitTateAlgebra (f ^ n) :=
  (isRestricted_pow_and_gaussNorm_pow_le (fun _ => one_pos) hf n).1
theorem restrictedSeries_sum {ι : Type} (s : Finset ι) {f : ι → MvPowerSeries σ K} (hf : ∀ i ∈ s, IsInUnitTateAlgebra (f i)) :
    IsInUnitTateAlgebra (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using restrictedSeries_zero
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact restrictedSeries_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
theorem restrictedSeries_coe_mvPolynomial (P : MvPolynomial σ K) : IsInUnitTateAlgebra (P : MvPowerSeries σ K) := by
  rw [restricted_iff_tendsto_norm_coeff_cofinite]
  refine tendsto_nhds_of_eventually_eq ?_
  refine (P.support.finite_toSet.subset fun I hI => ?_)
  simp only [MvPolynomial.coeff_coe] at hI
  simp only [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0; exact hI (by simp [h0])
theorem unitGaussNorm_sub_le_max {f h : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hh : IsInUnitTateAlgebra h) :
    gn (f - h) ≤ max (gn f) (gn h) := by
  rw [sub_eq_add_neg, ← unitGaussNorm_neg h]; exact unitGaussNorm_add_le_max hf (restrictedSeries_neg hh)
theorem unitGaussNorm_sum_le {ι : Type} (s : Finset ι) {f : ι → MvPowerSeries σ K} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ i ∈ s, IsInUnitTateAlgebra (f i) ∧ gn (f i) ≤ b) : gn (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [unitGaussNorm_zero] using hb
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (unitGaussNorm_add_le_max ha.1 (restrictedSeries_sum s fun i hi => (hs i hi).1)).trans (max_le ha.2 (ih hs))
theorem integralSeries_iff_unitGaussNorm_le_one {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) : HasIntegralCoeffs₃ f ↔ gn f ≤ 1 :=
  ⟨fun h => unitGaussNorm_le_of_norm_coeff_le zero_le_one h, fun h I => (norm_coeff_le_unitGaussNorm hf I).trans h⟩

end

end AbsoluteGrothendieck.UltrametricPolydiscs
