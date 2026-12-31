import Mathlib
section
open MeasureTheory Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Cl
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]

def cnt (Γ : Subgroup G) (A : Set G) (x : G) : ℝ≥0∞ := ∑' γ : Γ, A.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * x)

theorem map_l (μ : Measure G) [μ.IsHaarMeasure] (g : G) : Measure.map (fun x => g * x) μ = μ :=
  Measure.IsMulLeftInvariant.map_mul_left_eq_self g

theorem aemeasurable_mul_left (μ : Measure G) [μ.IsHaarMeasure] (g : G) (hae : ∀ g : G, AEMeasurable (fun x => g * x) μ) : AEMeasurable (fun x => g * x) μ :=
  hae g

theorem aemeasurable_indicator_mul_left (μ : Measure G) [μ.IsHaarMeasure] {A : Set G} (hA : MeasurableSet A) (g : G)
    (hae : ∀ g : G, AEMeasurable (fun x => g * x) μ) :
    AEMeasurable (fun x => A.indicator (fun _ => (1 : ℝ≥0∞)) (g * x)) μ :=
  (measurable_const.indicator hA).comp_aemeasurable (aemeasurable_mul_left μ g hae)

theorem aemeasurable_count (μ : Measure G) [μ.IsHaarMeasure] (Γ : Subgroup G) [Countable Γ] {A : Set G} (hA : MeasurableSet A)
    (hae : ∀ g : G, AEMeasurable (fun x => g * x) μ) :
    AEMeasurable (cnt Γ A) μ := AEMeasurable.tsum fun γ => aemeasurable_indicator_mul_left μ hA γ.1 hae

variable {α : G → ℝ}

theorem unfoldA (μ : Measure G) [μ.IsHaarMeasure] (Γ : Subgroup G) [Countable Γ] (hm : Measurable α) (h0 : ∀ m, 0 ≤ α m)
    (h1 : ∀ m, HasSum (fun γ : Γ => α (γ.1 * m)) 1) {A : Set G} (hA : MeasurableSet A)
    (hae : ∀ g : G, AEMeasurable (fun x => g * x) μ) :
    ∫⁻ x, ENNReal.ofReal (α x) * cnt Γ A x ∂μ = μ A := by
  have hα : ∀ g : G, AEMeasurable (fun y => ENNReal.ofReal (α (g * y))) μ := fun g =>
    (ENNReal.measurable_ofReal.comp hm).comp_aemeasurable (aemeasurable_mul_left μ g hae)
  have hi : AEMeasurable (fun y => A.indicator (fun _ => (1 : ℝ≥0∞)) y) μ :=
    (measurable_const.indicator hA).aemeasurable
  have key : ∀ γ : Γ, ∫⁻ x, ENNReal.ofReal (α x) * A.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * x) ∂μ =
      ∫⁻ y, ENNReal.ofReal (α (γ.1⁻¹ * y)) * A.indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ := by
    intro γ
    have hmap := map_l μ γ.1
    have hf : AEMeasurable (fun y => ENNReal.ofReal (α (γ.1⁻¹ * y)) * A.indicator (fun _ => (1 : ℝ≥0∞)) y) μ :=
      (hα _).mul hi
    conv_rhs => rw [← hmap]
    rw [lintegral_map' (by rwa [hmap]) (aemeasurable_mul_left μ _ hae)]
    simp
  have hs : ∀ y, ∑' γ : Γ, ENNReal.ofReal (α (γ.1⁻¹ * y)) = 1 := by
    intro y
    have e := (Equiv.inv Γ).tsum_eq (fun γ : Γ => ENNReal.ofReal (α (γ.1 * y)))
    have e2 : ∑' γ : Γ, ENNReal.ofReal (α (γ.1 * y)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => h0 _) (h1 y).summable, (h1 y).tsum_eq, ENNReal.ofReal_one]
    rw [← e2, ← e]
    rfl
  calc ∫⁻ x, ENNReal.ofReal (α x) * cnt Γ A x ∂μ
      = ∫⁻ x, ∑' γ : Γ, ENNReal.ofReal (α x) * A.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * x) ∂μ := by
        simp_rw [cnt, ENNReal.tsum_mul_left]
    _ = ∑' γ : Γ, ∫⁻ x, ENNReal.ofReal (α x) * A.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * x) ∂μ :=
        lintegral_tsum fun γ => (ENNReal.measurable_ofReal.comp hm).aemeasurable.mul (aemeasurable_indicator_mul_left μ hA γ.1 hae)
    _ = ∑' γ : Γ, ∫⁻ y, ENNReal.ofReal (α (γ.1⁻¹ * y)) * A.indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ := tsum_congr key
    _ = ∫⁻ y, ∑' γ : Γ, ENNReal.ofReal (α (γ.1⁻¹ * y)) * A.indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ :=
        (lintegral_tsum fun γ => (hα _).mul hi).symm
    _ = ∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.tsum_mul_right, hs y, one_mul]
    _ = μ A := by rw [lintegral_indicator hA]; simp

theorem cnt_le (Γ : Subgroup G) {U A : Set G} {x γ1 : G} (h1 : γ1 ∈ Γ)
    (hs : ∀ u ∈ U, ∀ v ∈ U, γ1 * x * (u * v⁻¹) ∈ A) :
    ENNReal.ofReal (∑' γ : Γ, U.indicator (fun _ => (1 : ℝ)) (x⁻¹ * γ.1 * x)) ≤ cnt Γ A x := by
  by_cases hne : ∃ γ0 : Γ, x⁻¹ * γ0.1 * x ∈ U
  · obtain ⟨γ0, h0⟩ := hne
    by_cases hsum : Summable fun γ : Γ => U.indicator (fun _ => (1 : ℝ)) (x⁻¹ * γ.1 * x)
    · rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _) hsum]
      let δ : Γ → Γ := fun γ => ⟨γ1, h1⟩ * γ * γ0⁻¹
      have hδ : Function.Injective δ := fun a b e => by
        simpa [δ] using e
      refine le_trans (ENNReal.tsum_le_tsum fun γ => ?_)
        (ENNReal.tsum_comp_le_tsum_of_injective hδ fun d : Γ => A.indicator (fun _ => (1 : ℝ≥0∞)) (d.1 * x))
      by_cases hγ : x⁻¹ * γ.1 * x ∈ U
      · have hm : (δ γ).1 * x ∈ A := by
          have := hs _ hγ _ h0
          have e : (δ γ).1 * x = γ1 * x * (x⁻¹ * γ.1 * x * (x⁻¹ * γ0.1 * x)⁻¹) := by
            simp only [δ, Subgroup.coe_mul, Subgroup.coe_inv]
            group
          rwa [e]
        simp [indicator_of_mem hγ, indicator_of_mem hm]
      · simp [indicator_of_notMem hγ]
    · rw [tsum_eq_zero_of_not_summable hsum]; simp
  · have : ∀ γ : Γ, U.indicator (fun _ => (1 : ℝ)) (x⁻¹ * γ.1 * x) = 0 := fun γ =>
      indicator_of_notMem (fun h => hne ⟨γ, h⟩) _
    simp [this]

theorem bound (μ : Measure G) [μ.IsHaarMeasure] (Γ : Subgroup G) [Countable Γ] (hm : Measurable α) (h0 : ∀ m, 0 ≤ α m)
    (h1 : ∀ m, HasSum (fun γ : Γ => α (γ.1 * m)) 1) {U C : Set G} (hU : IsCompact U) (hC : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (s : Finset G) (f : G → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      (∀ x, f x ≠ 0 → ∃ γ ∈ Γ, ∃ y ∈ s, ∃ c ∈ C, γ * x = y * c) →
      ∫ x, α x * f x * ∑' γ : Γ, U.indicator (fun _ => (1 : ℝ)) (x⁻¹ * γ.1 * x) ∂μ ≤ M * s.card := by
  classical
  by_cases hae : ∀ g : G, AEMeasurable (fun x => g * x) μ
  swap
  · obtain ⟨a, ha⟩ : ∃ a, μ = Measure.dirac a := by
      obtain ⟨g, hn⟩ := not_forall.1 hae
      have hz : μ ≠ 0 := fun e => by
        have : (0 : ℝ≥0∞) < μ univ := isOpen_univ.measure_pos μ univ_nonempty
        rw [e] at this
        simp at this
      have h := map_l μ g
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hn hz] at h
      exact ⟨_, h.symm⟩
    have a1 : ∀ x, α x ≤ 1 := fun x => by
      simpa using le_hasSum (h1 x) 1 fun _ _ => h0 _
    rw [ha]
    have S0 : ∀ x : G, 0 ≤ ∑' γ : Γ, U.indicator (fun _ => (1 : ℝ)) (x⁻¹ * γ.1 * x) :=
      fun x => tsum_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
    refine ⟨_, S0 a, fun s f f0 f1 hcov => ?_⟩
    by_cases hg : AEStronglyMeasurable
        (fun x => α x * f x * ∑' γ : Γ, U.indicator (fun _ => (1 : ℝ)) (x⁻¹ * γ.1 * x)) (Measure.dirac a)
    swap
    · rw [integral_non_aestronglyMeasurable hg]
      exact mul_nonneg (S0 a) (Nat.cast_nonneg _)
    have hv : α a * f a * ∑' γ : Γ, U.indicator (fun _ => (1 : ℝ)) (a⁻¹ * γ.1 * a) = hg.mk _ a := by
      by_contra hne
      have h2 := ae_iff.1 hg.ae_eq_mk
      rw [Measure.dirac_apply_of_mem (by exact hne)] at h2
      exact one_ne_zero h2
    rw [integral_congr_ae hg.ae_eq_mk, integral_dirac' _ _ hg.stronglyMeasurable_mk, ← hv]
    by_cases hf : f a = 0
    · rw [hf, mul_zero, zero_mul]
      exact mul_nonneg (S0 a) (Nat.cast_nonneg _)
    obtain ⟨-, -, y, hy, -⟩ := hcov a hf
    have c1 : (1 : ℝ) ≤ s.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨y, hy⟩)
    exact (mul_le_of_le_one_left (S0 a) (mul_le_one₀ (a1 a) (f0 a) (f1 a))).trans
      (le_mul_of_one_le_right (S0 a) c1)
  set C2 : Set G := C * (U * U⁻¹) with hC2
  have cC2 : IsCompact C2 := hC.mul (hU.mul hU.inv)
  have fin : μ C2 ≠ ∞ := cC2.measure_lt_top.ne
  refine ⟨(μ C2).toReal, ENNReal.toReal_nonneg, fun s f f0 f1 hcov => ?_⟩
  let B : G → Set G := fun y => (fun c => y * c) '' C2
  let A : G → Set G := fun y => toMeasurable μ (B y)
  have hA : ∀ y, MeasurableSet (A y) := fun y => measurableSet_toMeasurable _ _
  have μA : ∀ y, μ (A y) ≤ μ C2 := by
    intro y
    rw [measure_toMeasurable]
    have hsub : B y ⊆ (fun x => y⁻¹ * x) ⁻¹' toMeasurable μ C2 := by
      rintro _ ⟨c, hc, rfl⟩
      simpa using subset_toMeasurable μ C2 hc
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply_of_aemeasurable (aemeasurable_mul_left μ _ hae) (measurableSet_toMeasurable _ _), map_l,
      measure_toMeasurable]
  let S : G → ℝ := fun x => ∑' γ : Γ, U.indicator (fun _ => (1 : ℝ)) (x⁻¹ * γ.1 * x)
  have S0 : ∀ x, 0 ≤ S x := fun x => tsum_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have g0 : ∀ x, 0 ≤ α x * f x * S x := fun x => mul_nonneg (mul_nonneg (h0 x) (f0 x)) (S0 x)
  have hpt : ∀ x, ENNReal.ofReal (α x * f x * S x) ≤ ∑ y ∈ s, ENNReal.ofReal (α x) * cnt Γ (A y) x := by
    intro x
    by_cases hf : f x = 0
    · simp [hf]
    obtain ⟨γ, hγ, y, hy, c, hc, e⟩ := hcov x hf
    have hle : ENNReal.ofReal (S x) ≤ cnt Γ (A y) x := cnt_le Γ hγ fun u hu v hv => by
      refine subset_toMeasurable μ (B y) ⟨c * (u * v⁻¹), ?_, ?_⟩
      · exact Set.mul_mem_mul hc (Set.mul_mem_mul hu (Set.inv_mem_inv.2 hv))
      · simp only [e, mul_assoc]
    calc ENNReal.ofReal (α x * f x * S x)
        = ENNReal.ofReal (α x) * ENNReal.ofReal (f x) * ENNReal.ofReal (S x) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (h0 x) (f0 x)), ENNReal.ofReal_mul (h0 x)]
      _ ≤ ENNReal.ofReal (α x) * 1 * cnt Γ (A y) x := by
          gcongr
          exact ENNReal.ofReal_le_one.2 (f1 x)
      _ = ENNReal.ofReal (α x) * cnt Γ (A y) x := by rw [mul_one]
      _ ≤ _ := Finset.single_le_sum (f := fun y => ENNReal.ofReal (α x) * cnt Γ (A y) x) (fun _ _ => bot_le) hy
  by_cases hg : AEStronglyMeasurable (fun x => α x * f x * S x) μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall g0) hg]
    have hl : ∫⁻ x, ENNReal.ofReal (α x * f x * S x) ∂μ ≤ s.card * μ C2 := by
      calc _ ≤ ∫⁻ x, ∑ y ∈ s, ENNReal.ofReal (α x) * cnt Γ (A y) x ∂μ := lintegral_mono hpt
        _ = ∑ y ∈ s, ∫⁻ x, ENNReal.ofReal (α x) * cnt Γ (A y) x ∂μ := lintegral_finsetSum' _ fun y _ =>
            (ENNReal.measurable_ofReal.comp hm).aemeasurable.mul (aemeasurable_count μ Γ (hA y) hae)
        _ = ∑ y ∈ s, μ (A y) := Finset.sum_congr rfl fun y _ => unfoldA μ Γ hm h0 h1 (hA y) hae
        _ ≤ ∑ y ∈ s, μ C2 := Finset.sum_le_sum fun y _ => μA y
        _ = _ := by simp
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) hl
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
    linarith
  · rw [integral_non_aestronglyMeasurable hg]
    exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
end TwistedTraceFormula.C.Cl
end
end
section
open MeasureTheory Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Cv
open TwistedTraceFormula.C.Cl
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]

theorem vol (μ : Measure G) [μ.IsHaarMeasure] (Γ : Subgroup G) [Countable Γ] {α : G → ℝ} (hm : Measurable α) (h0 : ∀ m, 0 ≤ α m)
    (h1 : ∀ m, HasSum (fun γ : Γ => α (γ.1 * m)) 1) {C : Set G} (hC : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (s : Finset G) (f : G → ℝ≥0∞) (Bd : ℝ≥0∞), (∀ x, f x ≤ Bd) →
      (∀ x, f x ≠ 0 → ∃ γ ∈ Γ, ∃ y ∈ s, ∃ c ∈ C, γ * x = y * c) →
      ∫⁻ x, ENNReal.ofReal (α x) * f x ∂μ ≤ Bd * (s.card * ENNReal.ofReal M) := by
  classical
  by_cases hal : ∀ g : G, AEMeasurable (fun x => g * x) μ
  swap
  · obtain ⟨a, ha⟩ : ∃ a, μ = Measure.dirac a := by
      obtain ⟨g, hn⟩ := not_forall.1 hal
      have hz : μ ≠ 0 := fun e => by
        have : (0 : ℝ≥0∞) < μ univ := isOpen_univ.measure_pos μ univ_nonempty
        rw [e] at this
        simp at this
      have h := map_l μ g
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hn hz] at h
      exact ⟨_, h.symm⟩
    have a1 : ∀ x, α x ≤ 1 := fun x => by
      simpa using le_hasSum (h1 x) 1 fun _ _ => h0 _
    rw [ha]
    refine ⟨1, zero_le_one, fun s f Bd hB hcov => ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : ∀ x, f x = 0 := fun x => by
        by_contra hf
        obtain ⟨_, _, y, hy, _⟩ := hcov x hf
        exact Finset.notMem_empty y hy
      simp [this]
    have c1 : (1 : ℝ≥0∞) ≤ s.card := Nat.one_le_cast.2 hs.card_pos
    calc _ ≤ ∫⁻ _, Bd ∂(Measure.dirac a) := lintegral_mono fun x =>
          (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (a1 x))).trans (hB x)
      _ = Bd := by simp
      _ ≤ _ := by
          rw [ENNReal.ofReal_one, mul_one]
          exact le_mul_of_one_le_right' c1
  have fin : μ C ≠ ∞ := hC.measure_lt_top.ne
  refine ⟨(μ C).toReal, ENNReal.toReal_nonneg, fun s f Bd hB hcov => ?_⟩
  rw [ENNReal.ofReal_toReal fin]
  let B : G → Set G := fun y => (fun c => y * c) '' C
  let A : G → Set G := fun y => toMeasurable μ (B y)
  have hA : ∀ y, MeasurableSet (A y) := fun y => measurableSet_toMeasurable _ _
  have μA : ∀ y, μ (A y) ≤ μ C := by
    intro y
    rw [measure_toMeasurable]
    have hsub : B y ⊆ (fun x => y⁻¹ * x) ⁻¹' toMeasurable μ C := by
      rintro _ ⟨c, hc, rfl⟩
      simpa using subset_toMeasurable μ C hc
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply_of_aemeasurable (aemeasurable_mul_left μ _ hal) (measurableSet_toMeasurable _ _), map_l,
      measure_toMeasurable]
  have hpt : ∀ x, ENNReal.ofReal (α x) * f x ≤ Bd * ∑ y ∈ s, ENNReal.ofReal (α x) * cnt Γ (A y) x := by
    intro x
    by_cases hf : f x = 0
    · simp [hf]
    obtain ⟨γ, hγ, y, hy, c, hc, e⟩ := hcov x hf
    have h1c : 1 ≤ cnt Γ (A y) x := by
      have hmem : (⟨γ, hγ⟩ : Γ).1 * x ∈ A y := subset_toMeasurable μ (B y) ⟨c, hc, e.symm⟩
      calc (1 : ℝ≥0∞) = (A y).indicator (fun _ => (1 : ℝ≥0∞)) ((⟨γ, hγ⟩ : Γ).1 * x) := by rw [indicator_of_mem hmem]
        _ ≤ _ := ENNReal.le_tsum (f := fun γ : Γ => (A y).indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * x)) ⟨γ, hγ⟩
    calc ENNReal.ofReal (α x) * f x ≤ ENNReal.ofReal (α x) * Bd := by gcongr; exact hB x
      _ = Bd * (ENNReal.ofReal (α x) * 1) := by rw [mul_one, mul_comm]
      _ ≤ Bd * (ENNReal.ofReal (α x) * cnt Γ (A y) x) := by gcongr
      _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun y => ENNReal.ofReal (α x) * cnt Γ (A y) x) (fun _ _ => bot_le) hy
  have hae : ∀ y, AEMeasurable (fun x => ENNReal.ofReal (α x) * cnt Γ (A y) x) μ := fun y =>
    (ENNReal.measurable_ofReal.comp hm).aemeasurable.mul (aemeasurable_count μ Γ (hA y) hal)
  calc _ ≤ ∫⁻ x, Bd * ∑ y ∈ s, ENNReal.ofReal (α x) * cnt Γ (A y) x ∂μ := lintegral_mono hpt
    _ = Bd * ∫⁻ x, ∑ y ∈ s, ENNReal.ofReal (α x) * cnt Γ (A y) x ∂μ :=
        lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun y _ => hae y)
    _ = Bd * ∑ y ∈ s, ∫⁻ x, ENNReal.ofReal (α x) * cnt Γ (A y) x ∂μ := by
        rw [lintegral_finsetSum' _ fun y _ => hae y]
    _ = Bd * ∑ y ∈ s, μ (A y) := by
        congr 1
        exact Finset.sum_congr rfl fun y _ => unfoldA μ Γ hm h0 h1 (hA y) hal
    _ ≤ Bd * ∑ y ∈ s, μ C := mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ => μA y)
    _ = _ := by simp
end TwistedTraceFormula.C.Cv
end
end
