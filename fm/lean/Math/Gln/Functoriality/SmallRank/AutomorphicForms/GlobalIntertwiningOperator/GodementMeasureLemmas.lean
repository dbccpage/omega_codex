import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Prod
open MeasureTheory Filter Set
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace SymplecticTransfer.GodementMeasure
section char
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul H] {μ : Measure H}
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {Γ : Subgroup H} [Countable Γ] {D : Set H}
theorem fd_right (hD : IsFundamentalDomain Γ D μ) {f : H → ℝ≥0∞} (hf : ∀ γ : Γ, ∀ x, f (γ.1 * x) = f x)
    (h : H) : ∫⁻ x in D, f (x * h) ∂μ = ∫⁻ x in D, f x ∂μ := by
  have h2 : IsFundamentalDomain Γ ((Equiv.mulRight h) '' D) μ :=
    hD.image_of_equiv (Equiv.mulRight h) (measurePreserving_mul_right μ h⁻¹).quasiMeasurePreserving
      (Equiv.refl _) fun γ x => (mul_assoc _ _ _)
  rw [← h2.setLIntegral_eq hD f hf]
  exact (measurePreserving_mul_right μ h).setLIntegral_comp_emb (measurableEmbedding_mulRight h) f D
theorem char_triv (hD : IsFundamentalDomain Γ D μ) (h0 : μ ≠ 0) (h1 : μ D ≠ ∞) {χ : H → ℝ≥0∞}
    (hm : Measurable χ) (hz : ∀ x, χ x ≠ 0) (ht : ∀ x, χ x ≠ ∞) (hmul : ∀ x y, χ (x * y) = χ x * χ y)
    (hΓ : ∀ γ : Γ, χ γ.1 = 1) (h : H) : χ h = 1 := by
  have key : ∀ h, ¬ 1 < χ h := fun h hh => by
    have e := fd_right hD (f := fun x => (1 + χ x)⁻¹) (fun γ x => by rw [hmul, hΓ, one_mul]) h
    have hb : ∀ g : H → ℝ≥0∞, ∫⁻ x in D, (1 + g x)⁻¹ ∂μ ≠ ∞ := fun g =>
      ne_top_of_le_ne_top h1 ((lintegral_mono fun x => ENNReal.inv_le_one.2 le_self_add).trans (by simp))
    refine (lintegral_strict_mono (μ := μ.restrict D) ?_ (by fun_prop) (hb _) (.of_forall fun x => ?_)).ne e
    · exact fun e => hD.measure_ne_zero h0 (by simpa using e)
    · refine ENNReal.inv_lt_inv.2 (ENNReal.add_lt_add_left ENNReal.one_ne_top ?_)
      rw [hmul]
      simpa using ENNReal.mul_lt_mul_right (hz x) (ht x) hh
  have one : χ 1 = 1 := hΓ 1
  rcases lt_trichotomy (χ h) 1 with l | l | l
  · refine absurd ?_ (key h⁻¹)
    by_contra hc
    have := hmul h h⁻¹
    rw [mul_inv_cancel, one] at this
    exact absurd this (((mul_le_mul_right (not_lt.1 hc) _).trans_lt (by simpa using l)).ne')
  · exact l
  · exact absurd l (key h)
theorem map_triv (hD : IsFundamentalDomain Γ D μ) (h0 : μ ≠ 0) (h1 : μ D ≠ ∞) {U : Type} [MeasurableSpace U]
    {ν : Measure U} [SFinite ν] {V : Set U} (hV : MeasurableSet V) (v0 : ν V ≠ 0) (v1 : ν V ≠ ∞)
    {c : H → U → U} (hc : Measurable (Function.uncurry c)) (hmul : ∀ x y u, c (x * y) u = c x (c y u))
    (hs : ∀ x, ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ∞ ∧ ν.map (c x) = a • ν) (hΓ : ∀ γ : Γ, ν.map (c γ.1) = ν) (h : H) :
    ν.map (c h) = ν := by
  choose a a0 a1 ha using hs
  have hcx : ∀ x, Measurable (c x) := fun x => hc.of_uncurry_left
  have inj : ∀ s t : ℝ≥0∞, s • ν = t • ν → s = t := fun s t e =>
    (ENNReal.mul_left_inj v0 v1).1 (by simpa using congrArg (fun m : Measure U => m V) e)
  have hm : Measurable a := by
    have : a = fun x => ν (Prod.mk x ⁻¹' (Function.uncurry c ⁻¹' V)) * (ν V)⁻¹ := funext fun x => by
      have := congrArg (fun m : Measure U => m V) (ha x)
      simp only [Measure.map_apply (hcx x) hV, Measure.smul_apply, smul_eq_mul] at this
      rw [show Prod.mk x ⁻¹' (Function.uncurry c ⁻¹' V) = c x ⁻¹' V from rfl, this, mul_assoc,
        ENNReal.mul_inv_cancel v0 v1, mul_one]
    rw [this]
    exact (measurable_measure_prodMk_left (hc hV)).mul_const _
  rw [ha, char_triv hD h0 h1 hm a0 a1 (fun x y => inj _ _ ?_) (fun γ => inj _ _ ?_) h, one_smul]
  · rw [← ha, show c (x * y) = c x ∘ c y from funext (hmul x y), ← Measure.map_map (hcx x) (hcx y), ha y,
      Measure.map_smul _ (hcx x).aemeasurable, ha x, smul_smul, mul_comm]
  · rw [← ha, hΓ, one_smul]
end char
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
theorem core (μ : Measure G) [μ.IsMulLeftInvariant] [SFinite μ] {P : Type} [MeasurableSpace P]
    (π : Measure P) [SFinite π] {q : P → G} (hq : Measurable q) {h : G → ℝ≥0∞} (hh : Measurable h)
    {A : ℝ≥0∞} (hA : ∀ y, ∫⁻ p, h (q p * y) ∂π ≤ A) {W Y : Set G} (hW : MeasurableSet W)
    (hY : MeasurableSet Y) {κ : ℝ≥0∞} (hκ : ∀ y ∈ Y, κ ≤ π {p | (q p)⁻¹ * y ∈ W}) :
    κ * ∫⁻ y in Y, h y ∂μ ≤ A * μ W := by
  have hI : Measurable (W.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator hW
  calc _ = ∫⁻ y in Y, κ * h y ∂μ := (lintegral_const_mul _ hh).symm
    _ ≤ ∫⁻ y in Y, ∫⁻ p, h y * W.indicator 1 ((q p)⁻¹ * y) ∂π ∂μ := by
      refine setLIntegral_mono' hY fun y hy => ?_
      rw [lintegral_const_mul _ (by fun_prop), mul_comm]
      refine mul_le_mul_right ((hκ y hy).trans (le_of_eq ?_)) _
      exact (lintegral_indicator_one (hW.preimage (by fun_prop : Measurable fun p => (q p)⁻¹ * y))).symm
    _ ≤ ∫⁻ y, ∫⁻ p, h y * W.indicator 1 ((q p)⁻¹ * y) ∂π ∂μ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ p, ∫⁻ y, h y * W.indicator 1 ((q p)⁻¹ * y) ∂μ ∂π :=
      lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    _ = ∫⁻ p, ∫⁻ y, h (q p * y) * W.indicator 1 y ∂μ ∂π := by
      refine lintegral_congr fun p => ?_
      rw [← lintegral_mul_left_eq_self _ (q p)]; simp
    _ = ∫⁻ y, ∫⁻ p, h (q p * y) * W.indicator 1 y ∂π ∂μ :=
      lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    _ ≤ ∫⁻ y, A * W.indicator 1 y ∂μ := lintegral_mono fun y => by
      rw [lintegral_mul_const _ (by fun_prop)]; exact mul_le_mul_left (hA y) _
    _ = _ := by rw [lintegral_const_mul _ hI, lintegral_indicator_one hW]
theorem unfold {M U : Type} [Group M] [MeasurableSpace M] [MeasurableMul M] [Group U] [MeasurableSpace U]
    [MeasurableMul U] {α : Measure M} [α.IsMulLeftInvariant] [SFinite α] {ν : Measure U}
    [ν.IsMulLeftInvariant] [SFinite ν] {Γ : Subgroup M} [Countable Γ] {Δ : Subgroup U} [Countable Δ]
    {D : Set M} {E : Set U} (hD : IsFundamentalDomain Γ D α) (hE : IsFundamentalDomain Δ E ν)
    {i : M →* G} {j : U →* G} (hi : Measurable i) (hj : Measurable j) {c : M → U → U}
    (hc : ∀ m, Measurable (c m)) (hcm : ∀ m u, i m * j u = j (c m u) * i m) (hν : ∀ m, ν.map (c m) = ν)
    {h : G → ℝ≥0∞} (hh : Measurable h) {N : ℝ≥0∞}
    (hN : ∀ y, ∑' p : Γ × Δ, h (i p.1.1 * j p.2.1 * y) ≤ N) (y : G) :
    ∫⁻ p, h (i p.1 * j p.2 * y) ∂α.prod ν ≤ N * ν E * α D := by
  rw [lintegral_prod _ (Measurable.aemeasurable (by fun_prop)), hD.lintegral_eq_tsum'',
    ← lintegral_tsum fun γ => Measurable.aemeasurable
      (Measurable.lintegral_prod_right (f := fun m u => h (i (γ • m) * j u * y))
        (by simp only [Subgroup.smul_def, smul_eq_mul, map_mul]; fun_prop)), ← setLIntegral_const]
  refine lintegral_mono fun m => ?_
  have e : ∀ γ : Γ, ∫⁻ u, h (i (γ • m) * j u * y) ∂ν =
      ∑' δ : Δ, ∫⁻ u in E, h (i γ.1 * j δ.1 * (j u * i m * y)) ∂ν := fun γ => by
    have : ∀ u, i (γ • m) * j u * y = i γ.1 * j (c m u) * i m * y := fun u => by
      rw [Subgroup.smul_def, smul_eq_mul, map_mul, mul_assoc _ (i m), hcm, ← mul_assoc]
    simp only [this]
    rw [← lintegral_map (f := fun u => h (i γ.1 * j u * i m * y)) (by fun_prop) (hc m), hν,
      hE.lintegral_eq_tsum'']
    simp only [Subgroup.smul_def, smul_eq_mul, map_mul, mul_assoc]
  simp only [e]
  rw [← ENNReal.tsum_prod, ← lintegral_tsum fun p => Measurable.aemeasurable (by fun_prop),
    ← setLIntegral_const]
  exact lintegral_mono fun u => hN _
end SymplecticTransfer.GodementMeasure
