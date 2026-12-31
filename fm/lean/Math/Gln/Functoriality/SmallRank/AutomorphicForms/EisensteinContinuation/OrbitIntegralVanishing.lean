import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Abstract
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.AbstractUnfolding
open MeasureTheory Filter Topology
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.L
open SymplecticTransfer SymplecticTransfer.AbstractUnfolding
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ Δ V : Subgroup H} [Countable Γ] [Countable Δ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SFinite μ] {D : Set H}
theorem fd_meas (hD : IsFundamentalDomain Δ D μ) :
    ∃ D0, MeasurableSet D0 ∧ D0 =ᵐ[μ] D ∧ IsFundamentalDomain Δ D0 μ := by
  have e := hD.nullMeasurableSet.toMeasurable_ae_eq
  refine ⟨_, measurableSet_toMeasurable μ D, e, (measurableSet_toMeasurable μ D).nullMeasurableSet,
    hD.ae_covers.mono fun x ⟨g, h⟩ => ⟨g, subset_toMeasurable _ _ h⟩, fun g g' h => ?_⟩
  have k : ∀ g : Δ, (g • toMeasurable μ D : Set H) =ᵐ[μ] (g • D : Set H) := fun g => by
    rw [← Set.preimage_smul_inv, ← Set.preimage_smul_inv]
    exact (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.preimage_ae_eq e
  exact (hD.aedisjoint h).congr (k g) (k g')
theorem ae_unique (hD : IsFundamentalDomain Δ D μ) : ∀ᵐ z ∂μ, ∃! δ : Δ, δ • z ∈ D := by
  have h2 : ∀ᵐ z ∂μ, ∀ p : Δ × Δ, p.1 ≠ p.2 → ¬ (p.1 • z ∈ D ∧ p.2 • z ∈ D) := ae_all_iff.2 fun p => by
    by_cases e : p.1 = p.2
    · simp [e]
    · have := hD.aedisjoint (inv_injective.ne e)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with z hz _ h
      exact hz ⟨Set.mem_inv_smul_set_iff.2 h.1, Set.mem_inv_smul_set_iff.2 h.2⟩
  filter_upwards [hD.ae_covers, h2] with z ⟨g, hg⟩ h
  exact ⟨g, hg, fun g' hg' => by_contra fun e => h (g', g) e ⟨hg', hg⟩⟩
theorem zero_fd [LocallyCompactSpace V] (hD : IsFundamentalDomain Δ D μ) {ν E} (q : IsQ Δ V ν E)
    (hn : ∀ δ ∈ Δ, ∀ u, u ∈ V ↔ δ * u * δ⁻¹ ∈ V) {f : H → ℂ} (hm : Measurable f)
    (hf : ∀ δ ∈ Δ, ∀ z, f (δ * z) = f z) (hi : IntegrableOn f D μ) (h0 : ∀ y, ∫ e in E, f (e.1 * y) ∂ν = 0) :
    ∫ z in D, f z ∂μ = 0 := by
  obtain ⟨D0, m0, e0, hD0⟩ := fd_meas hD
  rw [← setIntegral_congr_set e0]
  replace hi := hi.congr_set_ae e0
  have := q.1
  have := q.isRight
  have : ν.IsInvInvariant := haar_inv_of_right ν
  obtain ⟨κ, r, hr⟩ := PoincareSeriesBound.exists_repsOf Δ V
  have := hr.countable
  set g := D0.indicator f with hg
  have gm : Measurable g := hm.indicator m0
  have gi : Integrable g μ := (integrable_indicator_iff m0).2 hi
  have U := unfold_int (χ := fun _ => 1) (φ := fun _ => 1) hD0 q.2.1 q.2.2.1 hr gm gi measurable_const
    (by simp) (by simp) (by simp) measurable_const (C := 1) (by simp) (by simp)
  have U2 := unfold_lint hD0 q.2.1 q.2.2.1 hr gm.enorm
  simp only [mul_one, inv_one, integral_const, Measure.real, Measure.restrict_apply_univ, q.2.2.1,
    ENNReal.toReal_one, one_smul] at U
  rw [← integral_indicator m0, ← U]
  refine integral_eq_zero_of_ae ?_
  have a1 := ae_lt_top (Measurable.tsum fun i => (E6.meas_lint (ν := ν) gm.enorm).comp
    (measurable_const_mul (r i))) (U2.trans_ne gi.2.ne)
  have a2 : ∀ᵐ y ∂μ, ∀ᵐ e ∂ν, ∃! δ : Δ, δ • (e.1 * y) ∈ D0 := by
    obtain ⟨B, b1, b2, b3⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_unique hD0))
    have hc : Continuous fun p : H × V => p.2.1 * p.1 := by fun_prop
    have : ∀ᵐ y ∂μ, ∀ᵐ e ∂ν, e.1 * y ∉ B := by
      rw [Measure.ae_ae_comm (p := fun (y : H) (e : V) => e.1 * y ∉ B) (hc.measurable b2.compl)]
      exact ae_of_all _ fun e => (measurePreserving_mul_left μ e.1).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.1 b3)
    filter_upwards [this] with y hy
    filter_upwards [hy] with e he
    exact by_contra fun h => he (b1 h)
  filter_upwards [a1, ae_restrict_of_ae a2] with y h1 h2
  have cm : ∀ δ : H, Measurable fun e : V => g (δ * (e.1 * y)) := fun δ => gm.comp (by fun_prop)
  have tr : ∀ k, ∃ φ : V ≃ₜ V, (∀ u, (φ u).1 = r k * u.1 * (r k)⁻¹) ∧ ν.map φ = ν ∧
      IsFundamentalDomain (Δ.subgroupOf V) (φ '' E) ν := fun k => by
    have q' := q.iso (Γ' := Δ) (conjSubgroupEquiv₂ (r k) (hn _ (hr.1 k))) fun u => conj_mem_iff (hr.1 k) _
    have e := q'.meas_eq q
    exact ⟨(conjSubgroupEquiv₂ (r k) (hn _ (hr.1 k))).toHomeomorph, fun _ => rfl, e, e ▸ q'.2.1⟩
  have l1 : ∀ k, ∫⁻ x, ‖g (x.1 * (r k * y))‖ₑ ∂ν =
      ∑' δ : Δ.subgroupOf V, ∫⁻ e in E, ‖g (δ.1.1 * r k * (e.1 * y))‖ₑ ∂ν := fun k => by
    obtain ⟨φ, p1, p2, p3⟩ := tr k
    rw [p3.lintegral_eq_tsum'']
    refine tsum_congr fun δ => ?_
    conv_lhs => rw [← p2]
    rw [φ.measurableEmbedding.restrict_map, φ.measurableEmbedding.lintegral_map, φ.injective.preimage_image]
    refine lintegral_congr fun e => ?_
    change ‖g (δ.1.1 * (φ e).1 * _)‖ₑ = _
    rw [p1]; simp [mul_assoc]
  have l2 : ∀ k, ∫ x, g (x.1 * (r k * y)) ∂ν =
      ∑' δ : Δ.subgroupOf V, ∫ e in E, g (δ.1.1 * r k * (e.1 * y)) ∂ν := fun k => by
    obtain ⟨φ, p1, p2, p3⟩ := tr k
    rw [p3.integral_eq_tsum'' (fun x => g (x.1 * (r k * y))) ⟨(gm.comp (by fun_prop)).aestronglyMeasurable, (ENNReal.le_tsum k).trans_lt h1⟩]
    refine tsum_congr fun δ => ?_
    conv_lhs => rw [← p2]
    rw [integral_transport]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    change g (δ.1.1 * (φ e).1 * _) = _
    rw [p1]; simp [mul_assoc]
  have fin : ∑' δ : Δ, ∫⁻ e in E, ‖g (δ.1 * (e.1 * y))‖ₑ ∂ν ≠ ∞ := by
    rw [← hr.equiv.tsum_eq, ENNReal.tsum_prod']
    simp only [Function.comp, l1] at h1
    exact h1.ne
  have sm : Summable fun δ : Δ => ∫ e in E, g (δ.1 * (e.1 * y)) ∂ν :=
    E6.summable_of_enorm (fun δ => enorm_integral_le_lintegral_enorm _) fin
  simp only [l2]
  refine (Summable.tsum_prod (f := fun c => ∫ e in E, g ((hr.equiv c).1 * (e.1 * y)) ∂ν)
    (hr.equiv.summable_iff.2 sm)).symm.trans ?_
  rw [hr.equiv.tsum_eq fun δ : Δ => ∫ e in E, g (δ.1 * (e.1 * y)) ∂ν,
    ← integral_tsum (fun δ : Δ => (cm δ.1).aestronglyMeasurable) fin, Pi.zero_apply, ← h0 y]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h2] with e ⟨δ, d1, d2⟩
  refine (tsum_eq_single δ fun δ' h => Set.indicator_of_notMem (fun h' => h (d2 δ' h')) f).trans ?_
  exact (Set.indicator_of_mem d1 _).trans (hf _ δ.2 _)
variable {ι : Type} {η : ι → H}
theorem fd_sub (hD : IsFundamentalDomain Γ D μ) (hle : Δ ≤ Γ) (hr : RepsOf Γ Δ η) :
    IsFundamentalDomain Δ (⋃ i, (⟨η i, hr.1 i⟩ : Γ) • D) μ ∧
      Pairwise (Function.onFun (AEDisjoint μ) fun i => (⟨η i, hr.1 i⟩ : Γ) • D) := by
  have := hr.countable
  have ne : ∀ (δ δ' : Δ) i i', δ.1 * η i = δ'.1 * η i' → δ = δ' ∧ i = i' := fun δ δ' i i' e => by
    have := hr.equiv.injective (a₁ := (i, ⟨δ, hle δ.2⟩)) (a₂ := (i', ⟨δ', hle δ'.2⟩)) (Subtype.ext e)
    exact ⟨congrArg (·.2.1) this, congrArg (·.1) this⟩
  refine ⟨⟨NullMeasurableSet.iUnion fun i => hD.nullMeasurableSet_smul _, hD.ae_covers.mono fun x ⟨g, hg⟩ => ?_,
    fun δ δ' h => ?_⟩, fun i i' h => hD.aedisjoint fun e => h (ne 1 1 i i' (by simpa using e)).2⟩
  · obtain ⟨i, hi, -⟩ := hr.2 _ (inv_mem g.2)
    refine ⟨(⟨_, hi⟩ : Δ)⁻¹, Set.mem_iUnion.2 ⟨i, _, hg, ?_⟩⟩
    change η i * (g.1 * x) = (g.1⁻¹ * (η i)⁻¹)⁻¹ * x
    simp [mul_assoc]
  · have k : ∀ δ : Δ, (δ • ⋃ i, (⟨η i, hr.1 i⟩ : Γ) • D) =
        ⋃ i, (⟨δ.1 * η i, mul_mem (hle δ.2) (hr.1 i)⟩ : Γ) • D := fun δ => by
      rw [Set.smul_set_iUnion]
      exact Set.iUnion_congr fun i => (mul_smul δ.1 (η i) D).symm
    simp only [Function.onFun, k]
    exact AEDisjoint.iUnion_left_iff.2 fun i => AEDisjoint.iUnion_right_iff.2 fun i' =>
      hD.aedisjoint fun e => h (ne δ δ' i i' (congrArg Subtype.val e)).1
theorem int_smul (γ : Γ) (f : H → ℂ) : ∫ z in γ • D, f z ∂μ = ∫ z in D, f (γ.1 * z) ∂μ :=
  ((measurePreserving_smul γ μ).setIntegral_image_emb (measurableEmbedding_const_smul γ) f D)
theorem lint_smul (γ : Γ) (f : H → ℝ≥0∞) : ∫⁻ z in γ • D, f z ∂μ = ∫⁻ z in D, f (γ.1 * z) ∂μ :=
  ((measurePreserving_smul γ μ).setLIntegral_comp_emb (measurableEmbedding_const_smul γ) f D).symm
theorem orbit_zero [LocallyCompactSpace V] (hD : IsFundamentalDomain Γ D μ) (hle : Δ ≤ Γ) (hr : RepsOf Γ Δ η)
    {ν E} (q : IsQ Δ V ν E) (hn : ∀ δ ∈ Δ, ∀ u, u ∈ V ↔ δ * u * δ⁻¹ ∈ V) {f : H → ℂ} (hm : Measurable f)
    (hf : ∀ δ ∈ Δ, ∀ z, f (δ * z) = f z) (hi : ∑' i, ∫⁻ z in D, ‖f (η i * z)‖ₑ ∂μ ≠ ∞)
    (h0 : ∀ y, ∫ e in E, f (e.1 * y) ∂ν = 0) : ∑' i, ∫ z in D, f (η i * z) ∂μ = 0 := by
  have := hr.countable
  obtain ⟨h1, h2⟩ := fd_sub hD hle hr
  have hI : IntegrableOn f (⋃ i, (⟨η i, hr.1 i⟩ : Γ) • D) μ := ⟨hm.aestronglyMeasurable, by
    refine lt_of_le_of_lt (lintegral_iUnion_le _ _) ?_
    simp only [lint_smul]; exact hi.lt_top⟩
  have := zero_fd h1 q hn hm hf hI h0
  rw [integral_iUnion_ae (fun i => hD.nullMeasurableSet_smul _) h2 hI] at this
  simpa only [int_smul] using this
end EisensteinContinuation.L
