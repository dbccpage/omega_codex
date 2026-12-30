import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {P : S.C} {a b h k : S.C → ℂ} {p q : ℤ}

theorem integralA_exists_base (S : Surf) : ∃ b, S.IsBase b := by
  classical
  have hV : ∀ P : S.C, ∃ V : Set S.C, IsOpen V ∧ P ∈ V ∧ closure V ⊆ (chartAt ℂ P).source := by
    intro P
    obtain ⟨V, hVn, hVc, hVs⟩ := exists_mem_nhds_isClosed_subset
      ((chartAt ℂ P).open_source.mem_nhds (mem_chart_source ℂ P))
    exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hVn,
      (closure_minimal interior_subset hVc).trans hVs⟩
  choose V hVo hPV hVc using hV
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover V hVo (fun P _ => mem_iUnion.2 ⟨P, hPV P⟩)
  let f : Fin T.card → S.C := fun i => (T.equivFin.symm i : S.C)
  have hcov : ∀ P, (Finset.univ.filter fun i => P ∈ V (f i)).Nonempty := by
    intro P
    obtain ⟨R, hR, hPR⟩ : ∃ R ∈ T, P ∈ V R := by simpa using hT (mem_univ P)
    refine ⟨T.equivFin ⟨R, hR⟩, ?_⟩
    simp [f, hPR]
  let idx : S.C → Fin T.card := fun P => (Finset.univ.filter fun i => P ∈ V (f i)).min' (hcov P)
  have hidx : ∀ P i, idx P = i ↔ P ∈ V (f i) ∧ ∀ j < i, P ∉ V (f j) := by
    intro P i
    constructor
    · rintro rfl
      refine ⟨by simpa using Finset.min'_mem _ (hcov P), fun j hj hPj => ?_⟩
      exact absurd (Finset.min'_le _ j (by simpa using hPj)) (not_le.2 hj)
    · rintro ⟨h1, h2⟩
      refine le_antisymm (Finset.min'_le _ i (by simpa using h1)) (Finset.le_min' _ _ _ fun j hj => ?_)
      by_contra hlt
      exact h2 j (not_le.1 hlt) (by simpa using hj)
  refine ⟨fun P => f (idx P), (Set.finite_range f).subset (by rintro _ ⟨P, rfl⟩; exact ⟨_, rfl⟩),
    fun Q => ⟨?_, ?_⟩⟩
  · have e1 : (fun P => f (idx P)) ⁻¹' {Q} = ⋃ (i : Fin T.card) (_ : f i = Q), {P | idx P = i} := by
      ext P; simp
    have e2 : ∀ i, {P | idx P = i} = V (f i) ∩ ⋂ j ∈ {j | j < i}, (V (f j))ᶜ := by
      intro i; ext P; simp [hidx]
    rw [e1]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ?_
    rw [e2]
    exact (hVo _).measurableSet.inter
      (MeasurableSet.biInter (to_countable _) fun j _ => (hVo _).measurableSet.compl)
  · have e3 : (fun P => f (idx P)) ⁻¹' {Q} ⊆ ⋃ (i : {i // f i = Q}), V (f i) := by
      intro P hP
      exact mem_iUnion.2 ⟨⟨idx P, hP⟩, ((hidx P _).1 rfl).1⟩
    refine (closure_mono e3).trans ?_
    rw [closure_iUnion_of_finite]
    refine iUnion_subset fun i => ?_
    have := hVc (f i.1)
    rw [i.2] at this ⊢
    exact this

theorem base_spec : S.IsBase S.base := Classical.epsilon_spec (integralA_exists_base S)

theorem integralA_sub_source (Q : S.C) : S.base ⁻¹' {Q} ⊆ (chartAt ℂ Q).source :=
  subset_closure.trans (base_spec.2 Q).2

theorem integralA_mem_source (P : S.C) : P ∈ (chartAt ℂ (S.base P)).source :=
  integralA_sub_source (S.base P) rfl

theorem integralA_loc_chart {Q R : S.C} (hR : R ∈ (chartAt ℂ Q).source) : S.loc Q (chartAt ℂ Q R) = R :=
  (chartAt ℂ Q).left_inv hR

theorem wt_pos (P : S.C) : 0 < S.wt P := by
  have := (param_loc (S.base P)).jac_ne ((chartAt ℂ (S.base P)).map_source (integralA_mem_source P))
  exact pow_pos (norm_pos_iff.2 this) 2

theorem dens_eq (h : S.C → ℂ) (P : S.C) : S.dens h P = h P * (S.wt P : ℝ) := by
  have hs := integralA_mem_source P
  simp only [dens, rd, pull, wt, zpow_one]
  rw [integralA_loc_chart hs, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem integralA_measurable_g (Q : S.C) :
    Measurable (fun z => open Classical in if z ∈ (chartAt ℂ Q).target then S.loc Q z else Q) := by
  classical
  exact ContinuousOn.measurable_piecewise (chartAt ℂ Q).continuousOn_symm continuousOn_const
    (chartAt ℂ Q).open_target.measurableSet

theorem integralA_area_apply {X : Set S.C} (hX : MeasurableSet X) :
    S.area X = ∑' Q, volume (chartAt ℂ Q '' (S.base ⁻¹' {Q} ∩ X)) := by
  rw [area, Measure.sum_apply _ hX]
  congr 1; ext Q
  rw [Measure.map_apply (integralA_measurable_g Q) hX, Measure.restrict_apply (integralA_measurable_g Q hX)]
  congr 1
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hw, P, hP, rfl⟩
    have hs := integralA_sub_source Q hP
    refine ⟨P, ⟨hP, ?_⟩, rfl⟩
    rwa [if_pos ((chartAt ℂ Q).map_source hs), integralA_loc_chart hs] at hw
  · rintro ⟨P, ⟨hP, hPX⟩, rfl⟩
    have hs := integralA_sub_source Q hP
    refine ⟨?_, P, hP, rfl⟩
    rwa [if_pos ((chartAt ℂ Q).map_source hs), integralA_loc_chart hs]

def integralA_T (S : Surf) : Finset S.C := (base_spec (S := S)).1.toFinset

theorem integralA_mem_T (P : S.C) : S.base P ∈ integralA_T S := by
  simp [integralA_T]

theorem integralA_meas_B (Q : S.C) : MeasurableSet (S.base ⁻¹' {Q}) := (base_spec.2 Q).1

theorem integralA_base_empty {Q : S.C} (hQ : Q ∉ integralA_T S) : S.base ⁻¹' {Q} = ∅ := by
  ext P
  simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
  rintro rfl
  exact hQ (integralA_mem_T P)

theorem integralA_area_apply' {X : Set S.C} (hX : MeasurableSet X) :
    S.area X = ∑ Q ∈ integralA_T S, volume (chartAt ℂ Q '' (S.base ⁻¹' {Q} ∩ X)) := by
  rw [integralA_area_apply hX, tsum_eq_sum]
  intro Q hQ
  simp [integralA_base_empty hQ]

instance : IsFiniteMeasure S.area := by
  refine ⟨?_⟩
  rw [integralA_area_apply' MeasurableSet.univ]
  refine ENNReal.sum_lt_top.2 fun Q _ => ?_
  refine lt_of_le_of_lt (measure_mono (image_mono (inter_subset_left.trans subset_closure))) ?_
  exact (isClosed_closure.isCompact.image_of_continuousOn
    ((chartAt ℂ Q).continuousOn.mono (base_spec.2 Q).2)).measure_lt_top

instance : NullSingletonClass S.area := by
  refine ⟨fun P => ?_⟩
  rw [integralA_area_apply' (measurableSet_singleton P)]
  refine Finset.sum_eq_zero fun Q _ => measure_mono_null ?_ (measure_singleton (chartAt ℂ Q P))
  rintro _ ⟨R, ⟨_, hR⟩, rfl⟩
  rw [mem_singleton_iff.1 hR]
  exact mem_singleton _

theorem ae_of_cofinite {r : S.C → Prop} (h : ∀ᶠ P in cofinite, r P) : ∀ᵐ P ∂S.area, r P :=
  ae_iff.2 ((Filter.eventually_cofinite.1 h).measure_zero _)

theorem integralA_jac_congr {φ φ' : ℂ → S.C} {z : ℂ} (e : φ =ᶠ[𝓝 z] φ') : S.jac φ z = S.jac φ' z := by
  unfold jac
  rw [e.eq_of_nhds]
  exact (e.fun_comp (chartAt ℂ (φ' z))).deriv_eq

theorem integralA_det (c : ℂ) :
    (((1 : ℂ →L[ℂ] ℂ).smulRight c).restrictScalars ℝ).det = Complex.normSq c := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq]

end Surf
end AbcNumberFields.Torelli
