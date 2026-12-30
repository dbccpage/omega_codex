import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.VectorIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem isUltrametricNormFun_sectionNorm (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r) :
    isUltrametricNormFun (K := C') (fun x : bundleSectionSpace B hr => ‖x‖) :=
  ⟨fun w => norm_nonneg w, fun v w => IsUltrametricDist.norm_add_le_max v w,
    fun a w => (norm_smul a w).le, fun w h => norm_eq_zero.1 h⟩

theorem connection_sub_pow_vec_eq_iterate (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r)
    (hrad : r ∈ admissibleNormRadii C' p) (c : C') (k : ℕ) (w : bundleSectionSpace B hr) :
    (((connectionLinearMap B hr hrad - algebraMap C' (Module.End C' (bundleSectionSpace B hr)) c) ^ k) w).vec =
      (shiftedConnection B c)^[k] w.vec := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, Function.iterate_succ_apply]
    congr 1
    simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, normedSections.vec_sub,
      normedSections.vec_smul, shiftedConnection, Csmul_eq]
    rfl

theorem uniq_sec (B : polydiscConnectionBundle p C' g act d) (hp : 0 < p) {r : ℝ}
    (hrad : r ∈ admissibleNormRadii C' p) {ι : Type*} (s : Finset ι) (c : ι → C') {μ : ℝ} (hμ : 0 ≤ μ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ < ‖c i - c j‖)
    (w : ι → Fin B.n → MvPowerSeries (Fin g) C') (hw : ∀ i ∈ s, w i ∈ sectionsOfGrowthLe B (c i) μ r)
    (hsum : ∑ i ∈ s, w i = 0) : ∀ i ∈ s, w i = 0 := by
  classical
  have hr := pos_of_mem_admissibleNormRadii hp hrad
  let W : ι → bundleSectionSpace B hr := fun i => if h : i ∈ s then normedSections.mk hr (w i) (hw i h).1 else 0
  have hWv : ∀ i ∈ s, (W i).vec = w i := fun i hi => by simp [W, hi]
  have hsumW : ∑ i ∈ s, W i = 0 := by
    apply normedSections.vec_injective
    rw [normedSections.vec_sum, normedSections.vec_zero, ← hsum]
    exact Finset.sum_congr rfl hWv
  have hslow : ∀ i ∈ s, vectorGrowthLe (fun w : bundleSectionSpace B hr => ‖w‖) (connectionLinearMap B hr hrad) (c i) μ
      (W i) := by
    intro i hi t ht
    obtain ⟨M, hM⟩ := (hw i hi).2 t ht
    refine ⟨M, fun k => ?_⟩
    show ‖_‖ ≤ _
    rw [normedSections.norm_def, connection_sub_pow_vec_eq_iterate, hWv i hi]
    exact hM k
  intro i hi
  have h0 := slowGrowth_independent_of_separated (isUltrametricNormFun_sectionNorm B hr) (connectionLinearMap B hr hrad) s c hμ hsep W hslow
    hsumW i hi
  rw [← hWv i hi, h0, normedSections.vec_zero]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
