import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.BoundedOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.Main

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries Filter Topology

noncomputable section

section generic

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r)
  {E : Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C')}

def sectionMatrixLinear (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius C' g r) (heE : B.e r * E = E) :
    bundleSectionSpace B hr →ₗ[C'] bundleSectionSpace B hr where
  toFun w := normedSections.mk hr (E.mulVec w.vec)
    ⟨mulVec_mem_tateAlgebraEqualRadius hE w.vec_mem.1, by rw [Matrix.mulVec_mulVec, heE]⟩
  map_add' v w := normedSections.ext (by
    show E.mulVec (v + w).vec = E.mulVec v.vec + E.mulVec w.vec
    rw [normedSections.vec_add, Matrix.mulVec_add])
  map_smul' a w := normedSections.ext (by
    show E.mulVec (a • w).vec = a • E.mulVec w.vec
    rw [normedSections.vec_smul]
    exact Matrix.mulVec_smul E a w.vec)

def sectionMatrixCLM (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius C' g r) (heE : B.e r * E = E) :
    bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr :=
  (sectionMatrixLinear B hr hE heE).mkContinuous (Classical.choose (exists_bound_polyradiusGaussNorm_entry r E)) fun w =>
    vnorm_mulVec_le hr hE (Classical.choose_spec (exists_bound_polyradiusGaussNorm_entry r E)).1
      (Classical.choose_spec (exists_bound_polyradiusGaussNorm_entry r E)).2 w.vec_mem.1

def matrixFixedSubbundleSections (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius C' g r) (heE : B.e r * E = E) :
    Submodule C' (bundleSectionSpace B hr) :=
  LinearMap.ker ((sectionMatrixCLM B hr hE heE - 1 : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) :
    bundleSectionSpace B hr →ₗ[C'] bundleSectionSpace B hr)

theorem matrixFixedSubbundleSections_closed (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius C' g r) (heE : B.e r * E = E) :
    IsClosed (matrixFixedSubbundleSections B hr hE heE : Set (bundleSectionSpace B hr)) :=
  ContinuousLinearMap.isClosed_ker (sectionMatrixCLM B hr hE heE - 1)

theorem mem_imgSub (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius C' g r) (heE : B.e r * E = E)
    (w : bundleSectionSpace B hr) :
    w ∈ matrixFixedSubbundleSections B hr hE heE ↔ E.mulVec w.vec = w.vec := by
  rw [matrixFixedSubbundleSections, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_eq_zero]
  exact ⟨fun h => congrArg normedSections.vec h, fun h => normedSections.ext h⟩

end generic

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def maxGaussNormOne (Y : leafFunctionData S L) (r : ℝ) : ℝ :=
  max (polyradiusGaussNorm (fun _ : Fin S.g => r) Y.sF) 1

def taylorGrowthThreshold (Y : leafFunctionData S L) (r : ℝ) : ℝ :=
  (p : ℝ) ^ (-2 - Real.logb p (maxGaussNormOne Y r))

theorem taylorGrowthThreshold_pos (r : ℝ) : 0 < taylorGrowthThreshold Y r :=
  Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem exists_taylorProjector_subbundleSections (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    (E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g r) (heE : N.B.e r * E = E)
    (hst : ∀ w ∈ subbundleSections N E r, N.B.na w ∈ subbundleSections N E r) (y : Cp)
    {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hv : v ∈ subbundleSections N E r)
    (hslow : sectionGrowthLe N r y (taylorGrowthThreshold Y r) v) :
    ∃ h ∈ subbundleSections N E r, N.B.na h = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • h ∧
      ∃ m ∈ subbundleSections N E r, v = h + Y.sF • m := by
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr : 0 < r := pos_of_mem_admissibleNormRadii (Fact.out : p.Prime).pos hrad
  have := bundleSectionSpace_complete N.B hr
  have hc₀ : (0 : ℝ) ≤ ‖Y.cs‖ / r := div_nonneg (norm_nonneg _) hr.le
  have hd := derivationBoundedOnTate_ds (Y := Y) hrad
  have hs := Y.leafCoord_mem r hrad
  set T := shiftedConnectionCLM N.B hr hrad hc₀ hd y with hTdef
  set σ := sectionMulCLM N.B hr hs with hσdef
  have hcomm : T * σ = 1 + σ * T := shiftedConnectionCLM_mul_sectionMulCLM N.B hr hrad hc₀ hd y hs Y.leafDeriv_leafCoord
  set a : ℝ := -2 - Real.logb p (maxGaussNormOne Y r) with ha
  have hcpos : 0 < maxGaussNormOne Y r := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hσ : ‖σ‖ ≤ (p : ℝ) ^ (-a - 2) := by
    have h2 : -a - 2 = Real.logb p (maxGaussNormOne Y r) := by rw [ha]; ring
    rw [h2, Real.rpow_logb (by positivity) hp1.ne' hcpos]
    exact (sectionMulCLM_norm N.B hr hs).trans (le_max_left _ _)
  set v' : bundleSectionSpace N.B hr := normedSections.mk hr v hv.1 with hv'
  have hgr : ∀ s : ℝ, (p : ℝ) ^ a < s → ∃ C : ℝ, ∀ k : ℕ, ‖(T ^ k) v'‖ ≤ C * s ^ k := by
    intro s hs'
    obtain ⟨K, hK⟩ := hslow s hs'
    exact ⟨K, fun k => by rw [normedSections.norm_def, hTdef, shiftedConnectionCLM_pow_vec]; exact hK k⟩
  obtain ⟨hsum, hker, hran⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.taylorProjectorTheorem_thm Cp p (Fact.out : p.Prime) S.norm_p
    (bundleSectionSpace N.B hr) T σ a hcomm hσ v' hgr
  set M := matrixFixedSubbundleSections N.B hr hE heE with hM
  have hTM : ∀ w ∈ M, T w ∈ M := by
    intro w hw
    rw [hM, mem_imgSub] at hw ⊢
    have hna := (hst w.vec ⟨w.vec_mem, hw⟩).2
    rw [hTdef, shiftedConnectionCLM_vec, shiftedConnection, Matrix.mulVec_sub, hna, Matrix.mulVec_smul, hw]
  have hσM : ∀ w ∈ M, σ w ∈ M := by
    intro w hw
    rw [hM, mem_imgSub] at hw ⊢
    rw [hσdef, sectionMulCLM_vec, Matrix.mulVec_smul, hw]
  have hTk : ∀ k, ∀ w ∈ M, (T ^ k) w ∈ M := by
    intro k
    induction k with
    | zero => intro w hw; simpa using hw
    | succ k ih => intro w hw; rw [pow_succ, ContinuousLinearMap.mul_apply]; exact ih _ (hTM w hw)
  have hσk : ∀ k, ∀ w ∈ M, (σ ^ k) w ∈ M := by
    intro k
    induction k with
    | zero => intro w hw; simpa using hw
    | succ k ih => intro w hw; rw [pow_succ, ContinuousLinearMap.mul_apply]; exact ih _ (hσM w hw)
  have hvM : v' ∈ M := by rw [hM, mem_imgSub]; exact hv.2
  set t : ℕ → bundleSectionSpace N.B hr := fun k =>
    ((-1 : Cp) ^ k * ((k.factorial : ℕ) : Cp)⁻¹) • (σ ^ k) ((T ^ k) v') with htdef
  have hsum' : Summable t := hsum
  have htM : ∀ k, t k ∈ M := fun k => M.smul_mem _ (hσk k _ (hTk k _ hvM))
  have hHM : (∑' k, t k) ∈ M :=
    (matrixFixedSubbundleSections_closed N.B hr hE heE).mem_of_tendsto hsum'.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun n => M.sum_mem fun k _ => htM k)
  have hker' : T (∑' k, t k) = 0 := hker
  obtain ⟨m', hm'⟩ : (∑' k, t k) - v' ∈ Set.range σ := hran
  set H := ∑' k, t k with hHdef
  have hHE : E.mulVec H.vec = H.vec := by rw [hM, mem_imgSub] at hHM; exact hHM
  have hHeig : N.B.na H.vec = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • H.vec := by
    have h1 := congrArg normedSections.vec hker'
    rw [hTdef, shiftedConnectionCLM_vec, shiftedConnection, normedSections.vec_zero] at h1
    exact sub_eq_zero.1 h1
  have hm'vec : Y.sF • m'.vec = H.vec - v := by
    have h1 := congrArg normedSections.vec hm'
    rw [hσdef, sectionMulCLM_vec, normedSections.vec_sub] at h1
    exact h1
  have hsne : Y.sF ≠ 0 := by
    intro h
    have h1 := Y.leafDeriv_leafCoord
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hm'E : E.mulVec m'.vec = m'.vec := by
    have h1 : Y.sF • (E.mulVec m'.vec - m'.vec) = 0 := by
      rw [smul_sub, ← Matrix.mulVec_smul, hm'vec, Matrix.mulVec_sub, hHE, hv.2, sub_self]
    have h2 : E.mulVec m'.vec - m'.vec = 0 := by
      funext i
      have h3 := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
      exact (mul_eq_zero.1 h3).resolve_left hsne
    exact sub_eq_zero.1 h2
  refine ⟨H.vec, ⟨H.vec_mem, hHE⟩, hHeig, -m'.vec, ⟨sec_neg_mem m'.vec_mem, ?_⟩, ?_⟩
  · rw [Matrix.mulVec_neg, hm'E]
  · rw [smul_neg, hm'vec]
    abel

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
