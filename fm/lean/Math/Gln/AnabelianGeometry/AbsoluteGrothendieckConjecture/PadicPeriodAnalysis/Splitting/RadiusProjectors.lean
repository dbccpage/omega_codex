import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.RadiusSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.DirectSumComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.ProjectorMatricesStatement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r) (hrad : r ∈ admissibleNormRadii C' p)
  (hd : derivationBoundAtRadius d r)

variable [CompleteSpace C'] [IsAlgClosed C']

include hr hrad hd

theorem step_projs (x la' : C') (hla : la' ≠ 0) (P₀ : Polynomial C') (ε' : C')
    (hε : ‖ε'‖ < 1) (hε0 : ε' ≠ 0) (hP : P₀.Monic) (hPc : ∀ i, ‖P₀.coeff i‖ ≤ 1)
    (No : Set (Fin B.n → MvPowerSeries (Fin g) C')) (hNo : No ⊆ idempotentBundleSections (B.e r) r)
    (hb : ∃ K : ℝ, ∀ w ∈ No, vectorGaussNorm r w ≤ K)
    (ho : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ idempotentBundleSections (B.e r) r, vectorGaussNorm r w ≤ δ → w ∈ No)
    (hU : ∀ w ∈ No, normalizedShiftedConnection B x la' w ∈ No)
    (hP0 : ∀ w ∈ No, ∃ w' ∈ No, polynomialOperatorApplyVector P₀ (normalizedShiftedConnection B x la') w =
      (MvPowerSeries.C ε' : MvPowerSeries (Fin g) C') • w')
    (R : Finset C') (hR : AbsoluteGrothendieck.isRootClusterRepresentatives P₀ (AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree) R)
    (ht : 1 / r ≤ ‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree) :
    ∃ π : C' → (Fin B.n → MvPowerSeries (Fin g) C') → (Fin B.n → MvPowerSeries (Fin g) C'),
      (∀ b ∈ R, isSectionProjector (B.e r) r (π b)) ∧
      (∀ b ∈ R, ∀ w ∈ idempotentBundleSections (B.e r) r,
        π b w ∈ sectionsOfGrowthLe B (x + la' * b) (‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree) r) ∧
      (∀ b ∈ R, ∀ w ∈ sectionsOfGrowthLe B (x + la' * b) (‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree) r,
        π b w = w) ∧
      (∀ w ∈ idempotentBundleSections (B.e r) r, ∑ b ∈ R, π b w = w) ∧
      (∀ b ∈ R, ∀ b' ∈ R, b ≠ b' → ∀ w ∈ idempotentBundleSections (B.e r) r, π b (π b' w) = 0) := by
  classical
  obtain ⟨hI, hiff⟩ := step_radius B hr hrad hd x la' hla P₀ ε' hε hε0 hP hPc No hNo hb ho hU
    hP0 R hR
  set t := ‖la'‖ * AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree with htdef
  set A : R → Submodule C' (bundleSectionSpace B hr) := fun b =>
    AbsoluteGrothendieck.limsupGrowthLeSubspace (normalizedShiftedConnectionOperator B hr hrad hd x la') (b : C') (AbsoluteGrothendieck.normRootRadius ε' P₀.natDegree) with hAdef
  have hA : ∀ (b : R) (w : bundleSectionSpace B hr), w ∈ A b ↔ w.vec ∈ sectionsOfGrowthLe B (x + la' * b) t r :=
    fun b w => hiff b w
  let π : C' → (Fin B.n → MvPowerSeries (Fin g) C') → (Fin B.n → MvPowerSeries (Fin g) C') :=
    fun b v => if hb : b ∈ R then (if hv : v ∈ idempotentBundleSections (B.e r) r then
      (internalSumComponent hI ⟨b, hb⟩ (normedSections.mk hr v hv)).vec else 0) else 0
  have hπ : ∀ (b : C') (hb : b ∈ R) (v) (hv : v ∈ idempotentBundleSections (B.e r) r),
      π b v = (internalSumComponent hI ⟨b, hb⟩ (normedSections.mk hr v hv)).vec := by
    intro b hb v hv; simp only [π, dif_pos hb, dif_pos hv]
  have hgr0 : 0 ≤ t := le_trans (by positivity) ht
  have hcompgr : ∀ (c : R) (w : bundleSectionSpace B hr), (internalSumComponent hI c w).vec ∈ sectionsOfGrowthLe B (x + la' * c) t r :=
    fun c w => (hA c _).1 (internalSumComponent_mem hI c w)
  refine ⟨π, fun b hb => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw; rw [hπ b hb w hw]; exact (normedSections.vec_mem _)
  · intro w hw w' hw'
    rw [hπ b hb w hw, hπ b hb w' hw', hπ b hb _ (sec_add_mem hw hw')]
    have : normedSections.mk hr (w + w') (sec_add_mem hw hw') =
        normedSections.mk hr w hw + normedSections.mk hr w' hw' := normedSections.ext rfl
    rw [this, map_add, normedSections.vec_add]
  · intro f hf w hw
    have hfw := idempotentBundleSections_smul_mem' hf hw
    rw [hπ b hb w hw, hπ b hb _ hfw]
    let y : R → bundleSectionSpace B hr := fun c =>
      normedSections.mk hr (f • (internalSumComponent hI c (normedSections.mk hr w hw)).vec)
        (idempotentBundleSections_smul_mem' hf (normedSections.vec_mem _))
    have hy : ∀ c, y c ∈ A c := by
      intro c
      rw [hA]
      exact growth_fsmul B hr hrad hd (x + la' * c) ht hf (hcompgr c _)
    have hsum : ∑ c, y c = normedSections.mk hr (f • w) hfw := by
      apply normedSections.ext
      rw [normedSections.vec_sum]
      simp only [y, normedSections.vec_mk]
      rw [← Finset.smul_sum]
      congr 1
      rw [← normedSections.vec_sum, sum_internalSumComponent hI]
      rfl
    rw [internalSumComponent_eq_of hI y hy _ hsum ⟨b, hb⟩]
    rfl
  · intro w hw
    rw [hπ b hb w hw, hπ b hb _ (normedSections.vec_mem _)]
    have hmk : normedSections.mk hr (internalSumComponent hI ⟨b, hb⟩ (normedSections.mk hr w hw)).vec (normedSections.vec_mem _) =
        internalSumComponent hI ⟨b, hb⟩ (normedSections.mk hr w hw) := normedSections.ext rfl
    rw [hmk]
    let y : R → bundleSectionSpace B hr := fun c => if c = ⟨b, hb⟩ then internalSumComponent hI ⟨b, hb⟩ (normedSections.mk hr w hw) else 0
    have hy : ∀ c, y c ∈ A c := by
      intro c; simp only [y]; split_ifs with h
      · subst h; exact internalSumComponent_mem hI _ _
      · exact Submodule.zero_mem _
    have hsum : ∑ c, y c = internalSumComponent hI ⟨b, hb⟩ (normedSections.mk hr w hw) := by
      simp only [y]; rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    rw [internalSumComponent_eq_of hI y hy _ hsum ⟨b, hb⟩]
    show (if (⟨b, hb⟩ : R) = ⟨b, hb⟩ then internalSumComponent hI ⟨b, hb⟩ (normedSections.mk hr w hw) else 0).vec = _
    rw [if_pos rfl]
  · intro b hb w hw; rw [hπ b hb w hw]; exact hcompgr ⟨b, hb⟩ (normedSections.mk hr w hw)
  · intro b hb w hw
    rw [hπ b hb w hw.1]
    let y : R → bundleSectionSpace B hr := fun c => if c = ⟨b, hb⟩ then normedSections.mk hr w hw.1 else 0
    have hy : ∀ c, y c ∈ A c := by
      intro c; simp only [y]; split_ifs with h
      · subst h; rw [hA]; exact hw
      · exact Submodule.zero_mem _
    have hsum : ∑ c, y c = normedSections.mk hr w hw.1 := by
      simp only [y]; rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    rw [internalSumComponent_eq_of hI y hy _ hsum ⟨b, hb⟩]
    show (if (⟨b, hb⟩ : R) = ⟨b, hb⟩ then normedSections.mk hr w hw.1 else 0).vec = _
    rw [if_pos rfl]
    rfl
  · intro w hw
    rw [← Finset.sum_coe_sort R]
    have : ∀ b : R, π b w = (internalSumComponent hI b (normedSections.mk hr w hw)).vec := fun b => hπ b b.2 w hw
    simp_rw [this]
    rw [← normedSections.vec_sum, sum_internalSumComponent hI]
    rfl
  · intro b hb b' hb' hne w hw
    rw [hπ b' hb' w hw, hπ b hb _ (normedSections.vec_mem _)]
    have hmk : normedSections.mk hr (internalSumComponent hI ⟨b', hb'⟩ (normedSections.mk hr w hw)).vec (normedSections.vec_mem _) =
        internalSumComponent hI ⟨b', hb'⟩ (normedSections.mk hr w hw) := normedSections.ext rfl
    rw [hmk]
    let y : R → bundleSectionSpace B hr := fun c => if c = ⟨b', hb'⟩ then internalSumComponent hI ⟨b', hb'⟩ (normedSections.mk hr w hw) else 0
    have hy : ∀ c, y c ∈ A c := by
      intro c; simp only [y]; split_ifs with h
      · subst h; exact internalSumComponent_mem hI _ _
      · exact Submodule.zero_mem _
    have hsum : ∑ c, y c = internalSumComponent hI ⟨b', hb'⟩ (normedSections.mk hr w hw) := by
      simp only [y]; rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    rw [internalSumComponent_eq_of hI y hy _ hsum ⟨b, hb⟩]
    have hne' : (⟨b, hb⟩ : R) ≠ ⟨b', hb'⟩ := fun h => hne (congrArg Subtype.val h)
    show (if (⟨b, hb⟩ : R) = ⟨b', hb'⟩ then internalSumComponent hI ⟨b', hb'⟩ (normedSections.mk hr w hw) else 0).vec = _
    rw [if_neg hne']
    rfl

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
