import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.SlowGrowth

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open Polynomial AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

noncomputable section

section abs

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {V : Type*} [AddCommGroup V] [Module K V] {ν : V → ℝ}

theorem vectorGrowthLe_zero_abs (hν : isUltrametricNormFun (K := K) ν) (T : Module.End K V) (c : K) (μ : ℝ) :
    vectorGrowthLe ν T c μ 0 := fun s _ =>
  ⟨0, fun k => by rw [map_zero, isUltrametricNormFun_map_zero hν, zero_mul]⟩

theorem vectorGrowthLe_add_abs (hν : isUltrametricNormFun (K := K) ν) (T : Module.End K V) {c : K} {μ : ℝ}
    (hμ : 0 ≤ μ) {v w : V} (hv : vectorGrowthLe ν T c μ v) (hw : vectorGrowthLe ν T c μ w) :
    vectorGrowthLe ν T c μ (v + w) := by
  intro s hs
  obtain ⟨M1, h1⟩ := hv s hs
  obtain ⟨M2, h2⟩ := hw s hs
  have hs0 : 0 ≤ s ^ 0 := by positivity
  refine ⟨max M1 M2, fun k => ?_⟩
  have hsk : 0 ≤ s ^ k := pow_nonneg (hμ.trans hs.le) k
  rw [map_add]
  exact (hν.2.1 _ _).trans (max_le ((h1 k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsk))
    ((h2 k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsk)))

theorem vectorGrowthLe_neg_abs (hν : isUltrametricNormFun (K := K) ν) (T : Module.End K V) {c : K} {μ : ℝ}
    {v : V} (hv : vectorGrowthLe ν T c μ v) : vectorGrowthLe ν T c μ (-v) := by
  intro s hs
  obtain ⟨M, h⟩ := hv s hs
  exact ⟨M, fun k => by rw [map_neg]; exact (isUltrametricNormFun_map_neg hν _).trans (h k)⟩

theorem vectorGrowthLe_move_abs (hν : isUltrametricNormFun (K := K) ν) (T : Module.End K V) {c c' : K}
    {μ : ℝ} (hcc : ‖c - c'‖ ≤ μ) {w : V} (hw : vectorGrowthLe ν T c μ w) :
    vectorGrowthLe ν T c' μ w := by
  intro s hs
  obtain ⟨M, h⟩ := hw s hs
  have hs0 : 0 < s := lt_of_le_of_lt ((norm_nonneg _).trans hcc) hs
  have hM : 0 ≤ M := by
    have h0 := h 0
    rw [pow_zero, pow_zero, mul_one, Module.End.one_apply] at h0
    exact (hν.1 w).trans h0
  refine ⟨M, fun k => ?_⟩
  have hT : (T - algebraMap K (Module.End K V) c') ^ k = aeval T ((X - Polynomial.C c') ^ k) := by
    rw [map_pow, map_sub, aeval_X, aeval_C]
  rw [hT]
  refine (isUltrametricNormFun_aeval_le hν T c hs0.le w h _).trans (mul_le_mul_of_nonneg_left ?_ hM)
  rw [discGaussNorm_pow hs0]
  refine pow_le_pow_left₀ (discGaussNorm_nonneg₃ hs0 _ _) ?_ k
  exact (discGaussNorm_X_sub hs0 c c').trans (max_le (hcc.trans hs.le) le_rfl)

end abs

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem vectorGrowthLe_sec_iff (N : leafBundle S L Y) {r : ℝ} (hr : 0 < r)
    (hrad : r ∈ admissibleNormRadii Cp p) (c : Cp) (μ : ℝ) {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hw : w ∈ idempotentBundleSections (N.B.e r) r) :
    vectorGrowthLe (fun x : bundleSectionSpace N.B hr => ‖x‖) (connectionLinearMap N.B hr hrad) c μ (normedSections.mk hr w hw) ↔
      sectionGrowthLe N r c μ w := by
  unfold vectorGrowthLe
  simp only [normedSections.norm_def, connection_sub_pow_vec_eq_iterate, normedSections.vec_mk]
  exact Iff.rfl

variable (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
include hrad

theorem sectionGrowthLe_zero (c : Cp) (μ : ℝ) : sectionGrowthLe N r c μ 0 := by
  have hr := pos_of_mem_admissibleNormRadii (Fact.out : p.Prime).pos hrad
  have h := vectorGrowthLe_zero_abs (isUltrametricNormFun_sectionNorm N.B hr) (connectionLinearMap N.B hr hrad) c μ
  rwa [show (0 : bundleSectionSpace N.B hr) = normedSections.mk hr 0 (sec_zero_mem _ r) from rfl,
    vectorGrowthLe_sec_iff N hr hrad] at h

theorem sectionGrowthLe_add {c : Cp} {μ : ℝ} (hμ : 0 ≤ μ) {v w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hv : v ∈ idempotentBundleSections (N.B.e r) r) (hw : w ∈ idempotentBundleSections (N.B.e r) r)
    (hsv : sectionGrowthLe N r c μ v) (hsw : sectionGrowthLe N r c μ w) : sectionGrowthLe N r c μ (v + w) := by
  have hr := pos_of_mem_admissibleNormRadii (Fact.out : p.Prime).pos hrad
  rw [← vectorGrowthLe_sec_iff N hr hrad c μ hv] at hsv
  rw [← vectorGrowthLe_sec_iff N hr hrad c μ hw] at hsw
  have h := vectorGrowthLe_add_abs (isUltrametricNormFun_sectionNorm N.B hr) (connectionLinearMap N.B hr hrad) hμ hsv hsw
  rwa [show normedSections.mk hr v hv + normedSections.mk hr w hw =
      normedSections.mk hr (v + w) (sec_add_mem hv hw) from rfl,
    vectorGrowthLe_sec_iff N hr hrad] at h

theorem sectionGrowthLe_neg {c : Cp} {μ : ℝ} {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hv : v ∈ idempotentBundleSections (N.B.e r) r) (hsv : sectionGrowthLe N r c μ v) : sectionGrowthLe N r c μ (-v) := by
  have hr := pos_of_mem_admissibleNormRadii (Fact.out : p.Prime).pos hrad
  rw [← vectorGrowthLe_sec_iff N hr hrad c μ hv] at hsv
  have h := vectorGrowthLe_neg_abs (isUltrametricNormFun_sectionNorm N.B hr) (connectionLinearMap N.B hr hrad) hsv
  rwa [show -normedSections.mk hr v hv = normedSections.mk hr (-v) (sec_neg_mem hv) from rfl,
    vectorGrowthLe_sec_iff N hr hrad] at h

theorem sectionGrowthLe_change_centre {c c' : Cp} {μ : ℝ} (hcc : ‖c - c'‖ ≤ μ)
    {v : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hv : v ∈ idempotentBundleSections (N.B.e r) r) (hsv : sectionGrowthLe N r c μ v) : sectionGrowthLe N r c' μ v := by
  have hr := pos_of_mem_admissibleNormRadii (Fact.out : p.Prime).pos hrad
  rw [← vectorGrowthLe_sec_iff N hr hrad c μ hv] at hsv
  rw [← vectorGrowthLe_sec_iff N hr hrad c' μ hv]
  exact vectorGrowthLe_move_abs (isUltrametricNormFun_sectionNorm N.B hr) (connectionLinearMap N.B hr hrad) hcc hsv

theorem sectionGrowthLe_sum {ι : Type*} (s : Finset ι) {c : Cp} {μ : ℝ} (hμ : 0 ≤ μ)
    (f : ι → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hf : ∀ i ∈ s, f i ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r c μ (f i)) :
    (∑ i ∈ s, f i) ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r c μ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact sec_zero_mem _ r,
      by rw [Finset.sum_empty]; exact sectionGrowthLe_zero N hrad c μ⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨h3, h4⟩ := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha]
    exact ⟨sec_add_mem h3 h1, sectionGrowthLe_add N hrad hμ h3 h1 h4 h2⟩

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
