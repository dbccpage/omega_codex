import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthSetStability

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r) (hrad : r ∈ admissibleNormRadii C' p)

include hr hrad

def shiftedConnectionLinear (x : C') : Module.End C' (bundleSectionSpace B hr) :=
  connectionLinearMap B hr hrad - x • 1

theorem shiftedConnectionLinear_vec (x : C') (W : bundleSectionSpace B hr) :
    (shiftedConnectionLinear B hr hrad x W).vec = shiftedConnection B x W.vec := by
  simp only [shiftedConnectionLinear, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    normedSections.vec_sub, normedSections.vec_smul, shiftedConnection, Csmul_eq]
  rfl

theorem shiftedConnectionLinear_pow_vec (x : C') (k : ℕ) (W : bundleSectionSpace B hr) :
    ((shiftedConnectionLinear B hr hrad x ^ k) W).vec = (shiftedConnection B x)^[k] W.vec := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, Function.iterate_succ_apply, shiftedConnectionLinear_vec]

theorem mem_sectionsOfGrowthLe_iff (x : C') (t : ℝ) (W : bundleSectionSpace B hr) :
    W.vec ∈ sectionsOfGrowthLe B x t r ↔ ∀ s : ℝ, t < s → ∃ K : ℝ, ∀ k : ℕ,
      ‖(shiftedConnectionLinear B hr hrad x ^ k) W‖ ≤ K * s ^ k := by
  simp only [sectionsOfGrowthLe, Set.mem_setOf_eq, normedSections.norm_def, shiftedConnectionLinear_pow_vec]
  exact ⟨fun h => h.2, fun h => ⟨W.vec_mem, h⟩⟩

theorem zero_mem_sectionsOfGrowthLe₂ (x : C') {t : ℝ} (ht : 0 ≤ t) :
    (0 : Fin B.n → MvPowerSeries (Fin g) C') ∈ sectionsOfGrowthLe B x t r := by
  have h := (mem_sectionsOfGrowthLe_iff B hr hrad x t 0).2 (fun s _ => ⟨0, fun k => by simp⟩)
  simpa using h

theorem add_mem_sectionsOfGrowthLe₂ (x : C') {t : ℝ} (ht : 0 ≤ t) {v w : Fin B.n → MvPowerSeries (Fin g) C'}
    (hv : v ∈ sectionsOfGrowthLe B x t r) (hw : w ∈ sectionsOfGrowthLe B x t r) : v + w ∈ sectionsOfGrowthLe B x t r := by
  set V : bundleSectionSpace B hr := normedSections.mk hr v hv.1
  set W : bundleSectionSpace B hr := normedSections.mk hr w hw.1
  have hV := (mem_sectionsOfGrowthLe_iff B hr hrad x t V).1 hv
  have hW := (mem_sectionsOfGrowthLe_iff B hr hrad x t W).1 hw
  have e : v + w = (V + W).vec := rfl
  rw [e]
  refine (mem_sectionsOfGrowthLe_iff B hr hrad x t (V + W)).2 fun s hs => ?_
  obtain ⟨K1, hK1⟩ := hV s hs
  obtain ⟨K2, hK2⟩ := hW s hs
  refine ⟨max K1 K2, fun k => ?_⟩
  have h0 : 0 ≤ s ^ k := pow_nonneg (ht.trans hs.le) k
  rw [map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (hK1 k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
  · exact (hK2 k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)

theorem growth_neg (x : C') {t : ℝ} {w : Fin B.n → MvPowerSeries (Fin g) C'}
    (hw : w ∈ sectionsOfGrowthLe B x t r) : -w ∈ sectionsOfGrowthLe B x t r := by
  set W : bundleSectionSpace B hr := normedSections.mk hr w hw.1
  have hW := (mem_sectionsOfGrowthLe_iff B hr hrad x t W).1 hw
  have e : -w = (-W).vec := rfl
  rw [e]
  refine (mem_sectionsOfGrowthLe_iff B hr hrad x t (-W)).2 fun s hs => ?_
  obtain ⟨K, hK⟩ := hW s hs
  exact ⟨K, fun k => by rw [map_neg, norm_neg]; exact hK k⟩

theorem sum_mem_sectionsOfGrowthLe (x : C') {t : ℝ} (ht : 0 ≤ t) {ι : Type*} (s : Finset ι)
    (w : ι → Fin B.n → MvPowerSeries (Fin g) C') (hw : ∀ i ∈ s, w i ∈ sectionsOfGrowthLe B x t r) :
    ∑ i ∈ s, w i ∈ sectionsOfGrowthLe B x t r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_sectionsOfGrowthLe₂ B hr hrad x ht
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact add_mem_sectionsOfGrowthLe₂ B hr hrad x ht (hw j (Finset.mem_insert_self _ _))
      (ih fun i hi => hw i (Finset.mem_insert_of_mem hi))

theorem mem_sectionsOfGrowthLe_of_norm_sub_le {x y : C'} {t : ℝ} (ht : 0 ≤ t) (hxy : ‖x - y‖ ≤ t)
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ sectionsOfGrowthLe B x t r) :
    w ∈ sectionsOfGrowthLe B y t r := by
  set W : bundleSectionSpace B hr := normedSections.mk hr w hw.1 with hWdef
  have hWv : W.vec = w := rfl
  have h1 := (mem_sectionsOfGrowthLe_iff B hr hrad x t W).1 (by rw [hWv]; exact hw)
  rw [← hWv]
  refine (mem_sectionsOfGrowthLe_iff B hr hrad y t W).2 fun s hs => ?_
  obtain ⟨K, hK⟩ := h1 s hs
  have hs0 : 0 < s := lt_of_le_of_lt ht hs
  refine ⟨max K 0, fun k => ?_⟩
  set A := shiftedConnectionLinear B hr hrad x with hAdef
  have hA : shiftedConnectionLinear B hr hrad y = A + (x - y) • (1 : Module.End C' (bundleSectionSpace B hr)) := by
    simp only [hAdef, shiftedConnectionLinear, sub_smul]
    abel
  have hc : Commute A ((x - y) • (1 : Module.End C' (bundleSectionSpace B hr))) :=
    (Commute.one_right A).smul_right (x - y)
  let ev : Module.End C' (bundleSectionSpace B hr) →+ bundleSectionSpace B hr :=
    { toFun := fun T => T W, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hev : ∀ T, ev T = T W := fun _ => rfl
  rw [hA, hc.add_pow', ← hev, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (le_max_right _ _) (pow_nonneg hs0.le k)) fun m hm => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hm
  rw [map_nsmul]
  refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
  rw [hev, smul_pow, one_pow, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_smul, norm_smul, norm_pow]
  have hKm : ‖(A ^ m.1) W‖ ≤ max K 0 * s ^ m.1 :=
    (hK m.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hs0.le _))
  calc ‖x - y‖ ^ m.2 * ‖(A ^ m.1) W‖ ≤ s ^ m.2 * (max K 0 * s ^ m.1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hxy.trans hs.le) _) hKm (norm_nonneg _)
          (pow_nonneg hs0.le _)
    _ = max K 0 * s ^ k := by rw [← hm, pow_add]; ring

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
