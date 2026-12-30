import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.ClassProjectorReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GaussNormRecentering
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem MvPowerSeries Filter Topology

noncomputable section

theorem exists_separated_representatives {K : Type*} [NormedAddCommGroup K] [DecidableEq K] (R : Finset K) {t : ℝ}
    (ht : 0 ≤ t) : ∃ T ⊆ R, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → t < ‖a - b‖) ∧
      ∀ y ∈ R, ∃ a ∈ T, ‖y - a‖ ≤ t := by
  induction R using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | insert y R hy ih =>
    obtain ⟨T, hTR, hT1, hT2⟩ := ih
    by_cases h : ∃ a ∈ T, ‖y - a‖ ≤ t
    · refine ⟨T, hTR.trans (Finset.subset_insert _ _), hT1, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact h
      · exact hT2 z hz
    · push_neg at h
      refine ⟨insert y T, Finset.insert_subset_insert _ hTR, fun a ha b hb hab => ?_,
        fun z hz => ?_⟩
      · rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · exact h b hb'
        · rw [norm_sub_rev]; exact h a ha'
        · exact hT1 a ha' b hb' hab
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨z, Finset.mem_insert_self _ _, by simpa using ht⟩
        · obtain ⟨a, ha, hza⟩ := hT2 z hz
          exact ⟨a, Finset.mem_insert_of_mem ha, hza⟩

theorem class_poly_choice {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → K) (x : K) {t : ℝ}
    (ht : 0 < t) (S : Finset ι) (hS : ∀ i, i ∈ S ↔ ‖X i - x‖ ≤ t) :
    ∃ lam : K, t < ‖lam‖ ∧ ∀ ε : ℝ, 0 < ε → ∃ P : Polynomial K, ∀ i,
      discGaussNorm (X i) ‖lam‖ ((if i ∈ S then 1 else 0) - P) ≤ ε := by
  classical
  obtain ⟨T, -, hT1, hT2⟩ := exists_separated_representatives (insert x (Finset.univ.image X)) ht.le
  obtain ⟨μ, htμ, hμ⟩ : ∃ μ : ℝ, t < μ ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → μ < ‖a - b‖ := by
    set D : Finset ℝ := ((T ×ˢ T).filter (fun q => q.1 ≠ q.2)).image (fun q => ‖q.1 - q.2‖)
    by_cases hD : D.Nonempty
    · have hmin : t < D.min' hD := by
        obtain ⟨v, hv, hv'⟩ := Finset.mem_image.mp (D.min'_mem hD)
        rw [Finset.mem_filter, Finset.mem_product] at hv
        rw [← hv']
        exact hT1 _ hv.1.1 _ hv.1.2 hv.2
      refine ⟨(t + D.min' hD) / 2, by linarith, fun a ha b hb hab => ?_⟩
      have : ‖a - b‖ ∈ D := Finset.mem_image.mpr ⟨(a, b), by simp [ha, hb, hab], rfl⟩
      have := D.min'_le _ this
      linarith
    · refine ⟨t + 1, by linarith, fun a ha b hb hab => ?_⟩
      exact absurd ⟨_, Finset.mem_image.mpr ⟨(a, b), by simp [ha, hb, hab], rfl⟩⟩ hD
  obtain ⟨lam, hlam1, hlam2⟩ := exists_lt_norm_lt_of_isAlgClosed (K := K) (by linarith) htμ
  refine ⟨lam, hlam1, fun ε hε => ?_⟩
  have hμ0 : 0 < μ := by linarith
  obtain ⟨tx, htxT, htx⟩ := hT2 x (Finset.mem_insert_self _ _)
  have hrun := (rungeDiscUnion_thm.{0, 0, 0} K) (T : Type) (fun a : T => (a : K)) μ hμ0
    (fun a b hab => hμ a a.2 b b.2 (fun h => hab (Subtype.ext h)))
  obtain ⟨Q, hQ⟩ := hrun.1 ⟨tx, htxT⟩
  obtain ⟨N, hN⟩ := hQ ε hε
  refine ⟨Q N, fun i => ?_⟩
  obtain ⟨ti, htiT, hti⟩ := hT2 (X i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem X
    (Finset.mem_univ i)))
  have hiff : i ∈ S ↔ ti = tx := by
    rw [hS]
    constructor
    · intro h
      by_contra hne
      have h1 := hμ ti htiT tx htxT hne
      have h2 : ‖ti - tx‖ ≤ t := by
        have e : ti - tx = (ti - X i) + ((X i - x) + (x - tx)) := by abel
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_sub_rev]; exact hti
        · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h htx)
      linarith
    · intro h
      have e : X i - x = (X i - ti) + (ti - x) := by abel
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hti ?_)
      rw [h, norm_sub_rev]; exact htx
  have hj := hN N le_rfl ⟨ti, htiT⟩
  have hrec := gauss_recenter (lt_trans ht hlam1) hlam2.le ti (X i)
    (hti.trans htμ.le) ((if i ∈ S then 1 else 0) - Q N)
  refine hrec.trans ?_
  have heq : ((if i ∈ S then 1 else 0) - Q N : Polynomial K) =
      -(Q N - if (⟨tx, htxT⟩ : T) = ⟨ti, htiT⟩ then 1 else 0) := by
    have : ((⟨tx, htxT⟩ : T) = ⟨ti, htiT⟩) ↔ i ∈ S := by
      rw [hiff, Subtype.mk.injEq]; exact eq_comm
    by_cases h : i ∈ S
    · rw [if_pos h, if_pos (this.mpr h)]; ring
    · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]; ring
  rw [heq, discGaussNorm_neg₂ hμ0]
  exact hj

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
