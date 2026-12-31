import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.IntegralSubring
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.UnitCriterion
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_bound_lt_one_of_tendsto_atBot {X : Type} [NormedAddCommGroup X] (g : ℤ → X) (hg : Tendsto g atBot (𝓝 0)) (m : ℤ)
    (h : ∀ i < m, ‖g i‖ < 1) : ∃ ρ' : ℝ, 0 ≤ ρ' ∧ ρ' < 1 ∧ ∀ i < m, ‖g i‖ ≤ ρ' := by
  obtain ⟨M, hM⟩ := Filter.eventually_atBot.1 ((hg.norm.eventually (gt_mem_nhds (show ‖(0 : X)‖ < 1 / 2 by norm_num))))
  by_cases hs : (Finset.Ico M m).Nonempty
  · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ (fun i => ‖g i‖) hs
    have hi0m : i0 < m := (Finset.mem_Ico.1 hi0).2
    refine ⟨max (1 / 2) ‖g i0‖, by positivity, max_lt (by norm_num) (h i0 hi0m), fun i hi => ?_⟩
    by_cases hiM : i < M
    · exact (hM i hiM.le).le.trans (le_max_left _ _)
    · exact (hmax i (Finset.mem_Ico.2 ⟨not_lt.1 hiM, hi⟩)).trans (le_max_right _ _)
  · refine ⟨1 / 2, by norm_num, by norm_num, fun i hi => ?_⟩
    by_cases hiM : i ≤ M
    · exact (hM i hiM).le
    · exact absurd ⟨i, Finset.mem_Ico.2 ⟨(not_le.1 hiM).le, hi⟩⟩ hs

theorem exists_uniform_bound_lt_one_of_tendsto_atBot {X : Type} [NormedAddCommGroup X] {n : ℕ} (g : Fin (n + 1) → ℤ → X) (hg : ∀ j, Tendsto (g j) atBot (𝓝 0))
    (m : Fin (n + 1) → ℤ) (h : ∀ j, ∀ i < m j, ‖g j i‖ < 1) : ∃ ρ' : ℝ, 0 ≤ ρ' ∧ ρ' < 1 ∧ ∀ j, ∀ i < m j, ‖g j i‖ ≤ ρ' := by
  choose ρ h0 h1 h2 using fun j => exists_bound_lt_one_of_tendsto_atBot (g j) (hg j) (m j) (h j)
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ ρ Finset.univ_nonempty
  exact ⟨ρ j0, h0 j0, h1 j0, fun j i hi => (h2 j i hi).trans (hj0 j (Finset.mem_univ j))⟩

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}

theorem exists_first_norm_co_eq_one (S : Sv P r) {d y : S.K} (hdn : ‖d‖ ≤ 1) (hy : d * y = 1) (hyn : ‖y‖ ≤ 1) (j : Fin (r + 1)) :
    ∃ m, ‖S.C.co d j m‖ = 1 ∧ ∀ i < m, ‖S.C.co d j i‖ < 1 := by
  have td : Tendsto (S.C.co d j) atBot (𝓝 0) := ((S.C.rg _).1 ⟨d, rfl⟩).2 j
  have ty : Tendsto (S.C.co y j) atBot (𝓝 0) := ((S.C.rg _).1 ⟨y, rfl⟩).2 j
  have hle : ∀ i, ‖S.C.co d j i‖ ≤ 1 := fun i => (norm_co_le_norm S.C.toLr d j i).trans hdn
  have hex : ∃ i, ‖S.C.co d j i‖ = 1 := by
    by_contra hne
    push Not at hne
    have hlt : ∀ i, ‖S.C.co d j i‖ < 1 := fun i => lt_of_le_of_ne (hle i) (hne i)
    obtain ⟨M2, hM2⟩ := Filter.eventually_atBot.1 ((ty.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ_[l])‖ < 1 / 2 by norm_num))))
    obtain ⟨ρ1, h0, h1, h2⟩ := exists_bound_lt_one_of_tendsto_atBot (S.C.co d j) td (-M2 + 1) fun i _ => hlt i
    have hs := S.C.mu d y j 0
    rw [hy, co_one_apply_eq_ite] at hs
    simp only [if_true] at hs
    have hb : ∀ i, ‖S.C.co d j i * S.C.co y j (0 - i)‖ ≤ max ρ1 (1 / 2) := by
      intro i
      rw [norm_mul]
      by_cases hi : i < -M2 + 1
      · calc ‖S.C.co d j i‖ * ‖S.C.co y j (0 - i)‖ ≤ ρ1 * 1 :=
              mul_le_mul (h2 i hi) ((norm_co_le_norm S.C.toLr y j _).trans hyn) (norm_nonneg _) h0
          _ ≤ max ρ1 (1 / 2) := by rw [mul_one]; exact le_max_left _ _
      · calc ‖S.C.co d j i‖ * ‖S.C.co y j (0 - i)‖ ≤ 1 * (1 / 2) :=
              mul_le_mul (hle i) (hM2 _ (by omega)).le (norm_nonneg _) zero_le_one
          _ ≤ max ρ1 (1 / 2) := by rw [one_mul]; exact le_max_right _ _
    have := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (le_max_of_le_right (by norm_num : (0 : ℝ) ≤ 1 / 2)) hb
    rw [hs.tsum_eq, norm_one] at this
    exact absurd this (not_le.2 (max_lt h1 (by norm_num)))
  obtain ⟨M, hM⟩ := Filter.eventually_atBot.1 ((td.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ_[l])‖ < 1 by norm_num))))
  obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd (P := fun i => ‖S.C.co d j i‖ = 1)
    ⟨M, fun z hz => by by_contra h; push Not at h; exact absurd hz (ne_of_lt (hM z h.le))⟩ hex
  exact ⟨m, hm, fun i hi => lt_of_le_of_ne (hle i) fun h => absurd (hmin i h) (not_le.2 hi)⟩

theorem coeff_inverse_mem_field (S : Sv P r) {d y : S.K} (hd : ∀ j n, S.C.co d j n ∈ k.1) (hdn : ‖d‖ ≤ 1) (hy : d * y = 1) (hyn : ‖y‖ ≤ 1) :
    ∀ j n, S.C.co y j n ∈ k.1 := by
  choose m hm1 hm2 using exists_first_norm_co_eq_one S hdn hy hyn
  obtain ⟨ρ', h0, h1, h2⟩ := exists_uniform_bound_lt_one_of_tendsto_atBot (S.C.co d) (fun j => ((S.C.rg _).1 ⟨d, rfl⟩).2 j) m hm2
  have hne : ∀ j, S.C.co d j (m j) ≠ 0 := fun j h => by have := hm1 j; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨y', hy'K, hdy', -⟩ := exists_inv_mem_coeffSubringSeries S.C k.1.toSubring (isClosed_finiteExtension_padicComplex k) (z := d) hd m ρ' h0 h1
    (fun j => ⟨(S.C.co d j (m j))⁻¹, k.1.inv_mem (hd j (m j)), mul_inv_cancel₀ (hne j), by rw [norm_inv, hm1 j, inv_one]⟩)
    (fun j i => (norm_co_le_norm S.C.toLr d j i).trans hdn) (fun j i hi => h2 j i hi)
  have e : y = y' := by
    calc y = y * (d * y') := by rw [hdy', mul_one]
      _ = (d * y) * y' := by ring
      _ = y' := by rw [hy, one_mul]
  rw [e]
  exact hy'K
end D
