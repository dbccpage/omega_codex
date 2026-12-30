import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.PositiveDistance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.Basic

namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem fr_β_cont_atEveryPrime : Continuous D.β := by
  have hφ : Isometry (fun c : ℤ_[p] => D.io (GaussFieldAbelConverse.zc p c)) := Isometry.of_dist_eq (fun c c' => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, D.norm_embedding_padicInt])
  have e : D.β = fun a => ∑ i, D.io (GaussFieldAbelConverse.zc p (a i)) * D.β (Pi.single i 1) := funext D.β_lin
  rw [e]
  exact continuous_finsetSum _ (fun i _ => (hφ.continuous.comp (continuous_apply i)).mul continuous_const)

theorem fr_sep_one_atEveryPrime (y : D.K) (hy : ∀ a, y ≠ D.β a) : ∃ δ > 0, ∀ a, δ ≤ ‖y - D.β a‖ := by
  obtain ⟨a0, -, ha0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (((continuous_const (y := y)).sub (fr_β_cont_atEveryPrime D)).norm.continuousOn (s := Set.univ))
  exact ⟨‖y - D.β a0‖, norm_pos_iff.2 (sub_ne_zero.2 (hy a0)), fun a => ha0 (Set.mem_univ a)⟩

theorem fr_sep_atEveryPrime (S : Finset D.K) : (∀ y ∈ S, ∀ a, y ≠ D.β a) → ∃ δ > 0, ∀ y ∈ S, ∀ a, δ ≤ ‖y - D.β a‖ := by
  classical
  refine Finset.induction_on S (fun _ => ⟨1, one_pos, by simp⟩) (fun y S _ ih hS => ?_)
  obtain ⟨δ1, h1, hδ1⟩ := ih (fun y' hy' => hS y' (Finset.mem_insert_of_mem hy'))
  obtain ⟨δ2, h2, hδ2⟩ := fr_sep_one_atEveryPrime D y (hS y (Finset.mem_insert_self y S))
  refine ⟨min δ1 δ2, lt_min h1 h2, fun y' hy' a => ?_⟩
  rcases Finset.mem_insert.1 hy' with rfl | hy'
  · exact (min_le_right _ _).trans (hδ2 a)
  · exact (min_le_left _ _).trans (hδ1 y' hy' a)

theorem fr_far_atEveryPrime (S : Finset D.K) (hS : ∀ y ∈ S, ∀ a, y ≠ D.β a) :
    ∃ n0 : ℕ, ∀ n, n0 ≤ n → ∀ y ∈ S, ∀ a, expConvergenceRadius p ≤ ‖y - D.β a‖ * D.r n := by
  obtain ⟨δ, hδ, hδS⟩ := fr_sep_atEveryPrime D S hS
  have hcr : 0 < ‖D.cr‖ := norm_pos_iff.2 D.planeConstantNeZero
  have ht : Tendsto (fun n : ℕ => (p : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨n0, hn0⟩ := (ht.eventually_ge_atTop (expConvergenceRadius p / (δ * ‖D.cr‖))).exists_forall_of_atTop
  refine ⟨n0, fun n hn y hy a => ?_⟩
  have h1 := hn0 n hn
  have h2 := hδS y hy a
  unfold PBAtEveryPrime.r
  rw [div_le_iff₀ (by positivity)] at h1
  calc expConvergenceRadius p ≤ (p : ℝ) ^ n * (δ * ‖D.cr‖) := h1
    _ = δ * ((p : ℝ) ^ n * ‖D.cr‖) := by ring
    _ ≤ ‖y - D.β a‖ * ((p : ℝ) ^ n * ‖D.cr‖) := mul_le_mul_of_nonneg_right h2 (by positivity)

end

end AbsoluteGrothendieck.ConstantClassPlane.Free
