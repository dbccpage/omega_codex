import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.JointIntegrability
import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaConvergence.SupportBound
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalJointIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem sig_e (b : Q.y.K) : Q.σ (Q.e.f b) = Q.e.f b := (Q.fix _).2 ⟨b, rfl⟩
theorem sig_d : Q.σ Q.δv = -Q.δv := by rw [QL.δv, Q.ext, G.δσ, map_neg]
theorem local_delta_ne_zero : Q.δv ≠ 0 := by
  rw [QL.δv]; exact (map_ne_zero (algebraMap k Q.x.K)).2 G.δne

theorem act_mul {n : ℕ} (s g g' : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act s (g * g') = Q.act (Q.act s g) g' := by
  simp only [QL.act, QL.entrywiseConjugate, Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc]

theorem exists_norm_bound_of_embedding_le (M : ℝ) : ∃ B : ℝ, ∀ b : Q.y.K, ‖Q.e.f b‖ ≤ M → ‖b‖ ≤ B := by
  have hc : ContinuousAt Q.e.f 0 := Q.e.cont.continuousAt
  have hM : (0:ℝ) < 1 / (max M 1 + 1) := by positivity
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hc _ hM
  refine ⟨ε⁻¹, fun b hb => ?_⟩
  by_contra hlt0
  have hlt := not_le.1 hlt0
  have hbpos : 0 < ‖b‖ := lt_trans (inv_pos.2 hε) hlt
  have hb0 : b ≠ 0 := norm_pos_iff.1 hbpos
  have h1 : dist b⁻¹ 0 < ε := by
    rw [dist_zero_right, norm_inv]; exact (inv_lt_comm₀ hε hbpos).1 hlt
  have h2 := hball h1
  rw [map_zero, dist_zero_right, map_inv₀, norm_inv] at h2
  have hf0 : 0 < ‖Q.e.f b‖ := norm_pos_iff.2 ((map_ne_zero Q.e.f).2 hb0)
  rw [one_div, inv_lt_inv₀ hf0 (by positivity)] at h2
  linarith [le_max_left M 1]

theorem loc_const {n : ℕ} {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    {E : Type} [TopologicalSpace E] (f : E → Matrix (Fin n) (Fin n) Q.x.K) (hf : Continuous f)
    (hu : ∀ q, IsUnit (f q).det) (s : Matrix (Fin n) (Fin n) Q.x.K) :
    Continuous fun q => Φ (Q.act s (f q)) := by
  obtain ⟨V, hV, hinv⟩ := hΦ.2.1
  rw [continuous_iff_continuousAt]; intro q0
  have hc : Continuous fun q => (f q0)⁻¹ * f q := continuous_const.mul hf
  have h1 : (f q0)⁻¹ * f q0 = 1 := Matrix.nonsing_inv_mul _ (hu q0)
  have hev : ∀ᶠ q in 𝓝 q0, (f q0)⁻¹ * f q ∈ V := by
    have h2 : Tendsto (fun q => (f q0)⁻¹ * f q) (𝓝 q0) (𝓝 1) := by
      have := hc.continuousAt (x := q0); rw [ContinuousAt, h1] at this; exact this
    exact h2 hV
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hev] with q hq
  have e : f q = f q0 * ((f q0)⁻¹ * f q) := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu q0), Matrix.one_mul]
  rw [e, act_mul, hinv _ _ hq]

theorem supp_bdd {n : ℕ} {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    ∃ M : ℝ, ∀ s, Φ s ≠ 0 → ∀ a b, ‖s a b‖ ≤ M := by
  have hcont : Continuous fun s : Matrix (Fin n) (Fin n) Q.x.K => ∑ a, ∑ b, ‖s a b‖ := by fun_prop
  obtain ⟨M, hM⟩ := hΦ.2.2.1.isCompact.bddAbove_image hcont.continuousOn
  refine ⟨M, fun s hs a b => ?_⟩
  have h1 : ∑ a, ∑ b, ‖s a b‖ ≤ M := hM ⟨s, subset_tsupport _ hs, rfl⟩
  have h2 : ‖s a b‖ ≤ ∑ b, ‖s a b‖ :=
    Finset.single_le_sum (f := fun b => ‖s a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  have h3 : ∑ b, ‖s a b‖ ≤ ∑ a, ∑ b, ‖s a b‖ :=
    Finset.single_le_sum (f := fun a => ∑ b, ‖s a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)
  linarith

theorem box_cpt {a b : ℕ} {K : Type} [NormedField K] [ProperSpace K] (M : ℝ) :
    IsCompact {S : Matrix (Fin a) (Fin b) K | ∀ i j, ‖S i j‖ ≤ M} := by
  have e : {S : Matrix (Fin a) (Fin b) K | ∀ i j, ‖S i j‖ ≤ M} =
      Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Metric.closedBall (0 : K) M)) := by
    ext S
    show (∀ i j, ‖S i j‖ ≤ M) ↔ ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, S i j ∈ Metric.closedBall (0 : K) M
    simp only [Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  rw [e]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem box_bound {a b : ℕ} {K : Type} [NormedField K] [ProperSpace K] {E : Type} [SeminormedAddCommGroup E]
    (f : Matrix (Fin a) (Fin b) K → E) (hf : Continuous f) (M : ℝ) :
    ∃ B : ℝ, ∀ S, (∀ i j, ‖S i j‖ ≤ M) → ‖f S‖ ≤ B := by
  obtain ⟨B, hB⟩ := (box_cpt M).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B, fun S hS => hB S hS⟩

theorem integ_of {E : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [T2Space E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {n : ℕ} {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (s : Matrix (Fin n) (Fin n) Q.x.K)
    (f : E → Matrix (Fin n) (Fin n) Q.x.K) (hf : Continuous f) (hu : ∀ q, IsUnit (f q).det)
    (c : E → ℂ) (hc : Continuous c)
    (hprop : ∀ M : ℝ, ∃ C : Set E, IsCompact C ∧ ∀ q, (∀ a b, ‖Q.act s (f q) a b‖ ≤ M) → q ∈ C) :
    Integrable (fun q => Φ (Q.act s (f q)) * c q) μ := by
  obtain ⟨M, hM⟩ := supp_bdd Q hΦ
  obtain ⟨C, hC, hq⟩ := hprop M
  refine ((loc_const Q hΦ f hf hu s).mul hc).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro hC (fun q hq' => ?_)
  by_contra hne
  exact hq' (hq q (hM _ (left_ne_zero_of_mul hne)))

end ArtinGaloisProofs.InertOrbitalJointIntegrability
