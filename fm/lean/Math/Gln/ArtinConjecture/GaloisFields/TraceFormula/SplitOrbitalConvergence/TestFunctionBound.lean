import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalConvergence.JointContinuity
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitalJointIntegrability
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

theorem phi_cont {n : ℕ} {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hT : Q.Test ω Φ)
    (s : Matrix (Fin n) (Fin n) Q.x.K) (hs : IsUnit s.det) : ContinuousAt Φ s := by
  obtain ⟨V, hV, hinv⟩ := hT.1
  have hf : Continuous fun t : Matrix (Fin n) (Fin n) Q.x.K => s⁻¹ * t := continuous_const.matrix_mul continuous_id
  have hf1 : s⁻¹ * s = 1 := Matrix.nonsing_inv_mul s hs
  have h1 : ∀ᶠ t in 𝓝 s, s⁻¹ * t ∈ V := by
    have := hf.continuousAt (x := s)
    rw [ContinuousAt, hf1] at this
    exact this hV
  have h2 : ∀ᶠ t in 𝓝 s, IsUnit (s⁻¹ * t).det := by
    have hd : Continuous fun t : Matrix (Fin n) (Fin n) Q.x.K => (s⁻¹ * t).det := hf.matrix_det
    have ho : IsOpen {t : Matrix (Fin n) (Fin n) Q.x.K | (s⁻¹ * t).det ≠ 0} := isOpen_ne_fun hd continuous_const
    have hm : s ∈ {t : Matrix (Fin n) (Fin n) Q.x.K | (s⁻¹ * t).det ≠ 0} := by
      simp only [Set.mem_setOf_eq, hf1, det_one]; exact one_ne_zero
    filter_upwards [ho.mem_nhds hm] with t ht
    exact isUnit_iff_ne_zero.2 ht
  have h3 : ∀ᶠ t in 𝓝 s, Φ t = Φ s := by
    filter_upwards [h1, h2] with t ht1 ht2
    have := hinv s 1 (s⁻¹ * t) (mem_of_mem_nhds hV) ht1 (by simp) ht2
    rwa [inv_one, one_mul, Matrix.mul_nonsing_inv_cancel_left _ _ hs] at this
  exact continuousAt_const.congr (h3.mono fun t ht => ht.symm)

theorem entry_bound {n : ℕ} {C : Set (Matrix (Fin n) (Fin n) Q.x.K)} (hC : IsCompact C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ C, ∀ i c, ‖s i c‖ ≤ R := by
  have hc : Continuous fun s : Matrix (Fin n) (Fin n) Q.x.K => (fun i c => s i c : Fin n → Fin n → Q.x.K) :=
    continuous_pi fun i => continuous_pi fun c => continuous_apply_apply i c
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max R 0, le_max_right _ _, fun s hs i c => ?_⟩
  have := hR s hs
  exact ((norm_le_pi_norm (fun c => s i c) c).trans (norm_le_pi_norm (fun i c => s i c) i)).trans (this.trans (le_max_left _ _))

theorem supp_bdd {n : ℕ} (hn : 1 ≤ n) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hT : Q.Test ω Φ)
    (κ : Q.x.K) (hκ : κ ≠ 0) : ∃ R : ℝ, ∀ s, Φ s ≠ 0 → s.det = κ → ∀ i c, ‖s i c‖ ≤ R := by
  obtain ⟨C, hC, hCu, hsupp⟩ := hT.2.1
  obtain ⟨Rc, hRc0, hRc⟩ := entry_bound Q hC
  by_cases hne : C.Nonempty
  swap
  · refine ⟨0, fun s hs _ => ?_⟩
    obtain ⟨_, z, hz⟩ := hsupp s hs
    exact absurd ⟨_, hz⟩ hne
  obtain ⟨s0, hs0, hmin⟩ := hC.exists_isMinOn hne (continuous_norm.comp (continuous_id.matrix_det)).continuousOn
  set m := ‖s0.det‖
  have hm : 0 < m := norm_pos_iff.2 (hCu s0 hs0).ne_zero
  have hκn : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  set lo := min 1 (m / ‖κ‖)
  have hlo : 0 < lo := lt_min one_pos (div_pos hm hκn)
  refine ⟨Rc / lo, fun s hs hd i c => ?_⟩
  obtain ⟨_, z, hz⟩ := hsupp s hs
  have hzm : m ≤ ‖(z : Q.x.K)‖ ^ n * ‖κ‖ := by
    have := hmin hz
    simp only [Function.comp_apply, Set.mem_setOf_eq, id] at this
    rw [det_smul, hd, norm_mul, norm_pow, Fintype.card_fin] at this
    exact this
  have hz0 : 0 < ‖(z : Q.x.K)‖ := norm_pos_iff.2 z.ne_zero
  have hzlo : lo ≤ ‖(z : Q.x.K)‖ := by
    by_cases h1 : 1 ≤ ‖(z : Q.x.K)‖
    · exact (min_le_left _ _).trans h1
    · rw [not_le] at h1
      have hp : ‖(z : Q.x.K)‖ ^ n ≤ ‖(z : Q.x.K)‖ := pow_le_of_le_one hz0.le h1.le (by omega)
      have : m / ‖κ‖ ≤ ‖(z : Q.x.K)‖ ^ n := by rw [div_le_iff₀ hκn]; exact hzm
      exact (min_le_right _ _).trans (this.trans hp)
  have he := hRc _ hz i c
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul] at he
  rw [le_div_iff₀ hlo]
  calc ‖s i c‖ * lo ≤ ‖s i c‖ * ‖(z : Q.x.K)‖ := mul_le_mul_of_nonneg_left hzlo (norm_nonneg _)
    _ = ‖(z : Q.x.K)‖ * ‖s i c‖ := mul_comm _ _
    _ ≤ Rc := he

theorem phi_bdd {n : ℕ} {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hT : Q.Test ω Φ)
    (κ : Q.x.K) (hκ : κ ≠ 0) (R : ℝ) : ∃ M : ℝ, ∀ s, s.det = κ → (∀ i c, ‖s i c‖ ≤ R) → ‖Φ s‖ ≤ M := by
  set S : Set (Matrix (Fin n) (Fin n) Q.x.K) := {s | s.det = κ} ∩ Set.pi Set.univ (fun i => Set.pi Set.univ fun c => Metric.closedBall 0 R)
  have hS : IsCompact S := by
    refine IsCompact.inter_left ?_ (isClosed_eq (continuous_id.matrix_det) continuous_const)
    exact isCompact_univ_pi fun i => isCompact_univ_pi fun c => isCompact_closedBall 0 R
  have hcont : ContinuousOn Φ S := fun s hs =>
    (phi_cont Q hT s (by rw [hs.1]; exact isUnit_iff_ne_zero.2 hκ)).continuousWithinAt
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hcont
  refine ⟨M, fun s hd hb => hM s ⟨hd, fun i _ c _ => ?_⟩⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hb i c

end ArtinGaloisProofs.SplitOrbitalJointIntegrability
