import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.LandauLemma
import Gln.ArtinConjecture.GaloisFields.Analysis.LandauLemma.ZeroFactorisation
import Gln.ArtinConjecture.GaloisFields.Analysis.LandauLemma.NonvanishingBound
set_option autoImplicit false
open Complex Metric
noncomputable section
namespace ArtinGaloisProofs.landau

lemma norm_mprod (s : Multiset ℂ) (z : ℂ) :
    ‖(s.map fun ρ => z - ρ).prod‖ = (s.map fun ρ => ‖z - ρ‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

lemma const_mprod (s : Multiset ℂ) (c : ℝ) : (s.map fun _ => c).prod = c ^ s.card := by
  simp [Multiset.map_const', Multiset.prod_replicate]

lemma max_bound {G : ℂ → ℂ} {f' : ℂ → ℂ} {ρs : Multiset ℂ} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (hρ : ∀ ρ ∈ ρs, ‖ρ - z₀‖ ≤ r / 2) (hGan : AnalyticOnNhd ℂ G (closedBall z₀ r))
    (hf'1 : f' z₀ = 1) (hf'M : ∀ z ∈ closedBall z₀ r, ‖f' z‖ ≤ M)
    (hfeq : ∀ z ∈ closedBall z₀ r, f' z = (ρs.map fun ρ => z - ρ).prod * G z) :
    ∀ x ∈ closedBall z₀ r, ‖G x‖ ≤ M * ‖G z₀‖ := by
  have hz₀ : z₀ ∈ closedBall z₀ r := mem_closedBall_self hr.le
  have hK : 0 < (r / 2) ^ ρs.card := by positivity
  have hP0 : ‖(ρs.map fun ρ => z₀ - ρ).prod‖ ≤ (r / 2) ^ ρs.card := by
    rw [norm_mprod, ← const_mprod ρs (r / 2)]
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) ?_
    intro ρ hρs
    rw [norm_sub_rev]; exact hρ ρ hρs
  have h1 : ‖(ρs.map fun ρ => z₀ - ρ).prod‖ * ‖G z₀‖ = 1 := by
    rw [← norm_mul, ← hfeq z₀ hz₀, hf'1, norm_one]
  intro x hx
  have hD : DiffContOnCl ℂ G (ball z₀ r) := hGan.differentiableOn.diffContOnCl_ball subset_rfl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD ?_
    (by rwa [closure_ball z₀ hr.ne'])
  intro y hy
  rw [frontier_ball z₀ hr.ne'] at hy
  have hy' : y ∈ closedBall z₀ r := sphere_subset_closedBall hy
  have hyr : ‖y - z₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hy
  have hPy : (r / 2) ^ ρs.card ≤ ‖(ρs.map fun ρ => y - ρ).prod‖ := by
    rw [norm_mprod, ← const_mprod ρs (r / 2)]
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) ?_
    intro ρ hρs
    have h2 := hρ ρ hρs
    have h3 : ‖y - z₀‖ ≤ ‖y - ρ‖ + ‖ρ - z₀‖ := by
      calc ‖y - z₀‖ = ‖(y - ρ) + (ρ - z₀)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hy2 : ‖(ρs.map fun ρ => y - ρ).prod‖ * ‖G y‖ ≤ M := by
    rw [← norm_mul, ← hfeq y hy']; exact hf'M y hy'
  have hGy := norm_nonneg (G y)
  have hG0 := norm_nonneg (G z₀)
  have h4 : (r / 2) ^ ρs.card * ‖G y‖ ≤ (r / 2) ^ ρs.card * (M * ‖G z₀‖) := by
    calc (r / 2) ^ ρs.card * ‖G y‖ ≤ ‖(ρs.map fun ρ => y - ρ).prod‖ * ‖G y‖ :=
          mul_le_mul_of_nonneg_right hPy hGy
      _ ≤ M := hy2
      _ = M * (‖(ρs.map fun ρ => z₀ - ρ).prod‖ * ‖G z₀‖) := by rw [h1, mul_one]
      _ ≤ M * ((r / 2) ^ ρs.card * ‖G z₀‖) := by
          have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hf'M z₀ hz₀)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP0 hG0) hM0
      _ = (r / 2) ^ ρs.card * (M * ‖G z₀‖) := by ring
  exact le_of_mul_le_mul_left h4 hK

end ArtinGaloisProofs.landau

theorem ArtinGalois.LandauGramTools.landauLogDerivative_holds : ArtinGalois.LandauGramTools.LandauLogDerivative := by
  unfold ArtinGalois.LandauGramTools.LandauLogDerivative
  refine ⟨48, by norm_num, ?_⟩
  intro f z₀ r M hr hf hf0 hM
  have hz₀ : z₀ ∈ closedBall z₀ r := mem_closedBall_self hr.le
  have hM1 : 1 ≤ M := by
    have := hM z₀ hz₀
    have hp : 0 < ‖f z₀‖ := norm_pos_iff.mpr hf0
    nlinarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  set f' : ℂ → ℂ := fun z => (f z₀)⁻¹ * f z with hf'
  have hf'an : AnalyticOnNhd ℂ f' (closedBall z₀ r) := fun z hz => analyticAt_const.mul (hf z hz)
  have hf'1 : f' z₀ = 1 := inv_mul_cancel₀ hf0
  have hf'M : ∀ z ∈ closedBall z₀ r, ‖f' z‖ ≤ M := by
    intro z hz
    have hp : 0 < ‖f z₀‖ := norm_pos_iff.mpr hf0
    simp only [hf', norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ hp]
    linarith [hM z hz, mul_comm M ‖f z₀‖]
  obtain ⟨ρs, G, hρ, hcard, hGan, hGne, hfeq⟩ := ArtinGaloisProofs.landau.factor hr hf'an hf'1 hf'M
  have hGmax := ArtinGaloisProofs.landau.max_bound hr hρ hGan hf'1 hf'M hfeq
  have hsub : closedBall z₀ (r / 2) ⊆ closedBall z₀ r := closedBall_subset_closedBall (by linarith)
  refine ⟨ρs, fun z => f z₀ * G z, hρ, ?_, ?_, ?_, ?_⟩
  · have hl2 := Real.log_two_gt_d9
    have hl2p : 0 < Real.log 2 := by linarith
    refine hcard.trans ?_
    rw [div_le_iff₀ hl2p]
    nlinarith
  · exact fun z hz => analyticAt_const.mul (hGan z (hsub hz))
  · intro z hz
    refine ⟨mul_ne_zero hf0 (hGne z hz), ?_⟩
    have h := hfeq z (hsub hz)
    simp only [hf'] at h
    calc f z = f z₀ * ((f z₀)⁻¹ * f z) := by field_simp
      _ = _ := by rw [h]; ring
  · intro z hz
    have hz2 : z ∈ closedBall z₀ (r / 2) := closedBall_subset_closedBall (by linarith) hz
    have hGz : DifferentiableAt ℂ G z := (hGan z (hsub hz2)).differentiableAt
    rw [deriv_const_mul _ hGz, mul_div_mul_left _ _ hf0]
    have hbz : ∀ ε > 0, ‖deriv G z / G z‖ ≤ 48 * Real.log M / r + ε := by
      intro ε hε
      have hA : 0 < Real.log M + ε * r / 48 := by positivity
      have hb := ArtinGaloisProofs.landau.logDeriv_bound (g := G) (c := z₀) (R := r / 2)
        (A := Real.log M + ε * r / 48) (by linarith) hA
        (fun x hx => (hGan x (hsub (ball_subset_closedBall hx))).differentiableAt.differentiableWithinAt)
        (fun x hx => hGne x (ball_subset_closedBall hx))
        (by
          intro x hx
          refine (hGmax x (hsub (ball_subset_closedBall hx))).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc M = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
            _ ≤ _ := Real.exp_le_exp.mpr (by linarith [mul_pos hε hr]))
        z (by rwa [show r / 2 / 2 = r / 4 by ring])
      refine hb.trans (le_of_eq ?_)
      field_simp
      ring
    exact le_of_forall_pos_le_add hbz
