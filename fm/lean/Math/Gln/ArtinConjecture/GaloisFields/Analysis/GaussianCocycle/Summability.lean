import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianCocycle.CombinationOfForms
set_option autoImplicit false
open Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GaussianConvergence
open ArtinGalois.Z

variable {J : Type} [Fintype J] [DecidableEq J]

theorem gaussAt_eq (H : J → Matrix J J ℂ) (α : Frac J) (t : J → ℝ) :
    gaussAt H α t = theta α (comb H t) (fun r => H r) := by
  unfold gaussAt theta
  rw [← comb_eq]
  rfl

theorem dom_of (H : J → Matrix J J ℂ) (hH : ∀ r, (H r : J → J → ℂ) ∈ Dom J) (s : J → ℝ)
    (hs : ∀ r, 0 ≤ s r) (hp : ∃ r, 0 < s r) : comb H s ∈ Dom J := by
  obtain ⟨r0, hr0⟩ := hp
  have := dom_comb H hH s hs r0 hr0
  rwa [← comb_eq] at this

theorem conv_of_good [Nonempty J] (H : J → Matrix J J ℂ) (hH : ∀ r, (H r : J → J → ℂ) ∈ Dom J)
    (α : Frac J) (hα : Good α) :
    (∀ t : J → ℝ, (∀ r, 0 < t r) → Summable fun l : J → ℂ => α l ((∑ r, (t r : ℂ) • H r) *ᵥ star l) *
      Complex.exp (-herm (∑ r, (t r : ℂ) • H r) l l) * (Matrix.of fun r => H r *ᵥ star l).det) ∧
    IntegrableOn (gaussAt H α) {t : J → ℝ | ∀ r, 0 < t r} := by
  obtain ⟨r0⟩ := ‹Nonempty J›
  refine ⟨fun t ht => ?_, ?_⟩
  · have hs := ArtinGaloisProofs.ThetaSmoothness.term_summable ArtinGalois.Z.theta_decay_at_infinity_holds hα (dom_of H hH t (fun r => (ht r).le) ⟨r0, ht r0⟩)
      (fun r => H r)
    unfold ArtinGaloisProofs.ThetaSmoothness.term at hs
    rw [comb_eq] at hs
    exact hs
  · obtain ⟨Q, hQ⟩ : ∃ Q : J → J → J → ℂ, ∀ r, Q r = H r := ⟨fun r => H r, fun _ => rfl⟩
    have hgQ : ∀ t, gaussAt H α t = theta α (comb H t) Q := fun t => by
      rw [gaussAt_eq]
      congr 1
      funext r
      exact (hQ r).symm
    have hO : MeasurableSet {t : J → ℝ | ∀ r, 0 < t r} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun r => measurableSet_lt measurable_const (measurable_pi_apply r)
    have hcont : ContinuousOn (gaussAt H α) {t : J → ℝ | ∀ r, 0 < t r} := by
      have hd : ContinuousOn (fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2) (Dom J ×ˢ Set.univ) :=
        (ArtinGalois.Z.theta_decay_at_infinity_holds J α hα).1.continuousOn
      have hf : Continuous (fun t : J → ℝ => ((comb H t, Q) : (J → J → ℂ) × (J → J → J → ℂ))) :=
        (comb_cont H).prodMk continuous_const
      have h2 := ContinuousOn.comp hd hf.continuousOn
        (fun t ht => by
          have ht' : ∀ r, 0 < t r := ht
          exact ⟨dom_of H hH t (fun r => (ht' r).le) ⟨r0, ht' r0⟩, Set.mem_univ _⟩)
      exact h2.congr fun t _ => hgQ t
    have hCc : IsCompact (comb H '' ({s : J → ℝ | ∀ r, 0 ≤ s r} ∩ Metric.sphere 0 1)) :=
      S_compact.image (comb_cont H)
    have hCd : comb H '' ({s : J → ℝ | ∀ r, 0 ≤ s r} ∩ Metric.sphere 0 1) ⊆ Dom J := by
      rintro _ ⟨s, hs, rfl⟩
      exact dom_of H hH s hs.1 (S_pos hs)
    obtain ⟨Kc, hK0, hK⟩ := ArtinGaloisProofs.ThetaSmoothness.theta_bound ArtinGalois.Z.theta_decay_at_infinity_holds ArtinGalois.Z.thetaDecayAtZero_holds hα hCd hCc (2 * Fintype.card J)
    have hint : Integrable (fun t : J → ℝ => (Kc * (1 + ‖Q‖) ^ Fintype.card J *
        2 ^ Fintype.card J) * ∏ r, (1 + t r ^ 2)⁻¹) :=
      (Integrable.fintype_prod (f := fun _ x => (1 + x ^ 2)⁻¹) (μ := fun _ => volume)
        fun _ => integrable_inv_one_add_sq).const_mul _
    refine hint.integrableOn.mono' (hcont.aestronglyMeasurable hO)
      ((ae_restrict_iff' hO).mpr (ae_of_all _ fun t (ht : ∀ r, 0 < t r) => ?_))
    have hm : 0 < ‖t‖ := norm_pos_iff.mpr fun h => by
      have := ht r0
      rw [h] at this
      exact lt_irrefl _ this
    have hsS : ‖t‖⁻¹ • t ∈ {s : J → ℝ | ∀ r, 0 ≤ s r} ∩ Metric.sphere 0 1 := by
      refine ⟨fun r => ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hm.le) (ht r).le
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm.ne']
    have heq : comb H t = ‖t‖ • comb H (‖t‖⁻¹ • t) := by
      rw [← comb_smul, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
    rw [hgQ, heq]
    refine (hK _ ⟨_, hsS, rfl⟩ Q ‖t‖ hm).trans ?_
    calc Kc * (1 + ‖Q‖) ^ Fintype.card J *
          (if ‖t‖ ≤ 1 then ‖t‖ ^ (2 * Fintype.card J) else (‖t‖ ^ (2 * Fintype.card J))⁻¹)
        ≤ Kc * (1 + ‖Q‖) ^ Fintype.card J * (2 ^ Fintype.card J * ∏ r, (1 + t r ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (weight_le t) (by positivity)
      _ = _ := by ring

end ArtinGaloisProofs.GaussianConvergence
