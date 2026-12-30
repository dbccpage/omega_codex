import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.LevelSubspace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.SpectralMeasureCombination
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.LevelSubspaceApproximation

theorem ArtinGalois.AutomorphicHeckeAnalysis.GoodApproximateIdentity.xApprG2_holds : ArtinGalois.AutomorphicHeckeAnalysis.GoodApproximateIdentity.XApprG2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GoodApproximateIdentity.XApprG2
  intro hXBr hAppr uniformSliceProperty hSp2 hS3 k _ _ r Z hr
  obtain ⟨jS, C, hS⟩ := uniformSliceProperty k r Z hr
  refine ⟨jS, fun j hj Sg L hL hU => ?_⟩
  obtain ⟨α, hα, hconv⟩ := hAppr k r Z hr Sg L hL hU
  choose κ hκ using fun i => (hα i).2.2
  refine ⟨α, κ, fun i => ⟨(hα i).1, (hκ i).1⟩, fun v B hG => ?_⟩
  obtain ⟨hH, hLv, hB, hSob⟩ := hG
  have hL2 : Z.L2 Sg v := ⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1⟩
  have hev : ∀ e > (0 : ℝ), ∀ᶠ i in atTop, ArtinGalois.AutomorphicHeckeAnalysis.GoodApproximateIdentity.Good Z Sg j L (e + B) (Z.R (α i) v) ∧
      Z.Sob j e (Z.R (α i) v - v) := by
    intro e he
    filter_upwards [hconv v j B hL2 hLv hSob e he] with i hi
    have hsum : Z.R (α i) v = (Z.R (α i) v - v) + v := (sub_add_cancel _ _).symm
    refine ⟨⟨hi.2 hH, lev_R Z (hα i).2.1, by linarith, ?_⟩, hi.1⟩
    rw [hsum]
    exact sobolev_bound_add Z he.le hB hi.1 hSob
  refine ⟨⟨1 + B, (hev 1 one_pos).mono fun i hi => hi.1⟩, Eventually.of_forall fun i => ?_, ?_⟩
  · intro ν d ν' d' h2 hSM G hG
    exact (hXBr hS3 hSp2 k r Z hr Sg v (α i) (κ i) ν d ν' d' hU hH (hα i).1 (hκ i).1 (hκ i).2 h2 hSM G hG).symm
  · intro ν d hSMv G hG ε hε
    obtain ⟨M, hM⟩ := hG.2
    set K : ℝ := |C * (L : ℝ) ^ C| with hK
    have hK0 : 0 ≤ K := abs_nonneg _
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    set e : ℝ := ε / (max M 0 * K + 1) with he_def
    have he : 0 < e := by positivity
    filter_upwards [hev e he] with i hi ν' d' hSM'
    obtain ⟨⟨hinR, hlevR, hB', hsobR⟩, hsobD⟩ := hi
    have hinD : Z.InPoincareClosure Sg (fun g => Z.R (α i) v g - v g) := inH_sub hr Z hinR hH
    have hlevD : Lev L (fun g => Z.R (α i) v g - v g) := lev_sub hlevR hLv
    obtain ⟨⟨ν₂, d₂, hSM₂, hmass⟩, -⟩ := hS Sg (fun g => Z.R (α i) v g - v g) L e hU hinD hL hlevD he.le
      (sobolev_bound_mono_order Z hsobD hj)
    let w : Fin 2 → RamanujanSelberg.G k r → ℂ := ![v, fun g => Z.R (α i) v g - v g]
    let νs : Fin 2 → Measure (Dat k) := ![ν, ν₂]
    let ds : Fin 2 → Dat k → ℂ := ![d, d₂]
    have hgood : ∀ t ∈ (Finset.univ : Finset (Fin 2)), ArtinGaloisProofs.SpectralMeasureMeasurability.Good (w t) := by
      intro t _
      fin_cases t
      · exact ⟨hH.1, hH.2.1⟩
      · exact ⟨hinD.1, hinD.2.1⟩
    have hsm : ∀ t ∈ (Finset.univ : Finset (Fin 2)), Z.IsWhittakerSpectralMeasure Sg (w t) (νs t) (ds t) := by
      intro t _
      fin_cases t
      · exact hSMv
      · exact hSM₂
    obtain ⟨ν'', d'', hSM'', hint⟩ := ArtinGaloisProofs.SpectralMeasureMeasurability.spectralMeasure_finite_combination Z Sg Finset.univ (fun _ => (1 : ℂ)) w hgood νs ds hsm
    have hfun : (fun g => ∑ t ∈ (Finset.univ : Finset (Fin 2)), (1 : ℂ) * w t g) = Z.R (α i) v := by
      funext g; simp [Fin.sum_univ_two, w]
    rw [hfun] at hSM''
    have huniq := (hS Sg (Z.R (α i) v) L (e + B) hU hinR hL hlevR hB' (sobolev_bound_mono_order Z hsobR hj)).2
      ν' d' ν'' d'' hSM' hSM'' G hG.1 hG.2
    rw [huniq, hint G hG.1 hG.2]
    simp only [Fin.sum_univ_two, one_mul, νs, ds, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_sub_cancel_left]
    have hfin := hSM₂.1
    refine (norm_integral_le_of_norm_le_const (C := max M 0) (ae_of_all _ fun x => ?_)).trans ?_
    · rw [norm_mul]
      calc ‖G x‖ * ‖d₂ x‖ ≤ max M 0 * 1 :=
            mul_le_mul ((hM x).trans (le_max_left _ _)) (hSM₂.2.2.1 x) (norm_nonneg _) hM0
        _ = max M 0 := mul_one _
    · have hr2 : ν₂.real Set.univ ≤ K * e := by
        have h1 : ν₂.real Set.univ ≤ (ENNReal.ofReal (C * (L : ℝ) ^ C * e)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
        rw [ENNReal.toReal_ofReal'] at h1
        refine h1.trans (max_le ?_ (by positivity))
        exact mul_le_mul_of_nonneg_right (le_abs_self _) he.le
      calc max M 0 * ν₂.real Set.univ ≤ max M 0 * (K * e) := mul_le_mul_of_nonneg_left hr2 hM0
        _ = ε * (max M 0 * K / (max M 0 * K + 1)) := by rw [he_def]; field_simp
        _ ≤ ε * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hε.le
          rw [div_le_one (by positivity)]; linarith
        _ = ε := mul_one _
