import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralHeckeAction.FiniteIntersections
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.ElementarySymmetricInverse
set_option autoImplicit false
open NumberField MeasureTheory Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyHeckeAction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.HeckeSpectralMeasurePair

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def PolyAnnulus (r : ℕ) (R : ℝ) : Set (Fin r → ℂ) := {t | ∀ i, R⁻¹ ≤ ‖t i‖ ∧ ‖t i‖ ≤ R}

def AnnulusData (v : RamanujanSelberg.Pl k) (r : ℕ) (R : ℝ) : Set (Dat k) := {x | ∃ t ∈ PolyAnnulus r R, ∀ m, x v m = ∑ i, t i ^ m}

def TruncatedHeckeEigenvalue (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (R : ℝ) : Dat k → ℂ :=
  (AnnulusData v r R).indicator fun x => evX x v y⁻¹

theorem isCompact_polyAnnulus (R : ℝ) : IsCompact (PolyAnnulus r R) := by
  have : PolyAnnulus r R = Set.pi Set.univ (fun _ => {z : ℂ | R⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ R}) := by
    ext t; simp [PolyAnnulus]
  rw [this]
  refine isCompact_univ_pi fun _ => (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun z hz => by simpa using hz.2

theorem ne_zero_of_mem_polyAnnulus {R : ℝ} (hR : 0 < R) {t : Fin r → ℂ} (h : t ∈ PolyAnnulus r R) (i : Fin r) : t i ≠ 0 := by
  intro e
  have := (h i).1
  rw [e, norm_zero] at this
  exact absurd this (not_le.2 (inv_pos.2 hR))

theorem AR_eq_preimage_image_AnnR (v : RamanujanSelberg.Pl k) (R : ℝ) : AnnulusData v r R = (fun x : Dat k => x v) ⁻¹' (ArtinGaloisProofs.HeckeSpectralMeasurePair.ps '' PolyAnnulus r R) := by
  ext x
  constructor
  · rintro ⟨t, ht, e⟩; exact ⟨t, ht, funext fun m => (e m).symm⟩
  · rintro ⟨t, ht, e⟩; exact ⟨t, ht, fun m => (congrFun e m).symm⟩

theorem continuousOn_powerSum_image_polyAnnulus (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (Fv' v g) (ArtinGaloisProofs.HeckeSpectralMeasurePair.ps '' PolyAnnulus r R) := by
  refine cont_of_quot (isCompact_polyAnnulus R) ArtinGaloisProofs.HeckeSpectralMeasurePair.ps_cont ?_
  refine ((continuousOn_heckeEigenvalue v g).mono fun t ht => ne_zero_of_mem_polyAnnulus hR ht).congr fun t ht => ?_
  exact localEigenvalue_powerSum_eq_heckeEigenvalue v g (ne_zero_of_mem_polyAnnulus hR ht)

theorem truncatedHeckeEigenvalue_eq_indicator_comp (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (R : ℝ) :
    TruncatedHeckeEigenvalue v y R = (fun z => (ArtinGaloisProofs.HeckeSpectralMeasurePair.ps '' PolyAnnulus r R).indicator (Fv' v y⁻¹) z) ∘ (fun x : Dat k => x v) := by
  funext x
  simp only [TruncatedHeckeEigenvalue, Function.comp, AR_eq_preimage_image_AnnR, Set.indicator, Set.mem_preimage, evalDatum_eq_localEigenvalue]

theorem boundedMeasurable_truncatedHeckeEigenvalue (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) {R : ℝ} (hR : 0 < R) : IsBoundedMeasurable₃ (TruncatedHeckeEigenvalue v y R) := by
  have hK : IsCompact (ArtinGaloisProofs.HeckeSpectralMeasurePair.ps '' PolyAnnulus r R) := (isCompact_polyAnnulus R).image ArtinGaloisProofs.HeckeSpectralMeasurePair.ps_cont
  have hc := continuousOn_powerSum_image_polyAnnulus v y⁻¹ hR
  rw [truncatedHeckeEigenvalue_eq_indicator_comp]
  refine ⟨?_, ?_⟩
  · have : (ArtinGaloisProofs.HeckeSpectralMeasurePair.ps '' PolyAnnulus r R).indicator (Fv' v y⁻¹) = (ArtinGaloisProofs.HeckeSpectralMeasurePair.ps '' PolyAnnulus r R).piecewise (Fv' v y⁻¹) 0 := rfl
    have h1 : Measurable ((ArtinGaloisProofs.HeckeSpectralMeasurePair.ps '' PolyAnnulus r R).indicator (Fv' v y⁻¹)) := by
      rw [this]; exact hc.measurable_piecewise continuousOn_const hK.isClosed.measurableSet
    exact h1.comp (measurable_pi_apply (X := fun _ : RamanujanSelberg.Pl k => ℕ → ℂ) v)
  · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨max B 0, fun x => ?_⟩
    simp only [Function.comp, Set.indicator]
    split_ifs with h
    · exact (hB _ h).trans (le_max_left _ _)
    · simp

theorem truncatedHeckeEigenvalue_of_mem {v : RamanujanSelberg.Pl k} (y : GL (Fin r) (v.adicCompletion k)) {R : ℝ} {x : Dat k} (hx : x ∈ AnnulusData v r R) :
    TruncatedHeckeEigenvalue v y R x = evX x v y⁻¹ := Set.indicator_of_mem hx _

theorem mem_annulusData_of_norm_bounds {v : RamanujanSelberg.Pl k} {R : ℝ} (hR : RamanujanSelberg.q v ^ (r : ℝ) ≤ R) {x : Dat k} {t : Fin r → ℂ}
    (ht : ∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) (hx : ∀ m, x v m = ∑ i, t i ^ m) :
    x ∈ AnnulusData v r R := by
  have hq : 0 < RamanujanSelberg.q v ^ (r : ℝ) := Real.rpow_pos_of_pos (one_pos.trans (q_gt v)) _
  refine ⟨t, fun i => ⟨?_, (ht i).2.trans hR⟩, hx⟩
  calc R⁻¹ ≤ (RamanujanSelberg.q v ^ (r : ℝ))⁻¹ := inv_anti₀ hq hR
    _ = RamanujanSelberg.q v ^ (-(r : ℝ)) := (Real.rpow_neg (one_pos.trans (q_gt v)).le _).symm
    _ ≤ ‖t i‖ := (ht i).1

theorem exists_forall_ge_mem_annulusData {v : RamanujanSelberg.Pl k} {x : Dat k} {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) (hx : ∀ m, x v m = ∑ i, t i ^ m) :
    ∃ N : ℕ, ∀ n : ℝ, (N : ℝ) ≤ n → x ∈ AnnulusData v r n := by
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ i, (‖t i‖ + ‖t i‖⁻¹) + 1)
  refine ⟨N, fun n hn => ⟨t, fun i => ?_, hx⟩⟩
  have hsum : ‖t i‖ + ‖t i‖⁻¹ ≤ ∑ j, (‖t j‖ + ‖t j‖⁻¹) :=
    Finset.single_le_sum (f := fun j => ‖t j‖ + ‖t j‖⁻¹) (fun j _ => by positivity) (Finset.mem_univ i)
  have hn' : (N : ℝ) ≤ n := hn
  have hpos : 0 < ‖t i‖ := norm_pos_iff.2 (ht i)
  have h1 : ‖t i‖⁻¹ ≤ n := by linarith [inv_pos.2 hpos]
  have h2 : ‖t i‖ ≤ n := by linarith [inv_pos.2 hpos]
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by linarith [inv_pos.2 hpos, hpos]) h1
  refine ⟨?_, h2⟩
  rw [inv_le_comm₀ hn0 hpos]; exact h1

theorem evX_mul_left_of_mem_integral (x : Dat k) (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) {k0 : GL (Fin r) (v.adicCompletion k)}
    (hk0 : k0 ∈ RamanujanSelberg.KO v r) : evX x v (k0 * g) = evX x v g := by
  unfold evX
  split_ifs with h
  · exact heckeEigenvalue_integralGL_mul v _ g (by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk0)
  · rfl

end ArtinGaloisProofs.FamilyHeckeAction
