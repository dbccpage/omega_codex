import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.SeriesDerivative
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.NeighbourhoodMajorant
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.DifferentiationUnderIntegral
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.KernelContinuity
set_option autoImplicit false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceDerivativeRegularity
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.Sv ArtinGalois.AutomorphicHeckeAnalysis.SD

section
variable {k : Fld} [NumberField k] [IsCMField k]

theorem sl_eq (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ) (t : ValuationSlice k) :
    slice g N r Φ M t = fun a => ∫ b, SliceIntegrand g N r Φ M t a b ∂(meas g N r) := by
  funext a
  unfold SliceIntegrand
  rw [integral_const_mul]
  unfold slice cnd
  by_cases h : ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)
  · rw [if_pos h, if_pos h]
    unfold GlobalChoices.H
    rw [show ∀ x y z : ℂ, x * y * z = x * z * y from fun x y z => by ring]
    rfl
  · rw [if_neg h, if_neg h, zero_mul]

theorem Maj_nonneg (g : GlobalChoices k) (N r : ℕ) (Φf : RamanujanSelberg.G k N → ℂ) (M κ : ℝ) (j : ℕ) (t : ValuationSlice k) (a : RamanujanSelberg.G k r)
    (b : SliceIntegrationDomain g N r) : 0 ≤ IntegrandDerivativeMajorant g N r Φf M κ j t a b := by
  unfold IntegrandDerivativeMajorant
  have hab : 0 ≤ ab a := by
    unfold ab
    exact mul_nonneg (finprod_nonneg fun w => norm_nonneg _) (Finset.prod_nonneg fun w _ => by positivity)
  have hTB : 0 ≤ ArchimedeanRowSize g N r b := by
    unfold ArchimedeanRowSize
    exact Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => by
      split_ifs <;> positivity
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (pow_nonneg (by linarith) _)) ?_) (norm_nonneg _)
  · split_ifs
    · exact Real.rpow_nonneg hab _
    · exact le_rfl
  · exact Finset.prod_nonneg fun w _ => Real.rpow_nonneg (mnorm_nonneg₂ _) _

end

theorem sliceArchimedeanSmoothness_K (hPt : IntegrandPointwiseDifferentiable) (hC : ArtinGalois.AutomorphicHeckeAnalysis.SD.IntegrandPointwiseContinuous) (hN : ArtinGalois.AutomorphicHeckeAnalysis.SD.NeighbourhoodMajorantIntegral) (hAR : ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg)
    (hU : ArtinGalois.AdelicMeasuresSpectralDensities.Unimod) : SliceArchimedeanSmoothness := by
  intro hc k _ _ g n hk
  obtain ⟨κ₁, hκ₁⟩ := hPt hAR hU hc k g n hk
  obtain ⟨κ₂, hκ₂⟩ := hC hAR hU hc k g n hk
  obtain ⟨M₁, hM₁⟩ := hN hAR hU hc k g n hk
  refine ⟨M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₃, hκ₃⟩ := hM₁ M₀ hM₀
  refine ⟨max (max κ₁ κ₂) ⌈κ₃⌉₊, fun κ hκ l Φa hA M h1 h2 j hj Φf B Lv y hB hinv hS r hr t ht d hd => ?_⟩
  have hk1 : κ₁ ≤ κ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hκ
  have hk2 : κ₂ ≤ κ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hκ
  have hk3 : κ₃ ≤ (κ : ℝ) := (Nat.le_ceil κ₃).trans (by exact_mod_cast le_trans (le_max_right _ _) hκ)
  obtain ⟨C, hCb⟩ := hκ₁ κ hk1 l Φa hA M j
  have hP := hCb Φf B Lv y hB hinv hS r hr t
  have hCo := hκ₂ κ hk2 l Φa hA M Φf B Lv y hB hinv hS r hr t
  have R := der_int (meas g (2 * n + 1) r) (fun a b => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a b) j
    (fun d' hl a => (hP d' hl).2.1 a) (fun d' hl x a b => (hP d' hl.le).2.2 hl x a b)
    (fun d' _ b => hCo d' b) (fun d' hl a => ?_) d hd
  · rw [sl_eq]
    exact ⟨R.2.1, fun hlt x a => R.2.2 hlt x a⟩
  · have hj' : (d'.length : ℝ) ≤ M := le_trans (by exact_mod_cast hl) hj
    obtain ⟨V, hV, Bd, hBd, hb⟩ := hκ₃ κ hk3 M h1 h2 d'.length hj' Φf B Lv y hB hinv hS r hr t a
    refine ⟨V, hV, fun b => max C 0 * Bd b, hBd.const_mul _, fun a' ha' b => ?_⟩
    calc ‖der d' (fun a'' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a'' b) a'‖
        ≤ C * IntegrandDerivativeMajorant g (2 * n + 1) r Φf M κ d'.length t a' b := (hP d' hl).1 a' b
      _ ≤ max C 0 * IntegrandDerivativeMajorant g (2 * n + 1) r Φf M κ d'.length t a' b :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Maj_nonneg _ _ _ _ _ _ _ _ _ _)
      _ ≤ max C 0 * Bd b := mul_le_mul_of_nonneg_left (hb a' ha' b) (le_max_right _ _)

theorem xDer3_of_K (hPt : IntegrandPointwiseDifferentiable) (hC : ArtinGalois.AutomorphicHeckeAnalysis.SD.IntegrandPointwiseContinuous) (hN : ArtinGalois.AutomorphicHeckeAnalysis.SD.NeighbourhoodMajorantIntegral) : ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceDerivativeConjunction := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceDerivativeConjunction ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceDerivativeOfMajorant ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceDerivativeOfSupportDecay
  refine ⟨fun _ hTh hAR hSup hDec hU => xSlDer_of xSlPDer_holds
      (xSlReg_of (sliceArchimedeanSmoothness_K hPt hC hN hAR hU) (xSlDom_of hSup hDec hU hTh)),
    fun hSup hDec hU hc hAR => ?_⟩
  have hSm := sliceArchimedeanSmoothness_K hPt hC hN hAR hU
  intro k _ _ g n hk
  obtain ⟨M₁, hM₁⟩ := hSm hc k g n hk
  refine ⟨0, max M₁ 0, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₀, hκ⟩ := hM₁ M₀ (le_of_max_le_left hM₀)
  refine ⟨κ₀, fun κ hκ' l Φa hA M h1 h2 => ⟨0, fun Φf B Lv y hB hinv hS r hr t => ?_⟩⟩
  by_cases ht : slice g _ r (Φa * Φf) M t = 0
  · rw [ht]; exact continuous_const
  · have hM : ((0 : ℕ) : ℝ) ≤ M := by
      have := le_of_max_le_right hM₀; push_cast; linarith
    exact (hκ κ hκ' l Φa hA M h1 h2 0 hM Φf B Lv y hB hinv hS r hr t ht [] le_rfl).1

end ArtinGaloisProofs.SliceDerivativeRegularity
