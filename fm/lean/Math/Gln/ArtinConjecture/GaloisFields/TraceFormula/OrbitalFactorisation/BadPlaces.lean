import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.IntegrandDecomposition
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.RankZeroIntegral
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar ArtinGalois.PW DworkFamily.St ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8
variable {k : Fld} [NumberField k] [IsCMField k]

def eTr (N : ℕ) : Tr N ≃ QL.Tri N where
  toFun p := ⟨p.1, p.2.1⟩
  invFun p := ⟨p.1, p.2, Nat.zero_le _, by simp⟩
  left_inv p := rfl
  right_inv p := rfl

theorem int_reindex {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (N : ℕ)
    (G : (Tr N → X) → ℂ) :
    ∫ b : Tr N → X, G b ∂Measure.pi (fun _ => μ) =
      ∫ b : QL.Tri N → X, G (fun p => b (eTr N p)) ∂Measure.pi (fun _ => μ) := by
  have h := measurePreserving_piCongrLeft (fun _ : Tr N => μ) (eTr N).symm
  rw [← h.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  congr 1

def badV (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (S : Finset (RamanujanSelberg.Pl k)) : Finset (places k).V :=
  (S ∪ S.image conjOf).preimage (fun v : (places k).V => v.1) (fun a _ b _ h => Subtype.ext h)

theorem not_mem_of_not_mem_badPlaces (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (S : Finset (RamanujanSelberg.Pl k)) (v : (places k).V) (h : v ∉ badV hC g S) :
    v.1 ∉ S ∧ conjOf v.1 ∉ S := by
  constructor
  · intro h1; apply h; unfold badV; exact Finset.mem_preimage.mpr (Finset.mem_union_left _ h1)
  · intro h2; apply h; unfold badV
    exact Finset.mem_preimage.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h2, conjOf_conjOf₃ hC g v.1⟩))

theorem const_mul_localOrbital_eq_const_mul_localIntegral (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (hCay : Cayley) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (c' : (places k).V → ℂ)
    (v : (places k).V) :
    (if h : (places k).split v then c' v * ((cayleyConstant hCay g n v h / ((splitQuotientMeasureScale g v h : ℝ) ^ Fintype.card (QL.Tri (2 * n + 1))) : ℝ) : ℂ)
      else c' v) * LocalWhittakerValueAtOne g n D v = c' v * LocalComponentIntegral g (QL.Tri (2 * n + 1)) v (fv g n D v) := by
  by_cases h : (places k).split v
  · rw [dif_pos h, localIntegral_split_eq_const_mul hC hCay g D v h, mul_assoc]
  · rw [dif_neg h, localIntegral_eq_Wv_of_inert hC g D v h]

end ArtinGaloisProofs.LocalOrbitalIntegrals
