import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key11
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key02
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BoundedMeasurableKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.Kd ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem nat_le_one (v : RamanujanSelberg.Pl k) (c : ℕ) : Valued.v ((c : ℕ) : v.adicCompletion k) ≤ 1 :=
  (natCast_mem (v.adicCompletionIntegers k) c : _)

theorem lev_mono {L L' : ℕ} (hd : L ∣ L') {w : RamanujanSelberg.G k r → ℂ} (hL : Lev L w) : Lev L' w := by
  intro u h1 h2 g
  refine hL u h1 (fun v => ⟨(h2 v).1, fun i j => ((h2 v).2 i j).trans ?_⟩) g
  obtain ⟨c, rfl⟩ := hd
  push_cast
  rw [map_mul]
  exact mul_le_of_le_one_right' (nat_le_one v c)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem kyReg (hU : Unimod) : SmoothingWeakEigenfunction := by
  intro k _ _ _ r Z hr Sg n m β x τ e hβ hτ hW
  obtain ⟨hSg, ht, hmeas, hmod, hauto, hsph, hhk, hNN, hne⟩ := hW
  haveI := Z.h
  haveI : Z.μ.IsMulRightInvariant := (hU k r Z).1
  have he := locInt Z hmod
  set f := τ⁻¹ • AdjointMulConvolutionSum Z m β x e with hfdef
  have hfcv : f = cv Z.μ (ConvolutionCombination Z m β x e) (PS m β x τ) := nn_eq Z m hβ x τ he
  have hsmo : IsSmoothAtInfinity₃ f := by
    rw [hfcv, smo_iff_aSmo]
    exact aSmo_cv_of_hasCompactSupport (continuous_UU Z m hβ x he).locallyIntegrable Pt_cont Pt_add (aSmo_PS m hβ x τ) (hasCompactSupport_combinedKernel m hβ x τ)
  have hfc : Continuous f := (hsmo []).1
  have hfe : f =ᵐ[Z.μ] e := by
    filter_upwards [hNN] with g hg
    simp only [hfdef, Pi.smul_apply, smul_eq_mul, hg]
    rw [← mul_assoc, inv_mul_cancel₀ hτ, one_mul]
  have hce : ∀ {F F' : RamanujanSelberg.G k r → ℂ}, Continuous F → Continuous F' → F =ᵐ[Z.μ] F' → F = F' :=
    fun hF hF' h => (Continuous.ae_eq_iff_eq Z.μ hF hF').1 h
  choose Lj hLj using fun j => (hβ j).2.2.2.1
  refine ⟨f, ⟨hsmo, ?_, ?_, ?_⟩, ⟨hSg, fun v hv => ⟨ht v hv, ?_, ?_⟩⟩, ?_, ?_⟩
  · intro a g
    have h := hce (hfc.comp (continuous_const.mul continuous_id)) hfc
      (Filter.EventuallyEq.trans (ae_left Z hfe a.1)
        (Filter.EventuallyEq.trans (hauto a : (fun g => e (a.1 * g)) =ᵐ[Z.μ] e) hfe.symm))
    exact congrFun h g
  · refine ⟨∏ j, Lj j, Finset.prod_pos fun j _ => (hLj j).1, ?_⟩
    intro u hu1 hu2 g
    simp only [hfdef, AdjointMulConvolutionSum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine R_mul_right Z _ _ u (fun y => ?_) g
    show star (β j (u⁻¹ * y)⁻¹) = star (β j y⁻¹)
    rw [mul_inv_rev, inv_inv]
    congr 1
    exact lev_mono (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) (hLj j).2.1 u hu1 hu2 y⁻¹
  · rw [hfcv]
    exact growth Z m hβ x τ hmod
  · intro y hy g
    have h := hce (hfc.comp (continuous_id.mul continuous_const)) hfc
      (Filter.EventuallyEq.trans (ae_right Z hfe (RamanujanSelberg.finitePlaceEmbedding v y))
        (Filter.EventuallyEq.trans (hsph v hv y hy : (fun g => e (g * RamanujanSelberg.finitePlaceEmbedding v y)) =ᵐ[Z.μ] e) hfe.symm))
    exact congrFun h g
  · intro y g
    have hS := orbit_finite (r := r) v y
    have hform : ∀ F : RamanujanSelberg.G k r → ℂ, RamanujanSelberg.hecke v y F = fun g => ∑ q ∈ hS.toFinset, F (g * RamanujanSelberg.finitePlaceEmbedding v q.out) := by
      intro F
      funext g
      exact finsum_mem_eq_finite_toFinset_sum _ hS
    have hcH : Continuous (RamanujanSelberg.hecke v y f) := by
      rw [hform]
      exact continuous_finset_sum _ fun q _ => hfc.comp (continuous_id.mul continuous_const)
    have h1 : RamanujanSelberg.hecke v y f =ᵐ[Z.μ] RamanujanSelberg.hecke v y e := by
      have hq : ∀ q ∈ MulAction.orbit (RamanujanSelberg.KO v r) (y : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r),
          ∀ᵐ g ∂Z.μ, f (g * RamanujanSelberg.finitePlaceEmbedding v q.out) = e (g * RamanujanSelberg.finitePlaceEmbedding v q.out) := fun q _ => ae_right Z hfe _
      filter_upwards [(Filter.eventually_all_finite hS).2 hq] with g hg
      exact finsum_mem_congr rfl hg
    have h3 : (fun g => evX x v y⁻¹ * e g) =ᵐ[Z.μ] fun g => evX x v y⁻¹ * f g :=
      hfe.symm.mono fun g hg => by simp only [hg]
    have h := hce hcH (continuous_const.mul hfc) (Filter.EventuallyEq.trans h1
      (Filter.EventuallyEq.trans (hhk v hv y : RamanujanSelberg.hecke v y e =ᵐ[Z.μ] fun g => evX x v y⁻¹ * e g) h3))
    exact congrFun h g
  · intro h0
    apply hne
    have h0' : (0 : RamanujanSelberg.G k r → ℂ) =ᵐ[Z.μ] e := h0 ▸ hfe
    exact h0'.symm
  · have hRi : ∀ i, Z.R (β i) f = Z.R (β i) e := fun i => by rw [smoothing_eq_convolution₂, smoothing_eq_convolution₂, convolution_congr_ae Z hfe]
    have hK : AdjointMulConvolutionSum Z m β x f = AdjointMulConvolutionSum Z m β x e := by
      unfold AdjointMulConvolutionSum
      simp_rw [hRi]
    rw [hK, hfdef, smul_smul, mul_inv_cancel₀ hτ, one_smul]

theorem genEig_of (hR : SmoothingWeakEigenfunction) (hD : ExistsWeakEigenfunctionNonzero) : GenEig := by
  intro hSp hSat hGE hSp2 hKer hAp k _ _ _ r Z hr Sg n m β F hF hmβ Φ Rop hcal w hw hne
  obtain ⟨x, hx, τ, e, hτ, he⟩ := hD hSp hSat hGE hSp2 hKer hAp k r Z hr Sg n m β F hF hmβ Φ Rop hcal w hw hne
  obtain ⟨f, hf, hE, hf0, heq⟩ := hR k r Z hr Sg n m β x τ e (fun i => (hmβ i).2) hτ he
  exact ⟨x, hx, f, τ, hf, hE, hf0, heq, hτ⟩

end ArtinGaloisProofs.BoundedMeasurableKey
