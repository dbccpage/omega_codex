import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.UnramifiedGamma
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.UnramifiedProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMasses.NewtonSums
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.RestrictionCharpoly
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.UnramifiedLocalIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.TensorDual
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.GammaFactorUniqueness
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.GaloisSide
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.UnramifiedRoots
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.Factorization
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix LocalCorrespondence LocalCorrespondence.LF
open LocalCorrespondence.LocalFieldBasicFacts (twistWeilDeligne₂)
open scoped Classical
namespace ArtinGaloisProofs.UnramifiedTwistGammaFactor
variable {x : LocalCorrespondence.LF}

theorem deg_pow (w : x.W) (k : ℕ) : deg (w ^ k) = k * deg w := by
  induction k with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ k ih =>
    rw [pow_succ, show deg (w ^ k * w) = deg (w ^ k) + deg w from rfl, ih]
    push_cast; ring

theorem deg_inv (w : x.W) : deg w⁻¹ = -deg w := by
  have h : deg (w⁻¹ * w) = deg w⁻¹ + deg w := rfl
  rw [inv_mul_cancel, show deg (1 : x.W) = 0 from rfl] at h
  omega

theorem tr_eig {n : ℕ} {V : WD x n} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (c : Fin n → ℂ)
    (hb : ∀ w i, V.ρ w *ᵥ b i = nrm (c i) w • b i) (w : x.W) : V.tr w = ∑ i, nrm (c i) w := by
  have h1 : LinearMap.toMatrix b b (V.ρ w).mulVecLin = Matrix.diagonal fun i => nrm (c i) w := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hb, map_smul, b.repr_self, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h2 : V.tr w = LinearMap.trace ℂ _ (V.ρ w).mulVecLin := by
    rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]; rfl
  rw [h2, LinearMap.trace_eq_matrix_trace ℂ b, h1, Matrix.trace_diagonal]

theorem eig_data {N : ℕ} {V : WD x N} (hV : V.Unr) {Φ : x.W} (hΦ : deg Φ = -1) :
    ∃ c : Fin N → ℂ, (∀ w, V.tr w = ∑ i, nrm (c i) w) ∧ ∀ (m l : ℕ) (X : WD x m) (U : WD x l), V.IsTensorProductWD X U →
      WD.IsSum (fun i => twistWeilDeligne₂ X (c i)) 0 U := by
  obtain ⟨b, c, hb⟩ := ArtinGaloisProofs.e_s4.eig_basis hV hΦ
  refine ⟨c, tr_eig b c hb, fun m l X U h => ?_⟩
  obtain ⟨hl, t, hsp, ht⟩ := h
  refine ⟨by simp [hl], fun i => LinearMap.toMatrix' (t (b i)), eq_top_iff.2 ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [← hsp, Submodule.span_le]
    rintro y ⟨u, v, rfl⟩
    rw [← b.sum_repr u, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i ⟨v, by simp [LinearMap.toMatrix'_mulVec]⟩)
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      (ht _ _).1, hV.1, Matrix.zero_mulVec, map_zero, LinearMap.zero_apply, zero_add]
    rfl
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, ((ht _ _).2 w), hb w i, map_smul, LinearMap.smul_apply]
    rw [Pi.zero_apply, ArtinGaloisProofs.e_s4.norm_character_zero, one_smul, ArtinGaloisProofs.e_s4.rho_norm_twist_apply, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, Matrix.smul_mulVec, map_smul]

theorem frobenius_eigenvalues_eq_of_trace_eq_powerSum {N : ℕ} {Φ : x.W} (hΦ : deg Φ = -1) (c : Fin N → ℂ) (f : x.W → ℂ)
    (hf : ∀ w, f w = ∑ i, nrm (c i) w) (ts : Multiset ℂ) (hc : ts.card = N)
    (htr : ∀ (w : x.W) (k : ℕ), deg w = -k → 0 < k → f w = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum ts k) :
    (Finset.univ.val.map fun i => nrm (c i) Φ) = ts := by
  apply ArtinGaloisProofs.SpectralMassNewtonSums.multiset_eq_of_powerSum_eq
  · simp [hc]
  · intro k hk
    have h := htr (Φ ^ k) k (by rw [deg_pow, hΦ]; ring) hk
    rw [hf] at h
    unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum at h
    rw [← h, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp_apply, ArtinGaloisProofs.e_s4.nrm_frob hΦ (c i) (Φ ^ k), deg_pow, hΦ]
    simp

theorem dual_ps {N : ℕ} {V Vd : WD x N} (hV : V.Unr) (hd : V.IsDual Vd) (ts : Multiset ℂ) (hc : ts.card = N)
    (htr : ∀ (w : x.W) (k : ℕ), deg w = -k → 0 < k → V.tr w = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum ts k) :
    Vd.Unr ∧ ∀ (w : x.W) (k : ℕ), deg w = -k → 0 < k → Vd.tr w = ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum (ts.map (·⁻¹)) k := by
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob x
  obtain ⟨c, htrc, -⟩ := eig_data hV hΦ
  have hms := frobenius_eigenvalues_eq_of_trace_eq_powerSum hΦ c V.tr htrc ts hc htr
  refine ⟨ArtinGaloisProofs.i2.dual_unr hd hV, fun w k hw hk => ?_⟩
  have e1 : Vd.tr w = V.tr w⁻¹ := ArtinGaloisProofs.i2.dual_tr hd w
  rw [e1, htrc, ← hms]
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum
  rw [Multiset.map_map, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Function.comp_apply, ArtinGaloisProofs.e_s4.nrm_frob hΦ (c i) w⁻¹, deg_inv, hw]
  simp only [neg_neg, _root_.zpow_neg, zpow_natCast, inv_pow]

end ArtinGaloisProofs.UnramifiedTwistGammaFactor
