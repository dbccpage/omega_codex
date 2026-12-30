import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ContinuityPieces
import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.NormalisedFactors
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.TensorLinearAlgebra
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Traces
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.Factorization
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.UnramifiedRoots
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
namespace ArtinGaloisProofs.EpsilonFactorOfSum
variable {x : LocalCorrespondence.LF}

theorem iso_refl {n : ℕ} (V : WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem sum_tw {k n : ℕ} {d : Fin k → ℕ} {V : ∀ i, WD x (d i)} {z : Fin k → ℂ} {U : WD x n}
    (h : WD.IsSum V z U) : WD.IsSum (fun i => LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (V i) (z i)) 0 U := by
  obtain ⟨hn, j, hj, hi⟩ := h
  refine ⟨hn, j, hj, fun i => ⟨(hi i).1, fun w => ?_⟩⟩
  show U.ρ w * j i = nrm 0 w • (j i * (nrm (z i) w • (V i).ρ w))
  rw [(hi i).2 w, ArtinGaloisProofs.e_s4.norm_character_zero, one_smul, Matrix.mul_smul]

theorem isTensor_twist {n m l : ℕ} {V : WD x n} {C : WD x m} {U : WD x l} (h : V.IsTensorProductWD C U) (c : ℂ) :
    (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V c).IsTensorProductWD C (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ U c) := by
  obtain ⟨hl, t, hsp, ht⟩ := h
  refine ⟨hl, t, hsp, fun a b => ⟨(ht a b).1, fun w => ?_⟩⟩
  show (nrm c w • U.ρ w) *ᵥ t a b = t ((nrm c w • V.ρ w) *ᵥ a) (C.ρ w *ᵥ b)
  rw [Matrix.smul_mulVec, (ht a b).2 w, Matrix.smul_mulVec, map_smul, LinearMap.smul_apply]

theorem key {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {rr : Rec} (hL : IsLocalLanglandsData a ε rr) (D : Ms x) {N m : ℕ} (τ : Irr x N)
    (σ : Irr x m) (hτ : τ.Generic) (hσ : σ.Generic) (hm : 0 < m) (hmN : m ≤ N) {Φ : x.W}
    (hΦ : deg Φ = -1) {U : WD x (N * m)} (hT : (rr x N τ).IsTensorProductWD (rr x m σ) U) :
    (∃ (c : ℂ) (j : ℤ), c ≠ 0 ∧ ∀ s, U.eps ε Φ D.ψ s = c * ((x.q : ℂ) ^ (-s)) ^ j) ∧
    ∀ s, ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = U.eps ε Φ D.ψ s := by
  obtain ⟨U', hD⟩ := ArtinGaloisProofs.LocalParameterResInd.dual_ex U
  have hLE := hL.2.2.pair x D N m τ σ U U' Φ hm hτ hσ hT hD hΦ
  obtain ⟨ω, hω⟩ := ArtinGaloisProofs.a5_cc.cc_of σ
  have hFE := hLE ω hω
  have hk : ((ω (-1) : ℂˣ) : ℂ) ^ (N - 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  obtain ⟨C, j, hC, hj⟩ : ∃ (C : ℂ) (j : ℤ), C ≠ 0 ∧
      ∀ s, ((ω (-1) : ℂˣ) : ℂ) ^ (N - 1) * U.eps ε Φ D.ψ s = C * ((x.q : ℂ) ^ (-s)) ^ j := by
    rcases lt_or_eq_of_le hmN with hlt | heq
    · exact ArtinGaloisProofs.a5_fac.epsilon_eq_monomial_of_functionalEquation (hFE.1 hlt)
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      subst heq
      exact ArtinGaloisProofs.a5_fac.epsilon_eq_monomial_of_functionalEquation (hFE.2 k rfl rfl)
  have hmono : ∀ s, U.eps ε Φ D.ψ s = (((ω (-1) : ℂˣ) : ℂ) ^ (N - 1))⁻¹ * C * ((x.q : ℂ) ^ (-s)) ^ j := by
    intro s
    rw [mul_assoc, ← hj s, inv_mul_cancel_left₀ hk]
  have hc : (((ω (-1) : ℂˣ) : ℂ) ^ (N - 1))⁻¹ * C ≠ 0 := mul_ne_zero (inv_ne_zero hk) hC
  refine ⟨⟨_, j, hc, hmono⟩, ?_⟩
  have hNF : ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ) :=
    ⟨ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U Φ, ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U' Φ, _, j, hc, hmono⟩
  exact (ArtinGaloisProofs.UnramifiedTwistGammaFactor.eps_gam D hmN hm τ σ hLE hNF).1

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.EpsSum := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.EpsSum
  intro x a ε rr hL D N τ hτ m d σa hσa
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob x
  have hU : ∀ i, ∃ Ui : WD x (N * d i), (rr x N τ).IsTensorProductWD (rr x (d i) (σa i)) Ui :=
    fun i => ArtinGaloisProofs.LocalParameterResInd.exists_isTensor₃ _ _
  choose Ui hUi using hU
  have hk := fun i => key hL D τ (σa i) hτ (hσa i).2.2 (hσa i).1 (hσa i).2.1 hΦ (hUi i)
  have hq : ∀ u : ℂ, (x.q : ℂ) ^ (-u) ≠ 0 := fun u =>
    Complex.cpow_ne_zero_iff.2 (Or.inl (LocalCorrespondence.LocalFieldBasicFacts.q_ne x))
  refine ⟨fun i u => ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ (σa i) u, fun i => ?_, ?_⟩
  · obtain ⟨c, j, -, hc⟩ := (hk i).1
    have e : (fun u => ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ (σa i) u) = fun u => c * ((x.q : ℂ) ^ (-u)) ^ j :=
      funext fun u => ((hk i).2 u).trans (hc u)
    show Continuous (fun u => ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ (σa i) u)
    rw [e]
    exact continuous_const.mul ((continuous_neg.const_cpow (Or.inl (LocalCorrespondence.LocalFieldBasicFacts.q_ne x))).zpow₀ j
      fun u => Or.inl (hq u))
  · intro r σ z V hr hrN hσ hS hI s
    obtain ⟨U, hT⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_isTensor₃ (rr x N τ) (rr x r σ)
    rw [(key hL D τ σ hτ hσ hr hrN hΦ hT).2 s]
    have hVT : V.IsTensorProductWD (rr x N τ) U :=
      ArtinGaloisProofs.LocalParameterResInd.isTensor_congr hI (iso_refl U) (ArtinGaloisProofs.LocalParameterResInd.isTensor_symm₂ hT)
    have hsum := ArtinGaloisProofs.WeilDeligneProjectionFormula.dist (sum_tw hS) (fun i => isTensor_twist (ArtinGaloisProofs.LocalParameterResInd.isTensor_symm₂ (hUi i)) (z i)) hVT
    rw [ArtinGaloisProofs.e_s4.eps_isSum hL.2.1 D hsum ?_ s]
    · refine Finset.prod_congr rfl fun i _ => ?_
      exact (ArtinGaloisProofs.e_s4.twist_local_factors_shift ε D hΦ (Ui i) (z i) s).2.trans ((hk i).2 (s + z i)).symm
    · exact (ArtinGaloisProofs.e_ranks.tr_sum hsum).2.trans
        (Finset.sum_congr rfl fun i _ => funext fun w => by simp [ArtinGaloisProofs.e_s4.norm_character_zero])

end ArtinGaloisProofs.EpsilonFactorOfSum
