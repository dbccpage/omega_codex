import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.ConductorConstituents
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.ConductorLowerBound
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_st
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LF} {n : ℕ}

theorem monodromy_invariants_zero_eq_inv (U : WD x n) : (ArtinGaloisProofs.WeilDeligneDecomposition.z0 U).inertiaInvariantsKerMonodromy = U.inv := by
  rw [WD.inertiaInvariantsKerMonodromy]
  show U.inv ⊓ LinearMap.ker (0 : Mat n).mulVecLin = U.inv
  simp

theorem side {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (hW : ArtinGalois.EL.WDa) (hC : WeilDeligneDictionary.Conductor ε) (D : Ms x)
    {ℓ : ℤ} (hℓ : IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} ℓ) {c : ℕ}
    {K : ℕ} {dK : Fin K → ℕ} (R : ∀ j, WD x (dK j))
    (hR : ∀ (m : ℕ) (U : WD x m), m ≤ n → U.Irr → ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D U (c + 2 * n * ℓ.natAbs) →
      ∃ j, ArtinGalois.ConverseMainTheoremsReduction.UTw (R j) U)
    (M : LocalFieldModel x) {N : ℕ} (hN2 : 2 ≤ N)
    (hN : ∀ α : M.pt.Kˣ →* ℂˣ, Continuous α → N ≤ WeilDeligneTheory.cond M.pt α →
      ∀ (k : ℕ) (J : Fin k → Fin K) (z : Fin k → ℂ) (n : ℕ) (τ : M.pt.W →* WeilDeligneTheory.Mat n ℂ),
        WeilDeligneTheory.ch τ = ∑ i, WeilDeligneTheory.ch (M.fl (R (J i))).ρ * WeilDeligneTheory.nrm M.pt.k M.pt.P (z i) →
        (∀ s, SymmetricPowerDeduction.Loc.ParameterLFactorInv (WeilDeligneTheory.parameterOfCharacter M.pt (WeilDeligneTheory.ch τ * WeilDeligneTheory.chQ M.pt α)) s = 1) ∧
        ∀ w : M.pt.W, LocalCoefficients.Stab.IsAdditiveLinearisation (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) α (WeilDeligneTheory.weilReciprocityMap M.pt w) →
          WeilDeligneTheory.deligneEpsilon M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) (WeilDeligneTheory.sd M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ)) (WeilDeligneTheory.ch τ * WeilDeligneTheory.chQ M.pt α) =
            Matrix.det (τ w) * WeilDeligneTheory.tate M.pt α (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) (WeilDeligneTheory.sd M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ)) ^ n)
    (V : WD x n) (hV : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D V c) (χ : x.Kˣ →* ℂˣ) (hχ : Continuous χ)
    (hc : N ≤ WeilDeligneTheory.cond M.pt (αM M χ)) (w : M.pt.W) (hw : LocalCoefficients.Stab.IsAdditiveLinearisation (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) (αM M χ) (WeilDeligneTheory.weilReciprocityMap M.pt w))
    (U : WD x n) (hU : ArtinGalois.LocalGlobalCompatibilityInputs.TwBy a V χ U) (Φ : x.W) (hΦ : deg Φ = -1) (s : ℂ) :
    U.WeilDeligneLFactorInv Φ s = 1 ∧ U.eps ε Φ D.ψ s = Matrix.det (V.ρ (M.θ.symm w)) *
      WeilDeligneTheory.tate M.pt (αM M χ * WeilDeligneTheory.E.om M.pt s) (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) (WeilDeligneTheory.sd M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ)) ^ n := by
  obtain ⟨k, d, Ui, hUi, hsum⟩ := (hW x).2.1 n V
  have hparts := cond_parts hL hC D hℓ V hV d Ui (fun i => (hUi i).2) hsum
  choose J hJ using fun i => hR (d i) (Ui i) (hparts i).2 (hUi i).1 (hparts i).1
  choose _ z hz using fun i => trace_of_unramified_twist (hJ i)
  have hτ : WeilDeligneTheory.ch (M.fl V).ρ = ∑ i, WeilDeligneTheory.ch (M.fl (R (J i))).ρ * WeilDeligneTheory.nrm M.pt.k M.pt.P (z i) := by
    rw [character_flat_eq_model_trace, hsum, model_character_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz i, (Fin1.parameterFacts_holds dic).chn, character_flat_eq_model_trace]
  have hcU : M.ch U.tr = WeilDeligneTheory.ch (M.fl V).ρ * WeilDeligneTheory.chQ M.pt (αM M χ) := by
    rw [tw_tr hU, model_character_mul, model_character_artin_map hL, character_flat_eq_model_trace]
  have hq : (1 : ℝ) < x.q := by exact_mod_cast q_one_lt x
  have hinv : U.inv = ⊥ := by
    have L := (hN (αM M χ) (αM_cont M χ hχ) hc k J z n _ hτ).1
    refine bot_of_det (inv_stable U Φ) (rho_unit U Φ) hq fun t => ?_
    have e := inverse_lFactor_z0_eq_parameterLFactorInv M U Φ hΦ t
    rw [hcU, L t] at e
    rw [← e, ← monodromy_invariants_zero_eq_inv U]
    rfl
  have hinvN : U.inertiaInvariantsKerMonodromy = ⊥ := by
    rw [WD.inertiaInvariantsKerMonodromy, hinv, bot_inf_eq]
  refine ⟨by rw [WD.WeilDeligneLFactorInv, hinvN, detOn_bot], ?_⟩
  have c2 : Continuous (αM M χ * WeilDeligneTheory.E.om M.pt s) := (αM_cont M χ hχ).mul (WeilDeligneTheory.E.continuous_normQuasicharacter s)
  have E := (hN _ c2 (by rw [WeilDeligneTheory.E.conductor_mul_normQuasicharacter]; exact hc) k J z n _ hτ).2 w (gamma_element_mul_unramified (by omega) hw s)
  unfold WD.eps
  rw [hinvN, hinv, detOn_bot, div_one, mul_one, epsilon_eq_model_epsilon hL M D U s, hcU, mul_assoc,
    ← WeilDeligneTheory.E.character_mul_normQuasicharacter (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil), E]
  rfl

end ArtinGaloisProofs.e_st
