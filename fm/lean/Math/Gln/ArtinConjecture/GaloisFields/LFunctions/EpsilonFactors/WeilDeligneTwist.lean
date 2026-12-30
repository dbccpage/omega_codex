import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.TwistHypotheses
import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.NormalisedFactors
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonOfTwist
variable {x : LocalCorrespondence.LF}

theorem tw_rho {n : ℕ} (V : WD x n) (c : ℂ) (w : x.W) : (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V c).ρ w = nrm c w • V.ρ w := rfl

theorem weilDeligne_isSum_twist_single {n m : ℕ} {V : WD x n} {V' : WD x m} {c : ℂ}
    (h : WD.IsSum (fun _ : Fin 1 => V) (fun _ => c) V') :
    WD.IsSum (fun _ : Fin 1 => LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V c) 0 V' := by
  obtain ⟨hn, j, hj, hi⟩ := h
  refine ⟨hn, j, hj, fun i => ⟨(hi i).1, fun w => ?_⟩⟩
  rw [Pi.zero_apply, ArtinGaloisProofs.e_s4.norm_character_zero, one_smul, tw_rho, Matrix.mul_smul]
  exact (hi i).2 w

theorem epsilon_eq_epsilon_add_of_isSum_single {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) {Φ : x.W} (hΦ : deg Φ = -1) {n m : ℕ}
    {V : WD x n} {V' : WD x m} {c : ℂ} (h : WD.IsSum (fun _ : Fin 1 => V) (fun _ => c) V') (s : ℂ) :
    V'.eps ε Φ D.ψ s = V.eps ε Φ D.ψ (s + c) := by
  have h0 := weilDeligne_isSum_twist_single h
  have htr : V'.tr = ∑ _i : Fin 1, (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V c).tr := by
    rw [(ArtinGaloisProofs.e_ranks.tr_sum h0).2, Fin.sum_univ_one, Fin.sum_univ_one]
    funext w
    simp [ArtinGaloisProofs.e_s4.norm_character_zero]
  rw [ArtinGaloisProofs.e_s4.eps_isSum hE D h0 htr s, Fin.prod_univ_one, (ArtinGaloisProofs.e_s4.twist_local_factors_shift ε D hΦ V c s).2]

theorem sum_of_iso {n : ℕ} {V V' : WD x n} (h : V.Iso V') :
    WD.IsSum (fun _ : Fin 1 => V) (fun _ => (0 : ℂ)) V' := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨by simp, fun _ => (X : Matrix _ _ ℂ), ?_, fun _ => ⟨hN, fun w => ?_⟩⟩
  · rw [iSup_const, LinearMap.range_eq_top]
    intro y
    refine ⟨((X⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) *ᵥ y, ?_⟩
    simp [Matrix.mulVec_mulVec]
  · rw [ArtinGaloisProofs.e_s4.norm_character_zero, one_smul]
    exact hρ w

theorem eps_iso {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) {Φ : x.W} (hΦ : deg Φ = -1) {n : ℕ}
    {V V' : WD x n} (h : V.Iso V') (s : ℂ) : V'.eps ε Φ D.ψ s = V.eps ε Φ D.ψ s := by
  rw [epsilon_eq_epsilon_add_of_isSum_single hE D hΦ (sum_of_iso h) s, add_zero]

theorem tr_tw {n : ℕ} (V : WD x n) (s : ℂ) : V.tr * nrm s = (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V s).tr := by
  funext w
  simp [WD.tr, tw_rho, Matrix.trace_smul, mul_comm]

theorem eps_tri (hLLC : LocalCorrespondence.LLC) {a a' : ArtinMapFamily} {ε ε' : EpsilonFactorFunction} {rr rr' : Rec} (hL : IsLocalLanglandsData a ε rr)
    (hL' : IsLocalLanglandsData a' ε' rr') (D : Ms x) {n : ℕ} (V : WD x n) (Φ : x.W) (s : ℂ) :
    V.eps ε Φ D.ψ s = V.eps ε' Φ D.ψ s := by
  obtain ⟨-, -, -, hA, hEps, -, -⟩ := hLLC
  have haa : a = a' := hA a a' hL.1 hL'.1
  subst haa
  unfold WD.eps
  rw [tr_tw, hEps a ε ε' hL.1 hL.2.1 hL'.2.1 x D n (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V s)]

theorem rec_iso (hLLC : LocalCorrespondence.LLC) {a a' : ArtinMapFamily} {ε ε' : EpsilonFactorFunction} {rr rr' : Rec} (hL : IsLocalLanglandsData a ε rr)
    (hL' : IsLocalLanglandsData a' ε' rr') {n : ℕ} (σ : Irr x n) : (rr x n σ).Iso (rr' x n σ) :=
  hLLC.2.2.2.2.2.1 a ε rr a' ε' rr' hL hL' x n σ

end ArtinGaloisProofs.EpsilonOfTwist
