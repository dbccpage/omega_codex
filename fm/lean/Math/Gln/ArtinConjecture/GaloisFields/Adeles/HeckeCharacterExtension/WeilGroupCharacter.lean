import Gln.ArtinConjecture.GaloisFields.LocalFields.CharacterFiniteness.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Globalization
set_option autoImplicit false
noncomputable section
open LocalCorrespondence Representation NumberField IsDedekindDomain
namespace ArtinGaloisProofs.WeilCharacterGlobalExtension

def chV {y : LocalCorrespondence.LF} (μ : y.W →* ℂˣ) (hμ : IsOpen {w | μ w = 1}) : WD y 1 :=
  ArtinGaloisProofs.l4.ofChar ((Units.coeHom ℂ).comp μ) (by
    convert hμ using 1
    ext w
    simp [Units.val_eq_one])

theorem characterWeilDeligne_rho_apply {y : LocalCorrespondence.LF} (μ : y.W →* ℂˣ) (hμ : IsOpen {w | μ w = 1}) (w : y.W) :
    (chV μ hμ).ρ w 0 0 = (μ w : ℂ) := by
  simp [chV, ArtinGaloisProofs.l4.ofChar]

theorem loc (hL : LocalCorrespondence.LLC) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hIsL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (y : LocalCorrespondence.LF) (μ : y.W →* ℂˣ) (hμ : IsOpen {w | μ w = 1}) :
    ∃ (ω : y.Kˣ →* ℂˣ) (f : ℕ), (∀ w, μ w = ω (a y w)) ∧
      ∀ z : y.Kˣ, ‖(z : y.K)‖ = 1 → ‖(z : y.K) - 1‖ ≤ (y.q : ℝ) ^ (-(f : ℤ)) → ω z = 1 := by
  obtain ⟨-, hLev, hCond⟩ := L2.cond
  obtain ⟨hCon, hNew⟩ := hCond a ε r hIsL
  have hS := hL.2.1.1 y
  let D : LocalCorrespondence.Ms y := hS.1.some
  obtain ⟨d, hd⟩ := hLev y D
  obtain ⟨Φ, hΦ⟩ := hS.2.2
  obtain ⟨f, c', hIC, -, -⟩ := hCon y D 1 (chV μ hμ) Φ d hΦ hd
  obtain ⟨σ, hσ⟩ := hIsL.2.2.surj y 1 (chV μ hμ)
  have hVσ := ArtinGaloisProofs.RankOneCharacterFiniteness.iso_eq _ _ hσ
  rw [← hVσ] at hIC
  obtain ⟨h1, -⟩ := hNew y 1 σ f one_pos (ArtinGaloisProofs.RankOneCharacterFiniteness.generic σ) hIC
  have hne : WeilDeligneDictionary.fixed σ f ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at h1; exact zero_ne_one h1
  have htop := ArtinGaloisProofs.RankOneCharacterFiniteness.fixed_top σ f hne
  have hr : Module.finrank ℂ σ.V = 1 := by rw [← finrank_top ℂ σ.V, ← htop, h1]
  refine ⟨ArtinGaloisProofs.RankOneCharacterFiniteness.omega σ hr, f, fun w => ?_, fun z hz1 hz2 => ?_⟩
  · have := hIsL.2.2.cc y 1 σ (ArtinGaloisProofs.RankOneCharacterFiniteness.omega σ hr) (ArtinGaloisProofs.RankOneCharacterFiniteness.isCentralCharacter_omega σ hr) w
    rw [hVσ, Matrix.det_unique] at this
    exact Units.ext ((characterWeilDeligne_rho_apply μ hμ w).symm.trans this)
  · have hk : (RamanujanSelberg.blockScalarDiagonal 1 z : y.G 1) ∈ WeilDeligneDictionary.MirabolicCongruenceSubgroup y 1 f := by
      refine ⟨ArtinGaloisProofs.RankOneCharacterFiniteness.scalar_mem_maximalCompact_of_norm_eq_one z hz1, fun i j _ => ?_⟩
      rw [ArtinGaloisProofs.RankOneCharacterFiniteness.scalarMatrix_rankOne_val, Subsingleton.elim i j, Matrix.one_apply_eq]
      exact hz2
    obtain ⟨v, hv⟩ := ArtinGaloisProofs.RankOneCharacterFiniteness.nontriv σ
    have hfix : v ∈ WeilDeligneDictionary.fixed σ f := htop ▸ Submodule.mem_top
    simp only [WeilDeligneDictionary.fixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      sub_eq_zero] at hfix
    have e := hfix _ hk
    rw [ArtinGaloisProofs.RankOneCharacterFiniteness.isCentralCharacter_omega σ hr z v] at e
    have e2 : ((ArtinGaloisProofs.RankOneCharacterFiniteness.omega σ hr z : ℂ) - 1) • v = 0 := by rw [sub_smul, e, one_smul, sub_self]
    rcases smul_eq_zero.mp e2 with h | h
    · exact Units.ext (sub_eq_zero.mp h)
    · exact absurd h hv

end ArtinGaloisProofs.WeilCharacterGlobalExtension
