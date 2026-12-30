import Gln.ArtinConjecture.GaloisFields.LocalFields.CharacterFiniteness.UnramifiedTwists
set_option autoImplicit false
open LocalCorrespondence Representation NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.RankOneCharacterFiniteness

theorem rank_one {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hIsL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hNew : WeilDeligneDictionary.NewVector r)
    (hCon : WeilDeligneDictionary.Conductor ε) {y : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms y) (c : ℕ) (d : ℤ)
    (hd : IsGreatest {d : ℤ | ∀ a : y.K, ‖a‖ ≤ (y.q : ℝ) ^ d → D.ψ a = 1} d) (Φ : y.W)
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) (V : WD y 1) (hV : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D V c) :
    ∃ ω : y.Kˣ →* ℂˣ, (∀ w, V.ρ w 0 0 = ω (a y w)) ∧
      ∀ z : y.Kˣ, ‖(z : y.K)‖ = 1 → ‖(z : y.K) - 1‖ ≤ (y.q : ℝ) ^ (-((c + d.natAbs : ℕ) : ℤ)) → ω z = 1 := by
  obtain ⟨f, c', hIC, hc', hE⟩ := hCon y D 1 V Φ d hΦ hd
  obtain ⟨b, f0, hf0, hE0⟩ := hV Φ hΦ
  have hfe : f0 = (f : ℤ) + d := by
    apply exps_eq y b c' f0 ((f : ℤ) + d) hc'
    intro s
    rw [← hE0 s, hE s]
    push_cast
    ring_nf
  have hfM : f ≤ c + d.natAbs := by
    have h1 : -d ≤ (d.natAbs : ℤ) := by
      have := Int.le_natAbs (a := -d); rwa [Int.natAbs_neg] at this
    have h2 := (abs_le.mp hf0).2
    omega
  obtain ⟨σ, hσ⟩ := hIsL.2.2.surj y 1 V
  have hVσ := iso_eq _ _ hσ
  rw [← hVσ] at hIC
  obtain ⟨h1, -⟩ := hNew y 1 σ f one_pos (generic σ) hIC
  have hne : WeilDeligneDictionary.fixed σ f ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at h1; exact zero_ne_one h1
  have htop := fixed_top σ f hne
  have hr : Module.finrank ℂ σ.V = 1 := by rw [← finrank_top ℂ σ.V, ← htop, h1]
  refine ⟨omega σ hr, fun w => ?_, fun z hz1 hz2 => ?_⟩
  · have := hIsL.2.2.cc y 1 σ (omega σ hr) (isCentralCharacter_omega σ hr) w
    rw [hVσ, Matrix.det_unique] at this
    exact this
  · have hk : (RamanujanSelberg.blockScalarDiagonal 1 z : y.G 1) ∈ WeilDeligneDictionary.MirabolicCongruenceSubgroup y 1 f := by
      refine ⟨scalar_mem_maximalCompact_of_norm_eq_one z hz1, fun i j _ => ?_⟩
      rw [scalarMatrix_rankOne_val, Subsingleton.elim i j, Matrix.one_apply_eq]
      refine hz2.trans (zpow_le_zpow_right₀ (q_gt y).le ?_)
      exact neg_le_neg (by exact_mod_cast hfM)
    obtain ⟨v, hv⟩ := nontriv σ
    have hfix : v ∈ WeilDeligneDictionary.fixed σ f := htop ▸ Submodule.mem_top
    simp only [WeilDeligneDictionary.fixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      sub_eq_zero] at hfix
    have e := hfix _ hk
    rw [isCentralCharacter_omega σ hr z v] at e
    have e2 : ((omega σ hr z : ℂ) - 1) • v = 0 := by rw [sub_smul, e, one_smul, sub_self]
    rcases smul_eq_zero.mp e2 with h | h
    · exact Units.ext (sub_eq_zero.mp h)
    · exact absurd h hv

end ArtinGaloisProofs.RankOneCharacterFiniteness

theorem ArtinGalois.BoundedConductorCharacters.nChrFin_holds : ArtinGalois.BoundedConductorCharacters.NChrFin := by
  unfold ArtinGalois.BoundedConductorCharacters.NChrFin ArtinGalois.BoundedConductorCharacters.ChrFin ArtinGalois.Par.AllL
  intro hL hB _ _ a ε r hIsL y D c
  obtain ⟨-, hLev, hCond⟩ := hB.cond
  obtain ⟨hCon, hNew⟩ := hCond a ε r hIsL
  obtain ⟨d, hd⟩ := hLev y D
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 y).2.2
  have hA : ∀ V : {V : WD y 1 // ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D V c}, ∃ ω : y.Kˣ →* ℂˣ,
      (∀ w, V.1.ρ w 0 0 = ω (a y w)) ∧ ∀ z : y.Kˣ, ‖(z : y.K)‖ = 1 →
        ‖(z : y.K) - 1‖ ≤ (y.q : ℝ) ^ (-((c + d.natAbs : ℕ) : ℤ)) → ω z = 1 :=
    fun V => ArtinGaloisProofs.RankOneCharacterFiniteness.rank_one hIsL hNew hCon D c d hd Φ hΦ V.1 V.2
  choose ω hω using hA
  have hfin := ArtinGaloisProofs.RankOneCharacterFiniteness.finite_restr y (c + d.natAbs) ω (fun i z h1 h2 => (hω i).2 z h1 h2.le)
  obtain ⟨k, g, hg⟩ := ArtinGaloisProofs.RankOneCharacterFiniteness.pick _ hfin
  refine ⟨k, fun j => (g j).1, fun V hV => ?_⟩
  obtain ⟨j, hj⟩ := hg ⟨V, hV⟩
  refine ⟨j, ArtinGaloisProofs.RankOneCharacterFiniteness.unramifiedTwist_of_eq_on_units hIsL.1 (g j).1 V (ω (g j)) (ω ⟨V, hV⟩) Φ hΦ
    (hω (g j)).1 (hω ⟨V, hV⟩).1 ?_⟩
  intro z hz
  have := congrFun hj ⟨RamanujanSelberg.blockScalarDiagonal 1 z, ArtinGaloisProofs.RankOneCharacterFiniteness.scalar_mem_maximalCompact_of_norm_eq_one z hz⟩
  have hdet : Matrix.GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal 1 z : y.G 1) = z := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique]
    exact ArtinGaloisProofs.RankOneCharacterFiniteness.scalarMatrix_rankOne_val z _ _
  simpa [hdet] using this
