import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorRestriction.DeepUnitRoots
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.WeilGroupCharacters
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.UnramifiedAdditiveCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.condResLow
variable {z : LocalCorrespondence.LF}

theorem cpow_eq (q : ℂ) (f : ℕ) (s : ℂ) : q ^ (-((f : ℂ) * s)) = (q ^ (-s)) ^ f := by
  rw [← Complex.cpow_nat_mul]; congr 1; ring

theorem psi_cond {ψ : AddChar z.K Circle} (h : ArtinGalois.EllipticWhittakerLocal.PsiUnr ψ) (m : ℤ) :
    (∀ y : z.K, ‖y‖ ≤ (z.q : ℝ) ^ m → ψ y = 1) ↔ m ≤ 0 := by
  have q1 := one_lt_q z
  constructor
  · intro H
    by_contra hm
    obtain ⟨b, hb, hb1⟩ := h.2
    exact hb1 (H b (hb.trans (by
      calc (z.q : ℝ) = (z.q : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
        _ ≤ _ := zpow_le_zpow_right₀ q1.le (by omega))))
  · intro hm y hy
    exact h.1 y (hy.trans (zpow_le_one_of_nonpos₀ q1.le hm))

theorem psi_unr {ψ : AddChar z.K Circle}
    (h : ∀ m : ℤ, (∀ y : z.K, ‖y‖ ≤ (z.q : ℝ) ^ m → ψ y = 1) ↔ m ≤ 0) : ArtinGalois.EllipticWhittakerLocal.PsiUnr ψ := by
  refine ⟨fun b hb => (h 0).2 le_rfl b (by simpa using hb), ?_⟩
  by_contra H
  push_neg at H
  have := (h 1).1 fun y hy => H y (by simpa using hy)
  omega

theorem succ_le_aW_of_character_ne_one {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hS : LocalCorrespondence.LocalDataNonempty) (χ : LocalCorrespondence.WD z 1)
    {ϖ : z.Kˣ} (hu : RamanujanSelberg.Unif z.v ϖ) {m : ℕ} {w : z.W} (hc : ArtinGalois.EllipticPrimeRank.Congr z ϖ m (a z w : z.K))
    (hd : LocalCorrespondence.LF.deg w = 0) (hne : χ.ρ w ≠ 1) : m + 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε χ := by
  have hR : ArtinGalois.EllipticWhittakerLocal.IsRamifiedWeilCharacter χ := ⟨w, hd, hne⟩
  obtain ⟨f, hf1, htriv, hex⟩ := ArtinGaloisProofs.WeilGroupCharacters.condEx a ε r hL z χ ϖ hu hR
  obtain ⟨D0, hD0⟩ := ArtinGaloisProofs.UnramifiedAdditiveCharacter₂.exists_unr hS z
  obtain ⟨Φ0, hΦ0⟩ := (hS.1 z).2.2
  have hne' : Set.Nonempty {c : ℕ | ∃ (D : LocalCorrespondence.Ms z) (Φ : z.W) (b : ℂ),
      LocalCorrespondence.LF.deg Φ = -1 ∧ (∀ m : ℤ, (∀ y : z.K, ‖y‖ ≤ (z.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
      ∀ s, χ.eps ε Φ D.ψ s = b * (z.q : ℂ) ^ (-(c * s))} := by
    obtain ⟨c0, -, hc0⟩ := ArtinGaloisProofs.WeilGroupCharacters.tateRam a ε r hL z D0 χ Φ0 ϖ f hu hD0 hΦ0 hf1 htriv hex
    exact ⟨f, D0, Φ0, c0, hΦ0, psi_cond hD0, fun s => by rw [hc0 s, cpow_eq]⟩
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  refine le_csInf hne' ?_
  rintro c ⟨D, Φ, b, hΦ, hψ, heps⟩
  have hU := psi_unr hψ
  obtain ⟨c0, hc00, hc0⟩ := ArtinGaloisProofs.WeilGroupCharacters.tateRam a ε r hL z D χ Φ ϖ f hu hU hΦ hf1 htriv hex
  have hb : b = c0 := by
    have e1 := heps 0
    rw [hc0 0] at e1
    simpa using e1.symm
  obtain ⟨-, hcc, -⟩ := ArtinGaloisProofs.WeilGroupCharacters.charCond a ε r hL z D χ Φ ϖ c hu hU hΦ hR
    ⟨b, hb ▸ hc00, fun s => by rw [heps s, cpow_eq]⟩
  by_contra hlt
  push_neg at hlt
  apply hne (hcc w _ hd)
  unfold ArtinGalois.EllipticPrimeRank.Congr at hc ⊢
  refine hc.trans ?_
  rw [norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) (unif_lt hu).le (by omega)

end ArtinGaloisProofs.condResLow
