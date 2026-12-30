import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.DiagonalTranslate
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.unramifiedKirillovNorm_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.I3J := by
  intro U1 U2 U3 U4 U5
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.I3
  intro a4 l1d plax ell sptr wsu wsp hyps
  have U1' := U1 a4 l1d plax ell sptr wsu wsp hyps
  have U5' := U5 plax
  unfold ForallGlobalChoices ForallTwistData at *
  intro k _ _ k' L K _ _ hS T gc hb g n O hn
  obtain ⟨κ₀, hκ⟩ := U1' k k' L K hS T gc hb g n O hn
  refine ⟨κ₀, fun κ hκ₀ Tw hN S hY v hv h => ?_⟩
  set Q := g.Qi v h with hQ
  have hex : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S x := hY.2
  have hT0 : ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S = hex.choose.2 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.T0; rw [dif_pos hex]
  obtain ⟨-, -, -, hD, -, -, hR⟩ := hex.choose_spec
  set t := cpt Q.w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) with ht
  obtain ⟨hw, hK, -, hψQ⟩ := g.hi v h
  have hqv : Q.x.q = (places k).q v := by
    show Ideal.absNorm Q.w.asIdeal = _
    rw [hw]; rfl
  have hq : 1 < Q.x.q := by
    rw [hqv]; exact lt_of_lt_of_le (by norm_num) ((plax k).1 v)
  have hdiag : t.val.IsDiag := by
    rw [ht, hT0]; exact ArtinGaloisProofs.HeckeTranslateConjugate.diag_cpt _ _ hD
  obtain ⟨c3, hc3, H3⟩ := U3 _ _ _ Q (2 * n) t hK hq hdiag
  have hq1 : (1 : ℝ) < (Q.x.q : ℝ) := by exact_mod_cast hq
  refine ⟨c3 * (1 - (Q.x.q : ℝ) ^ (-(((2 * n : ℕ) : ℝ) + 1))), mul_pos hc3 (sub_pos.2 ?_), ?_⟩
  · exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (by have : (0:ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  intro i τ π hM φ σ hF hL W hW
  obtain ⟨α, hα, hα1, hH⟩ := hκ κ hκ₀ Tw hN S hY v hv h i τ π hM φ σ hF hL W hW
  have hs := U4 (2 * n) (Q.x.q : ℝ) α hq1 hα1
  obtain ⟨D, -, hC⟩ := hR i 0 (by simp [IsSupportedOffS])
  have hC' := hC v (Finset.mem_sdiff.1 hv).2 Q.w (by rw [show Q.w = v.1 from hw]; exact Finset.mem_insert_self _ _)
  rw [← hT0] at hC'
  have hψeq : ∀ z, Q.Dx.ψ z = (g.Z (2 * n + 1)).ψl Q.w z := fun z => by
    rw [hψQ z, ArtinGalois.AdelicMeasuresSpectralDensities.Fix.ψl, AddChar.compAddMonoidHom_apply, g.hψ.1]; rfl
  have hcond : ∀ a : Fin (2 * n + 1), a.val < 2 * n →
      (∀ y : Q.x.K, ‖y‖ ≤ 1 → Q.Dx.ψ (ArtinGaloisProofs.HeckeTranslateConjugate.cT t a * y) = 1) ∧
      ∃ y : Q.x.K, ‖y‖ ≤ RamanujanSelberg.q Q.x.v ∧ Q.Dx.ψ (ArtinGaloisProofs.HeckeTranslateConjugate.cT t a * y) ≠ 1 := by
    intro a ha
    have e := hC' a ⟨a.val + 1, by omega⟩ rfl
    simp only [ArtinGaloisProofs.HeckeTranslateConjugate.cT, dif_pos (show a.val + 1 < 2 * n + 1 by omega), hψeq]
    exact e
  have hCS : ∀ l : Fin (2 * n + 1) → ℤ, W (t * uniformizerPowerDiagonal Q.x Q.Dx.ϖ l) =
      if Antitone l then (Real.sqrt Q.x.q : ℂ) ^ (-(∑ i : Fin (2 * n + 1), (((2 * n : ℕ) : ℤ) - 2 * (i : ℤ)) * l i)) * schurIntWeight l α
      else 0 := by
    intro l
    have key := U2 Q.x (2 * n) Q.Dx.ψ (ArtinGaloisProofs.HeckeTranslateConjugate.cT t) α Q.Dx.ϖ (fun g => W (t * g)) Q.Dx.unif hcond
      (fun u g hu hu1 => ArtinGaloisProofs.HeckeTranslateConjugate.left_tr σ Q.Dx.ψ W hW.1 t hdiag u g hu hu1)
      (fun a u h1 h2 => by show W (t * (a * u)) = W (t * a); rw [← mul_assoc]; exact hW.2.1 _ u h1 h2)
      (ArtinGaloisProofs.HeckeTranslateConjugate.hecke_tr α W t hH) l
    simp only [mul_one] at key
    rw [key, hW.2.2, mul_one]
  have hk := H3 α hα1 hs.summable W (fun a u h1 h2 => by rw [hW.2.1 a u h1 h2]) hCS
  have hl : ‖localRankinSelbergLAtOne (base T) v π‖ = (∏ a, ∏ b, ‖1 - α a * conj (α b) / ((places k).q v : ℂ)‖)⁻¹ := by
    rcases hα with hα | hα
    · exact U5' k k' L K hS T gc hb g n O hn Tw hN i τ π hM v (Finset.mem_sdiff.1 hv).2 h α hα hα1
    · rw [U5' k k' L K hS T gc hb g n O hn Tw hN i τ π hM v (Finset.mem_sdiff.1 hv).2 h _ hα
        (fun j => by rw [Complex.norm_conj]; exact hα1 j), ArtinGaloisProofs.HeckeTranslateConjugate.prod_conj]
  rw [hk, hs.tsum_eq, hl, ← hqv]
  push_cast
  ring
