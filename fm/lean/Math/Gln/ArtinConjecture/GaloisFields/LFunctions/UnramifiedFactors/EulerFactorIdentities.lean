import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.Summability
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem badPlaces_subset_exceptional_of_sysY {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
    {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (h : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) :
    (W0 T Tw n gc).S ⊆ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S := by
  have hx : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S x := h.2
  intro v hv
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.E0
  rw [dif_pos hx]
  exact hx.choose_spec.1 v hv

theorem sys_facts (hA4 : ArtinGalois.PW.A4true) (hPl : ArtinGalois.PW.PlAx) (hH : Hyps)
    (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hB : BaseField k) (g : GlobalChoices k) (n : ℕ)
    (O : ℝ) (κ : ℕ) (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (hSY : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (π : Form k) :
    0 < PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π ∧
    AsC (W0 T Tw n gc) 1 π 0 = PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 *
      ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S, ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.lAs (base T) v π ∧
    (W0 T Tw n gc).Res π = PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π *
      ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S, ‖ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.localRankinSelbergLAtOne (base T) v π‖ := by
  have hax : (base T).toPlaces.HasBoundedNormMultiplicity := hPl k
  have hsub := badPlaces_subset_exceptional_of_sysY S hSY
  have hq : ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S, 1 < (base T).q v := fun v _ => by
    have := hax.1 v; omega
  obtain ⟨K₁, hK₁⟩ := (hH.2.2.2.2.1 k k' L K hS T gc hB).1 ((base T).rank π)
  have hb : ∀ p, ‖(base T).dat π p‖ ≤ max K₁ 0 * ((nm p : ℕ) : ℝ) ^ (-(1 / (((base T).rank π : ℝ) ^ 2 + 1))) := by
    intro p
    refine (hK₁ π p le_rfl).trans ?_
    unfold th
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨A₀, hA₀⟩ := hA4 k k' L K hS T hB
  obtain ⟨C, hC1, hC⟩ := hA₀ (max A₀ ((base T).rank π)) (le_max_left _ _)
  have h4 := hC 0 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  have hR : (base T).rank π ≤ (⟨max A₀ ((base T).rank π), 0, C⟩ : Consts).R := by
    unfold Consts.R; simp only; omega
  have hsumm : ∀ x : ℝ, 0 < x → Summable (fun p => ‖sh (off (W0 T Tw n gc).S ((base T).dat π)) x p‖ ^ 2) :=
    fun x hx => h4.summ π hR x hx
  have hAs := ArtinGaloisProofs.MeanTestUnramified.partialAsaiContinuation_split (W0 T Tw n gc).S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) hsub 1 π (max K₁ 0)
    (le_max_right _ _) hq hb (fun u hu => summable_off_linearTerm hax _ _ hsumm u hu)
    (fun u hu => summable_off_quadraticTerm hax _ _ hsumm u (by linarith))
  have hDD := ArtinGaloisProofs.MeanTestUnramified.rankinSelbergResidue_eq_mul_prod_sdiff (W0 T Tw n gc).S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) hsub π (max K₁ 0)
    (le_max_right _ _) hq hb (fun z hz => summable_off_hermitianTerm hax _ _ hsumm z hz)
  have hRS : (W0 T Tw n gc).Res π = PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π *
      ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S, ‖ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.localRankinSelbergLAtOne (base T) v π‖ := by
    show ‖DDc (base T) (W0 T Tw n gc).S π π 0‖ = _
    rw [hDD, norm_mul, norm_prod]
    rfl
  refine ⟨?_, ?_, hRS⟩
  · obtain ⟨Kb, hKb, hbr⟩ := h4.brumleyBound₂
    have h0 := hbr π π hR hR 0
    have hc := h4.rank π
    have hpos : 0 < (W0 T Tw n gc).Res π := by
      refine lt_of_lt_of_le ?_ (le_of_le_of_eq h0 ?_)
      · have : 0 < (base T).cond π * (base T).cond π * (1 + |(0 : ℝ)|) := by
          have := hc.2; positivity
        positivity
      · show ‖(W0 T Tw n gc).DD π π (((0 : ℝ) : ℂ) * I)‖ = ‖(W0 T Tw n gc).DD π π 0‖
        simp
    rw [hRS] at hpos
    have hnn : 0 ≤ PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π := norm_nonneg _
    rcases hnn.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
  · show PartialAsaiContinuation (base T) (W0 T Tw n gc).S 1 π 0 = _
    rw [hAs]
    rfl

end ArtinGaloisProofs.MeanTestUnramified
