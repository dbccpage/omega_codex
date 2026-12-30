import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.SplitCoordinates
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinSoluble.X.A12.Loc
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini
attribute [local instance] ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_measurableSpace_gl_adicCompletion ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_borelSpace_gl_adicCompletion
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {m : ℕ}

theorem split_cut (hc : ConjStd) {μw} (hμ : LocHaar (k := k) (N := m + 1) μw) (v : (places k).V) (h : (places k).split v) :
    ∃ (β : RamanujanSelberg.G k (m + 1) → ℝ) (κ : ℂ), LocCut g v β ∧ ∀ ω Φ, (g.Qs v h).Test (n := m + 1) ω Φ →
      ∀ (σ : LocalCorrespondence.Irr (g.Qs v h).x (m + 1)) W₁, ∀ W₂ ∈ σ.Wh (g.Qs v h).D.ψ⁻¹,
      productMeasureIntegralAbovePlace μw v (fun y => (β y : ℂ) * Φ (cpt (g.Qs v h).w (g.act 1 y)).val *
        conj ((g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂ (cpt (g.Qs v h).w (g.act 1 y)).val)) =
      κ * (g.Qs v h).haarIntegralModCenter fun s => Φ s * conj ((g.Qs v h).SplitTestFunctionOfWhittaker W₁ W₂ s) := by
  have e := (g.hs v h).1
  generalize g.Qs v h = Q at e ⊢
  obtain ⟨w, ch⟩ := v
  obtain rfl : Q.w = w := e
  have := fun w => (hμ w).1
  obtain ⟨κ, I⟩ := SplitCoordinates₂.integral g Q.w h (μw _) (μw _) Q.D
  refine ⟨_, κ, SplitCoordinates₂.locCut g m.succ_pos ⟨_, ch⟩ h (μw Q.w) (hμ _).2, ?_⟩
  rintro ω Φ ⟨⟨V, hV, i⟩, ⟨C, c, u, s⟩, -⟩ σ W₁ W₂ hW
  obtain ⟨U, hU, j⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.whittaker_right_invariant_nhds_one hW
  refine (if_pos h).trans ?_
  rw [ArtinGaloisProofs.SupercuspidalFixedPlace.haarModCentre_eq_cut]
  simp only [mul_assoc]
  refine I (fun s => Φ s * conj (Q.SplitTestFunctionOfWhittaker W₁ W₂ s)) (ArtinGaloisProofs.SupercuspidalFixedPlace.cut_lc (ArtinGaloisProofs.SupercuspidalFixedPlace.lc_right
    (Filter.inter_mem hU (Units.continuous_val.tendsto 1 hV)) fun x a k => ?_)).continuous
    (ArtinGaloisProofs.SupercuspidalFixedPlace.cut_cs m.succ_pos c u fun x n => (s _ (left_ne_zero_of_mul n)).2)
  have e : Φ (x * a).val = Φ x.val := by simpa using i x.val 1 a.val (mem_of_mem_nhds hV) k.2 (by simp) (Matrix.isUnits_det_units a)
  refine congrArg₂ (fun a f => a * conj (Q.per W₁ f)) e (funext fun b => ?_)
  rw [ArtinGaloisProofs.a12_lift.ev_mul, ArtinGaloisProofs.a12_lift.ev_mul, ← mul_assoc, j _ a k.1]

end ArtinSoluble.X.A12.Loc
