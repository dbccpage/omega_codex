import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.ScaledFormsContinuity

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {d d0 e R : ℕ}

theorem exists_translation_scaled_forms (hTau : Tau_Cut p) (hO : RestrictionToSigmaRingHom p) (G' : GaussField₂ p (d + 1)) (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (N : ℕ)
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (hcc : ∀ j, Continuous (c j)) (hci : ∀ v, (∀ j, c j v = 0) → v = 0)
    (ζ : Fin (d + 1 + e) → ℂ_[p]) (hζ : ∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1) :
    ∃ τ : PowerSeries G'.CC → PowerSeries G'.CC,
      (∀ f, Hol (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l)) f →
        Hol (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l)) (τ f) ∧
        τ (PowerSeries.derivative (R := G'.CC) f) = PowerSeries.derivative (R := G'.CC) (τ f) ∧
        ∀ g, Hol (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l)) g →
          τ (f + g) = τ f + τ g ∧ τ (f * g) = τ f * τ g) ∧
      τ PowerSeries.X = PowerSeries.X ∧ (∀ c, τ (PowerSeries.C c) = PowerSeries.C c) ∧
      ∀ f : padicComplexPowerSeries p (d + 1 + e), Tate f → Tate (shift p ζ f) ∧
        τ (onS G'.io (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l)) f) =
          onS G'.io (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l)) (shift p ζ f) := by
  have hL := lin_beta_of_continuous hO _ up (continuous_rangeScalingFactor_form ι N c hcc) G'.io G'.θ
  obtain ⟨n, hn⟩ := hζ
  obtain ⟨ψ, hψ1, hψn⟩ := exists_addChar_of_pow_eq_one (p := p) (fun i => G'.io (ζ i)) n (fun i => by rw [← map_pow, hn, map_one])
  have hTors : Tors (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l)) ψ :=
    ⟨⟨n, hψn⟩, fun a ha => by rw [beta_scaled_eq_zero_imp G' ι N c hci a ha, AddChar.map_zero_eq_one]⟩
  obtain ⟨τ, hτ, hX, hCc, hsh⟩ := hTau G'.CC G'.io (d + 1 + e) _ G'.io_norm hL ψ hTors
  exact ⟨τ, hτ, hX, hCc, fun f hf => hsh f ζ hf hψ1⟩

theorem split_translate_scaled_forms (hF : FunAuxiliaryStatement p) (hTau : Tau_Cut p) (hO : RestrictionToSigmaRingHom p) (G' : GaussField₂ p (d + 1))
    (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (N : ℕ)
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (hcc : ∀ j, Continuous (c j)) (hci : ∀ v, (∀ j, c j v = 0) → v = 0)
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (hT : ∀ i j, Tate (T i j))
    (ζ : Fin (d + 1 + e) → ℂ_[p]) (hζ : ∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1) {xN : Fin R → G'.CC}
    {wN : Fin R → Fin R → PowerSeries G'.CC}
    (hS : Split p (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l))
      (T.map (onS G'.io (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l)))) xN wN) :
    ∃ w, Split p (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l))
      ((T.map (shift p ζ)).map (onS G'.io (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l)))) xN w := by
  have hL := lin_beta_of_continuous hO _ up (continuous_rangeScalingFactor_form ι N c hcc) G'.io G'.θ
  obtain ⟨τ, hτ, hX, hCc, hsh⟩ := exists_translation_scaled_forms hTau hO G' ι N c up hcc hci ζ hζ
  refine ⟨fun i r => τ (wN i r), ?_⟩
  have h1 := split_map_ringHom hF G'.io_norm hL τ hτ hX hCc hS
  have e : (T.map (onS G'.io (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l)))).map τ =
      (T.map (shift p ζ)).map (onS G'.io (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l))) :=
    Matrix.ext fun i j => (hsh _ (hT i j)).2
  rwa [e] at h1

end
end AbsoluteGrothendieck.W72.U
