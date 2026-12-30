import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.SplittingScaledForms

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {d d0 e R : ℕ}

theorem lin_beta_comp_embedding (hO : RestrictionToSigmaRingHom p) (G : GaussField₂ p (d0 + 1)) (G' : GaussField₂ p (d + 1)) (ι : Fin (d0 + 1) ↪ Fin (d + 1))
    (φ : G.CC →+* G'.CC) (hio : ∀ a, φ (G.io a) = G'.io a) (hθ : ∀ j, φ (G.θ j) = G'.θ (ι j))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (hcc : ∀ j, Continuous (c j)) : Lin G.io (beta p G.io G.θ fun j => c (ι j)) := by
  classical
  let c0 : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]) :=
    fun l => (if l ∈ Set.range ι then (1 : ℂ_[p]) else 0) • c l
  have h0 : ∀ a, φ (beta p G.io G.θ (fun j => c (ι j)) a) = beta p G'.io G'.θ c0 a := fun a => by
    rw [map_beta_eq_sum_range G G' ι φ hio hθ]
    simp only [beta, c0, AddMonoidHom.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  have hc0 : ∀ l, Continuous (c0 l) := fun l => by
    simp only [c0]; rw [AddMonoidHom.coe_smul]; exact (hcc l).const_smul _
  have hL0 := lin_beta_of_continuous hO c0 up hc0 G'.io G'.θ
  intro a
  apply φ.injective
  rw [h0, hL0 a, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hio, h0]

theorem split_shift_map_embedding (hBC : BaseChangeStatement p) (hO : RestrictionToSigmaRingHom p) (G : GaussField₂ p (d0 + 1)) (G' : GaussField₂ p (d + 1))
    (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (φ : G.CC →+* G'.CC) (hφ : ∀ a, ‖φ a‖ = ‖a‖)
    (hio : ∀ a, φ (G.io a) = G'.io a) (hθ : ∀ j, φ (G.θ j) = G'.θ (ι j))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (hcc : ∀ j, Continuous (c j)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (ζ : Fin (d + 1 + e) → ℂ_[p])
    {x : Fin R → G.CC} {w : Fin R → Fin R → PowerSeries G.CC}
    (hE : EigBasis p (beta p G.io G.θ fun j => c (ι j))
      (T.map fun f => onS G.io (beta p G.io G.θ fun j => c (ι j)) (shift p ζ f)) x w) :
    Split p (fun a => φ (beta p G.io G.θ (fun j => c (ι j)) a))
      ((T.map (shift p ζ)).map (onS G'.io fun a => φ (beta p G.io G.θ (fun j => c (ι j)) a)))
      (fun i => φ (x i)) (fun i r => PowerSeries.map φ (w i r)) := by
  have hE' := (hBC G.CC G'.CC G.io φ (d + 1 + e) R _ _ x w G.io_norm hφ
    (lin_beta_comp_embedding hO G G' ι φ hio hθ c up hcc) hE).1
  have e : (T.map fun f => onS G.io (beta p G.io G.θ fun j => c (ι j)) (shift p ζ f)).map (PowerSeries.map φ) =
      (T.map (shift p ζ)).map (onS G'.io fun a => φ (beta p G.io G.θ (fun j => c (ι j)) a)) :=
    Matrix.ext fun i j => AbsoluteGrothendieck.W72.Step.map_restriction_eq φ G.io G'.io hio _ _
  rw [e] at hE'
  exact hE'.1

open Classical in
theorem eigenvalue_counts_near_eq (hF : FunAuxiliaryStatement p) (hTau : Tau_Cut p) (hO : RestrictionToSigmaRingHom p) (hBC : BaseChangeStatement p) (hCmp : Cmp_Cut p)
    (G : GaussField₂ p (d0 + 1)) (G' : GaussField₂ p (d + 1))
    (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (φ : G.CC →+* G'.CC) (hφ : ∀ a, ‖φ a‖ = ‖a‖)
    (hio : ∀ a, φ (G.io a) = G'.io a) (hθ : ∀ j, φ (G.θ j) = G'.θ (ι j))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (hcc : ∀ j, Continuous (c j)) (hci : ∀ v, (∀ j, c j v = 0) → v = 0)
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (hT : ∀ i j, Tate (T i j))
    (ζ : Fin (d + 1 + e) → ℂ_[p]) (hζ : ∃ n : ℕ, ∀ i, ζ i ^ p ^ n = 1)
    {x : Fin R → G.CC} {w : Fin R → Fin R → PowerSeries G.CC}
    (hE : EigBasis p (beta p G.io G.θ fun j => c (ι j))
      (T.map fun f => onS G.io (beta p G.io G.θ fun j => c (ι j)) (shift p ζ f)) x w)
    (μ : ℝ) (hμ : 0 < μ) : ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ,
      (∀ i, ‖beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l) (Pi.single i 1) -
        φ (beta p G.io G.θ (fun j => c (ι j)) (Pi.single i 1))‖ ≤ η) →
      ∀ (xN : Fin R → G'.CC) (wN : Fin R → Fin R → PowerSeries G'.CC),
      Split p (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l))
        (T.map (onS G'.io (beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l)))) xN wN →
      ∀ y, (Finset.univ.filter fun i => IsNearModLattice (fun a => φ (beta p G.io G.θ (fun j => c (ι j)) a)) μ y (xN i)).card =
        (Finset.univ.filter fun i => IsNearModLattice (fun a => φ (beta p G.io G.θ (fun j => c (ι j)) a)) μ y (φ (x i))).card := by
  have hS0 := split_shift_map_embedding hBC hO G G' ι φ hφ hio hθ c up hcc T ζ hE
  have hL0 := lin_comp_ringHom₂ φ hio (lin_beta_comp_embedding hO G G' ι φ hio hθ c up hcc)
  obtain ⟨τ0, _, _, _, hsh⟩ := exists_translation_scaled_forms hTau hO G' ι 0 c up hcc hci ζ hζ
  obtain ⟨η, hη, H⟩ := hCmp G'.CC G'.io (d + 1 + e) R _ (T.map (shift p ζ)) _ _ G'.io_norm hL0
    (fun i j => (hsh _ (hT i j)).1) hS0 μ hμ
  refine ⟨η, hη, fun N hN xN wN hSN y => ?_⟩
  obtain ⟨w1, hS1⟩ := split_translate_scaled_forms hF hTau hO G' ι N c up hcc hci T hT ζ hζ hSN
  exact (H _ (lin_beta_of_continuous hO _ up (continuous_rangeScalingFactor_form ι N c hcc) G'.io G'.θ) hN xN w1 hS1 y).1

end
end AbsoluteGrothendieck.W72.U
