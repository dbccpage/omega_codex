import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.HolomorphicSubring

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem lin_beta_of_continuous (hO : RestrictionToSigmaRingHom p) {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (hc : ∀ j, Continuous (c j)) {CC : Type}
    [NontriviallyNormedField CC] [CharZero CC] (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC) :
    Lin io (beta p io t c) :=
  (hO d e c up CC io t).2.2.1 hc

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h : ℕ}

theorem lin_add_eq₂ {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hβ : Lin io β) (a b : Fin h → ℤ_[p]) :
    β (a + b) = β a + β b := by
  rw [hβ (a + b), hβ a, hβ b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

def latticeCosetSetoid {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hβ : Lin io β) : Setoid CC where
  r := Eqv β
  iseqv := ⟨fun x => ⟨0, by simp [lin_zero_eq_zero hβ]⟩, fun ⟨a, ha⟩ => ⟨-a, by rw [lin_map_neg hβ, ha]; ring⟩,
    fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [hb, ha, lin_add_eq₂ hβ]; ring⟩⟩

theorem continuous_of_lin {io : ℂ_[p] →+* CC} (hz : Continuous (io.comp (GaussFieldAbelConverse.zc p))) {β : (Fin h → ℤ_[p]) → CC}
    (hβ : Lin io β) : Continuous β := by
  have e : β = fun a => ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1) := funext hβ
  rw [e]
  exact continuous_finset_sum _ fun i _ => ((hz.comp (continuous_apply i)).mul continuous_const)

theorem eventually_near_iff_eqv {β : (Fin h → ℤ_[p]) → CC} (hc : Continuous β) (y x : CC) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), (IsNearModLattice β μ y x ↔ Eqv β y x) := by
  by_cases hE : Eqv β y x
  · filter_upwards [self_mem_nhdsWithin] with μ hμ
    refine ⟨fun _ => hE, fun _ => ?_⟩
    obtain ⟨a, ha⟩ := hE
    exact ⟨a, by rw [ha]; simpa using (le_of_lt (Set.mem_Ioi.mp hμ))⟩
  · have hf : Continuous fun a => ‖x - y - β a‖ := (continuous_const.sub hc).norm
    obtain ⟨a0, -, ha0⟩ := (isCompact_univ (X := Fin h → ℤ_[p])).exists_isMinOn Set.univ_nonempty
      hf.continuousOn
    have hpos : 0 < ‖x - y - β a0‖ := by
      rw [norm_pos_iff]; intro e; exact hE ⟨a0, by linear_combination e⟩
    filter_upwards [Ioo_mem_nhdsGT hpos] with μ hμ
    refine ⟨fun ⟨a, ha⟩ => absurd (lt_of_le_of_lt ((ha0 (Set.mem_univ a)).trans ha) hμ.2) (lt_irrefl _),
      fun h' => absurd h' hE⟩

end
end AbsoluteGrothendieck.W72.U
