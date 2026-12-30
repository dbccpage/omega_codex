import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightsOnInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.LevelDefs

namespace AbsoluteGrothendieck.WeightTowerSplitting.Pt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem pt_ev_one {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : ev p ζ 1 = 1 := by
  rw [← torsionEvalHom_apply hζ, map_one]
theorem pt_ev_zero {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : ev p ζ 0 = 0 := by
  rw [← torsionEvalHom_apply hζ, map_zero]
theorem pt_ev_single {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) {R : ℕ} (r : Fin R) :
    (fun s => ev p ζ ((Pi.single r 1 : Fin R → padicIntMvPowerSeries p h) s)) = Pi.single r 1 := by
  funext s
  by_cases e : s = r
  · subst e; simp [pt_ev_one hζ]
  · simp [Pi.single_apply, e, pt_ev_zero hζ]
theorem pt_ev_mulVec {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) {R : ℕ} (M : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (x : Fin R → padicIntMvPowerSeries p h) :
    (fun r => ev p ζ ((M *ᵥ x) r)) = M.map (ev p ζ) *ᵥ fun r => ev p ζ (x r) := by
  funext r
  have := RingHom.map_mulVec (torsionEvalHom hζ) M x r
  have e : M.map (torsionEvalHom hζ) = M.map (ev p ζ) := by ext i j; simp [torsionEvalHom_apply]
  have e2 : (torsionEvalHom hζ) ∘ x = fun r => ev p ζ (x r) := funext fun r => torsionEvalHom_apply hζ _
  rw [← torsionEvalHom_apply hζ, this, e, e2]
theorem pt_ev_map_mul {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) {R : ℕ} (M M' : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) :
    (M * M').map (ev p ζ) = M.map (ev p ζ) * M'.map (ev p ζ) := by
  have : (M * M').map (torsionEvalHom hζ) = M.map (torsionEvalHom hζ) * M'.map (torsionEvalHom hζ) := Matrix.map_mul
  have e : ∀ Q : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h), Q.map (torsionEvalHom hζ) = Q.map (ev p ζ) := fun Q => by
    ext i j; simp [torsionEvalHom_apply]
  rw [e, e, e] at this
  exact this
theorem pt_ev_map_one {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) {R : ℕ} :
    (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)).map (ev p ζ) = 1 := by
  ext i j
  by_cases e : i = j
  · subst e; simp [pt_ev_one hζ]
  · simp [e, pt_ev_zero hζ]

theorem pt_ev_sub {act : OpenInertiaAction p h} {n : ℕ} {ζ : Fin h → ℂ_[p]} (hn : ∀ i, ζ i ^ p ^ n = 1) {σ : padicInertiaSubgroup p}
    (hσ : σ ∈ AbsoluteGrothendieck.SenSplittingMarkedGroup.O.inertiaCongruenceLevelSet p act (n + 1)) (f : padicIntMvPowerSeries p h) : ev p ζ (openActionSubst p act σ f) = ev p ζ f := by
  have hn1 : ∀ i, ζ i ^ p ^ (n + 1) = 1 := fun i => by rw [pow_succ, pow_mul, hn i, one_pow]
  have E := (DeterminantFactorization.w64_EV p h).2.2 (n + 1) ζ hn1
  have e0 : openActionSubst p act σ f = DeterminantFactorization.push p (Matrix.of fun i j => openActionMatrixEntry p act σ i j) f := rfl
  rw [e0, E.2.2.1 h (Matrix.of fun i j => openActionMatrixEntry p act σ i j)]
  congr 1
  funext i
  rw [E.2.1]
  have hp1 : 1 < p ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt
  haveI : Fact (1 < p ^ (n + 1)) := ⟨hp1⟩
  have key : ∀ j, PadicInt.toZModPow (n + 1) ((Matrix.of fun i j => openActionMatrixEntry p act σ i j) i j) =
      PadicInt.toZModPow (n + 1) (if i = j then 1 else 0) := fun j => by
    rw [Matrix.of_apply, ← sub_eq_zero, ← map_sub]
    have hd := hσ.2 i j
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact_mod_cast hd
  rw [Finset.prod_eq_single i]
  · rw [key i, if_pos rfl, map_one, ZMod.val_one, pow_one]
  · intro j _ hj
    rw [key j, if_neg (Ne.symm hj), map_zero, ZMod.val_zero, pow_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end
end AbsoluteGrothendieck.WeightTowerSplitting.Pt
