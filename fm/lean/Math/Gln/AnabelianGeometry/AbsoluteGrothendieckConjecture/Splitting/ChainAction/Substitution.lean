import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainAction.Transport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrix

namespace AbsoluteGrothendieck.WeightTowerSplitting.Real
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def re_sub {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h :=
  ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (Matrix.of (openActionMatrixEntry p act σ))).1.choose.toRingHom

theorem re_sub_apply {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    re_sub act σ f = openActionSubst p act σ f :=
  ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (Matrix.of (openActionMatrixEntry p act σ))).1.choose_spec f

theorem re_push_cont {h : ℕ} (y : Matrix (Fin h) (Fin h) ℤ_[p]) : Continuous (DeterminantFactorization.push p y) := by
  refine continuous_pi fun I => continuousOn_univ.1 ?_
  exact (DeterminantFactorization.substitutionJointContinuity_holds p (padicIntMvPowerSeries p h) Set.univ h h).1 (fun _ => y) id (fun _ _ => continuousOn_const)
    (fun J => (MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] J).continuousOn) I

theorem re_sub_cont {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : Continuous (re_sub act σ) := by
  rw [show ⇑(re_sub act σ) = DeterminantFactorization.push p (Matrix.of (openActionMatrixEntry p act σ)) from funext (re_sub_apply act σ)]
  exact re_push_cont _

theorem re_inv_cont {h : ℕ} : Continuous (ChainComplexLemmas.inversionAlgHom p h).toRingHom := by
  rw [show ⇑(ChainComplexLemmas.inversionAlgHom p h).toRingHom = DeterminantFactorization.push p (ChainComplexLemmas.negOneMatrix p h) from
    funext fun f => (ChainComplexLemmas.inversionAlgHom_apply f).trans (ChainComplexLemmas.ap_inv_eq f)]
  exact re_push_cont _

theorem re_ev_cont {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : Continuous (ChainComplexLemmas.torsionEvalHom hζ) := by
  rw [show ⇑(ChainComplexLemmas.torsionEvalHom hζ) = ev p ζ from funext (ChainComplexLemmas.torsionEvalHom_apply hζ), ← continuousOn_univ]
  obtain ⟨n, hn⟩ := hζ
  exact ((DeterminantFactorization.w64_EV p h).2.2 n ζ hn).2.2.2.2.2 (padicIntMvPowerSeries p h) Set.univ id
    fun J => (MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] J).continuousOn

theorem re_sub_inv {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    re_sub act σ (inv p h f) = inv p h (re_sub act σ f) := by
  rw [re_sub_apply, re_sub_apply, ChainComplexLemmas.ap_inv_eq, ChainComplexLemmas.ap_inv_eq]
  show DeterminantFactorization.push p (Matrix.of (openActionMatrixEntry p act σ)) (DeterminantFactorization.push p (ChainComplexLemmas.negOneMatrix p h) f) =
    DeterminantFactorization.push p (ChainComplexLemmas.negOneMatrix p h) (DeterminantFactorization.push p (Matrix.of (openActionMatrixEntry p act σ)) f)
  rw [((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h _).2.2.1, ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h _).2.2.1]
  simp [ChainComplexLemmas.negOneMatrix]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {W : Subgroup F} {h : ℕ}
  {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}

theorem re_sub_one (hP : Pair p ρ W act ab) (f : padicIntMvPowerSeries p h) : openActionSubst p act 1 f = f := by
  have e : Matrix.of (openActionMatrixEntry p act 1) = 1 := by
    ext i j
    obtain ⟨v, hv, hab⟩ := hP.2.2.2.1 (Pi.single i 1)
    have e1 : (⟨1, hP.1 act.G.one_mem⟩ : H0) = 1 := rfl
    rw [Matrix.of_apply, OpenGroupFoxCalculus.mat_ab hP act.G.one_mem hv hab, e1, map_one, MulAut.one_apply, hab]
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  show DeterminantFactorization.push p (Matrix.of (openActionMatrixEntry p act 1)) f = f
  rw [e]; exact (DeterminantFactorization.groupRingSubstitutionRules_holds p).1 h f

theorem re_sub_cancel (hA : isJointlyContinuousAction p H0 F ρ) (hP : Pair p ρ W act ab) {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ act.G)
    (hτ : τ ∈ act.G) (e : σ * τ = 1) (f : padicIntMvPowerSeries p h) : re_sub act σ (re_sub act τ f) = f := by
  rw [re_sub_apply, re_sub_apply, ← (OpenGroupFoxCalculus.coordinatesExist_holds₃ p H0 F ρ hA W h act ab hP).2.1 σ hσ τ hτ, e, re_sub_one hP]

theorem re_lev (hA : isJointlyContinuousAction p H0 F ρ) (hP : Pair p ρ W act ab) {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
      ∀ v ∈ W, ev p ζ (th p (ab (ρ σ v))) = ev p ζ (th p (ab v)) := by
  obtain ⟨n, hn⟩ := hζ
  obtain ⟨H, ho, hle, hH⟩ := (OpenGroupFoxCalculus.coordinatesExist_holds₃ p H0 F ρ hA W h act ab hP).2.2 n
  refine ⟨H, ho, hle, fun σ hσ v hv => ?_⟩
  have E := ((DeterminantFactorization.w64_EV p h).2.2 n ζ hn).2.1
  rw [ChainComplexLemmas.ap_th_grp, ChainComplexLemmas.ap_th_grp, E, E]
  refine Finset.prod_congr rfl fun j _ => ?_
  have key : ∀ i, PadicInt.toZModPow n (openActionMatrixEntry p act σ i j) = if i = j then 1 else 0 := fun i => by
    have hd := (hH σ hσ).2 i j
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hd
    rw [hd]; split_ifs <;> simp
  rw [OpenGroupFoxCalculus.abelianCoords_action_eq_sum hP σ (hle hσ) hv j]
  simp [key]
end

end
end AbsoluteGrothendieck.WeightTowerSplitting.Real
