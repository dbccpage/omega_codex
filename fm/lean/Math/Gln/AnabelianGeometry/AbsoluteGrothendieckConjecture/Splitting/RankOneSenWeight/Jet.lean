import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RankOneSenWeight.Cocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.OrderZeroJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.PrimitiveRow
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations

set_option linter.unusedSimpArgs false
namespace AbsoluteGrothendieck.WeightTowerSplitting.RankOneSenWeight
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
open AbsoluteGrothendieck.OpenSubgroupModule.Sec AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {h : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]} {u : padicInertiaSubgroup p → padicIntMvPowerSeries p h}
  {T : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p h)}

theorem taylorCoeffAt_zA_zero_eq_ev (ζ : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) : taylorCoeffAt (fun i => ζ i - 1) (zA p f) 0 = ev p ζ f := by
  rw [taylorCoeffAt_zero₂]
  unfold FreeProPHodgeTateWeights.B.evalCpPowerSeries DeterminantFactorization.ev FreeProPHodgeTateWeights.B.evalPadicIntSeries
  congr 1

theorem taylorCoeffAt_zero_eq_evA (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : taylorCoeffAt (fun i => ζ i - 1) f 0 = evA p ζ f := by
  rw [taylorCoeffAt_zero₂]
  unfold FreeProPHodgeTateWeights.B.evalCpPowerSeries evA
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show _ = shift p ζ f 0
  unfold shift
  congr 1
  funext J
  simp

theorem evA_senOperator_at_torsion_point (hS : OpenSubgroupModule.Sen p act N (rankOneCocycleMatrix₂ u) T) {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) :
    (∀ γ : ℤ, WtU p u ζ γ → evA p ζ (T 0 0) = γ) ∧ ∃ y : ℂ_[p], y ≠ 0 ∧
      hasCyclotomicDeriv (fun σ : padicInertiaSubgroup p => ev p ζ (u σ) * σ • y) y (evA p ζ (T 0 0) * y) := by
  obtain ⟨n, hn⟩ := id hζ
  set zz : Fin h → ℂ_[p] := fun i => ζ i - 1 with hzzdef
  have hzz : ∀ i, (1 + zz i) ^ (p ^ n) = 1 := fun i => by simp [zz, hn i]
  obtain ⟨m, hzm⟩ := tor_rad hzz
  have hrad : torsionPointRadius p m ∈ admissibleNormRadii ℂ_[p] p := rho_mem_admissibleNormRadii₂ m
  let π := jetLinearMap 1 hzm 0
  let e0 : Fin 1 × multiIndexDegLe h 0 := (0, zeroMultiIndex h)
  have hx : ∀ {a b : Fin 1 × multiIndexDegLe h 0 → ℂ_[p]}, a e0 = b e0 → a = b := fun {a b} e => funext fun j => by
    rw [show j = e0 from Prod.ext (Subsingleton.elim _ _) (eq_zeroMultiIndex _)]; exact e
  have memC : ∀ a : ℂ_[p], (fun _ => (MvPowerSeries.C a : padicComplexPowerSeries p h)) ∈ convergentVectors p h 1 (torsionPointRadius p m) :=
    fun a i => AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf.C_mem_openDiscConvergentSubring a _ hrad
  have J1 : ∀ a : ℂ_[p], π ⟨_, memC a⟩ e0 = a := fun a => taylorCoeffAt_C_zero₃ zz a
  have J2 : ∀ a : ℂ_[p], π (senOperatorConvergent hS m ⟨_, memC a⟩) e0 = evA p ζ (T 0 0) * a := fun a => by
    show taylorCoeffAt zz (OpenSubgroupModule.SenOperatorOnVectors p N T (fun _ => MvPowerSeries.C a) 0) 0 = _
    unfold OpenSubgroupModule.SenOperatorOnVectors
    rw [eulerDerivation_C₂, zero_add, Matrix.mulVec, dotProduct, Fin.sum_univ_one, mul_comm, taylorCoeffAt_C_mul, mul_comm,
      taylorCoeffAt_zero_eq_evA]
  obtain ⟨K, oK, lK, hK⟩ := exists_open_subgroup_congruenceLevel hS.1 (n + 1)
  have J3 : ∀ σ ∈ K, ∀ v, π (actionConvergent act (rankOneCocycleMatrix₂ u) m σ v) e0 = ev p ζ (u σ) * σ • π v e0 := fun σ hσ v => by
    show jetLinearMap 1 hzm 0 (actionConvergent act (rankOneCocycleMatrix₂ u) m σ v) (0, zeroMultiIndex h) = _
    rw [jetL_act hzm 0 hzz (hK σ hσ) v, twistedActionJetMap_order_zero, Fin.sum_univ_one,
      show cocycleOverPadicComplex p (rankOneCocycleMatrix₂ u) σ 0 0 = zA p (u σ) from rfl, taylorCoeffAt_zA_zero_eq_ev]
  obtain ⟨⟨Th, hTh⟩, hw⟩ := jet_tor hzm 0 hS hzz
  refine ⟨fun γ ⟨H, x, oH, x0, hH⟩ => ?_, ?_⟩
  · have e := congrFun (hw ⟨_, memC x⟩ γ (H ⊓ K) (oH.inter oK) fun σ hσ => hx (by
      have := J3 σ hσ.2 ⟨_, memC x⟩
      rw [J1] at this
      refine this.trans ((hH σ hσ.1).trans ?_)
      rw [Pi.smul_apply, smul_eq_mul]
      exact congrArg _ (J1 x).symm)) e0
    have e2 : evA p ζ (T 0 0) * x = γ * x := (J2 x).symm.trans (e.trans (congrArg ((γ : ℂ_[p]) * ·) (J1 x)))
    exact mul_right_cancel₀ x0 e2
  · have hsp := mem_span_differentiable_vectors π (hS.2.2.2.2.2 m) (jetL_bd hzm 0) ⟨_, memC 1⟩
    have hex : ∃ v : {v : convergentVectors p h 1 (torsionPointRadius p m) // ∃ w, hasSenDerivativeAtRadius p act (torsionPointRadius p m) act.G (rankOneCocycleMatrix₂ u) v w},
        π v e0 ≠ 0 := by
      by_contra hn0
      push Not at hn0
      have : Submodule.span ℂ_[p] (Set.range fun v : {v : convergentVectors p h 1 (torsionPointRadius p m) //
          ∃ w, hasSenDerivativeAtRadius p act (torsionPointRadius p m) act.G (rankOneCocycleMatrix₂ u) v w} => π v) = ⊥ :=
        Submodule.span_eq_bot.2 (by rintro _ ⟨v, rfl⟩; exact hx (hn0 v))
      rw [this, Submodule.mem_bot] at hsp
      have h1 := J1 1
      rw [hsp] at h1
      exact zero_ne_one h1
    obtain ⟨⟨v, w, hd⟩, hv⟩ := hex
    refine ⟨π v e0, hv, ?_⟩
    have e : w = OpenSubgroupModule.SenOperatorOnVectors p N T v.1 := (hS.2.2.2.2.2 m).1 _ _ hd
    obtain ⟨-, hw', L, oL, -, hf, hl⟩ := hd
    rw [sc_l_eq oL] at hl
    have h1 := tendsto_pi_nhds.1 (jet_lim π (jetL_bd hzm 0) _ (fun σ => actionConvergent act (rankOneCocycleMatrix₂ u) m σ v) v
      ⟨w, hw'⟩ hl) e0
    have h2 : π ⟨w, hw'⟩ e0 = evA p ζ (T 0 0) * π v e0 := by
      rw [show (⟨w, hw'⟩ : convergentVectors p h 1 (torsionPointRadius p m)) = senOperatorConvergent hS m v from Subtype.ext e, ← J2]
      have : π v = π ⟨_, memC (π v e0)⟩ := hx (J1 _).symm
      show jetLinearMap 1 hzm 0 _ e0 = jetLinearMap 1 hzm 0 _ e0
      rw [hTh, hTh]
      exact congrArg (fun q => Th q e0) this
    rw [h2] at h1
    refine hasCyclotomicDeriv_congr oK (fun σ hσ => J3 σ hσ v) ⟨⟨L, oL, fun σ hσ hc => ?_⟩, h1⟩
    exact congrArg (fun q => π q e0) (Subtype.ext (hf σ hσ hc))

end
end AbsoluteGrothendieck.WeightTowerSplitting.RankOneSenWeight
