import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.ActionDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.JetLemma

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.IwasawaAlgebraModules
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.W71.Sn (mvSeriesVanishesToOrder Z_actV Z_coeff_eq actV_sub mvSeriesVanishesToOrder_sub_jetPolynomial taylorCoeffAt_zero_eq_coeff mvSeriesVanishesToOrder_mul_left mvSeriesVanishesToOrder_sum formalSeriesExp)
open AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.L0 (form chi dZ)
open scoped MvPowerSeries.WithPiTopology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem sc_jet_diff_atEveryPrime (hS : SenAtEveryPrime p act N U T) (k : ℕ) {ι : Type} [Fintype ι]
    (π : convergentVectors p h R (torsionPointRadius p k) →ₗ[ℂ_[p]] ι → ℂ_[p]) {B : ℝ}
    (hbd : ∀ v, ‖π v‖ ≤ B * vectorGaussNorm (torsionPointRadius p k) v.1)
    (hact : ∀ σ ∈ (⊤ : Subgroup (padicInertiaSubgroup p)), ∀ v, π v = 0 → π (actionConvergent act U k σ v) = 0)
    (v y : convergentVectors p h R (torsionPointRadius p k)) (hd : hasCyclotomicDeriv (fun σ => π (actionConvergent act U k σ v)) (π v) (π y)) :
    π (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k v) = π y := by
  classical
  have hP := hS.2.2.2.2.2 k
  obtain ⟨Th, hTh⟩ := (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.jet_gen hS k π hbd (K := ⊤) isOpen_univ hact).1
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' ℂ_[p]
    (fun u : {u : convergentVectors p h R (torsionPointRadius p k) // ∃ w, hasSenDerivativeAtRadius p act (torsionPointRadius p k) act.G U u w} => π u)
  haveI : Finite κ := hli.finite
  letI : Fintype κ := Fintype.ofFinite κ
  have hdiff : ∀ x : convergentVectors p h R (torsionPointRadius p k), (∃ w, hasSenDerivativeAtRadius p act (torsionPointRadius p k) act.G U x w) →
      hasSenDerivativeAtRadius p act (torsionPointRadius p k) act.G U x (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k x) := fun x ⟨w, hw⟩ => by
    have e : w = (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k x).1 := hP.1 _ _ hw
    rwa [e] at hw
  obtain ⟨u, hu⟩ : ∃ u : κ → convergentVectors p h R (torsionPointRadius p k), u = fun t => (a t).1 := ⟨_, rfl⟩
  have hli' : LinearIndependent ℂ_[p] fun t => π (u t) := by rw [hu]; exact hli
  have hspan : ∀ x, π x ∈ Submodule.span ℂ_[p] (Set.range fun t => π (u t)) := fun x => by
    have := mem_span_differentiable_vectors π hP hbd x
    rw [← hsp] at this
    rw [hu]
    exact this
  have hd' : ∀ t, hasSenDerivativeAtRadius p act (torsionPointRadius p k) act.G U (u t) (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k (u t)) := fun t =>
    hdiff _ (by rw [hu]; exact (a t).2)
  obtain ⟨Linv, hLinv⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 hli'.fintypeLinearCombination_injective)
  have hL : ∀ c : κ → ℂ_[p], Linv (∑ t, c t • π (u t)) = c := fun c => by
    have := LinearMap.congr_fun hLinv c
    rwa [LinearMap.comp_apply, Fintype.linearCombination_apply] at this
  obtain ⟨⟨K, hK, hf⟩, hl⟩ := hd
  rw [← sc_l_eq hK] at hl
  rw [AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.jet_lemma_limit hS.1.1 k π hbd (K := ⊤) isOpen_univ hact u (fun t => AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k (u t)) hd' Linv hL hspan
    v y hK hf hl]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hspan v)
  rw [hTh, ← hc, hL, map_sum]
  simp only [map_smul, hTh]

theorem sc_diff_atEveryPrime (hS : SenAtEveryPrime p act N U T) {v w : Fin R → padicComplexPowerSeries p h}
    (hd : hasCyclotomicDeriv (fun σ => semilinearVectorAction₂ p act U σ v) v w) : SenOperatorOnVectors p N T v = w := by
  funext r
  ext I
  set k := multiIndexTotalDegree I
  obtain ⟨hv', hZ⟩ := mvSeriesVanishesToOrder_sub_jetPolynomial (p := p) k 0 v
  obtain ⟨hw', hW⟩ := mvSeriesVanishesToOrder_sub_jetPolynomial (p := p) k 0 w
  generalize jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoeffsAt 0 k v) = v' at hv' hZ
  generalize jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoeffsAt 0 k w) = w' at hw' hW
  let J : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe h k → ℂ_[p]) :=
    LinearMap.pi fun rK => (coeff rK.2.1).comp (LinearMap.proj rK.1)
  have hJc : Continuous J := continuous_pi fun rK =>
    (WithPiTopology.continuous_coeff ℂ_[p] rK.2.1).comp (continuous_apply rK.1)
  have hJ : ∀ (x : Fin R → padicComplexPowerSeries p h) (x' : convergentVectors p h R (torsionPointRadius p 0)), (∀ r, mvSeriesVanishesToOrder k (x r - x'.1 r)) →
      J x = jetLinearMap R sc_z0 k x' := fun x x' hx => funext fun ⟨r, K, hK⟩ => by
    show coeff K (x r) = taylorCoeffAt 0 (x'.1 r) K
    rw [taylorCoeffAt_zero_eq_coeff]
    exact Z_coeff_eq k (hx r) (mem_multiIndicesDegreeLe_iff.1 hK)
  have h1 := hasCyclotomicDeriv_map J hJc hd
  rw [hJ v ⟨v', hv'⟩ hZ, hJ w ⟨w', hw'⟩ hW] at h1
  have h2 := sc_jet_diff_atEveryPrime hS 0 (jetLinearMap R sc_z0 k) (jetL_bd sc_z0 k) (sc_jet_act k) ⟨v', hv'⟩ ⟨w', hw'⟩
    (hasCyclotomicDeriv_congr (K := ⊤) isOpen_univ (fun σ _ => hJ _ _ fun l => by
      show mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U σ v l - semilinearVectorAction₂ p act U σ v' l)
      rw [← Pi.sub_apply, actV_sub]
      exact Z_actV k act U σ _ (fun r => hZ r) l) h1)
  have h3 : mvSeriesVanishesToOrder k (SenOperatorOnVectors p N T v' r - w' r) := (sc_jet_eq k _ _).1 h2 r
  have h4 : mvSeriesVanishesToOrder k (SenOperatorOnVectors p N T v r - SenOperatorOnVectors p N T v' r) := by
    rw [← Pi.sub_apply, ← senOperatorOnVectors_sub]
    exact senOperator_preserves_vanishing_order k _ (fun r => hZ r) r
  rw [Z_coeff_eq k h4 le_rfl, Z_coeff_eq k h3 le_rfl, Z_coeff_eq k (hW r) le_rfl]

end

end AbsoluteGrothendieck.OpenSubgroupModule.Sec
