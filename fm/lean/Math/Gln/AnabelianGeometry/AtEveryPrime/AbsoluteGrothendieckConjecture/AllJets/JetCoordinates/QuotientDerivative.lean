import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetCoordinates.QuotientDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.BoundedQuotient
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.JetLemmaLimit

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetCoordinates₂
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem quotient_deriv_eq_map_senOperator_atEveryPrime (hS : SenAtEveryPrime p act N U T) (k : ℕ) {ι : Type} [Fintype ι]
    (π : convergentVectors p h R (torsionPointRadius p k) →ₗ[ℂ_[p]] ι → ℂ_[p]) {B : ℝ}
    (hbd : ∀ v, ‖π v‖ ≤ B * vectorGaussNorm (torsionPointRadius p k) v.1) {K : Subgroup (padicInertiaSubgroup p)}
    (hK : IsOpen (K : Set (padicInertiaSubgroup p))) (hact : ∀ σ ∈ K, ∀ v, π v = 0 → π (actionConvergent act U k σ v) = 0)
    (v0 y0 : convergentVectors p h R (torsionPointRadius p k)) {K' : Subgroup (padicInertiaSubgroup p)} (hK' : IsOpen (K' : Set (padicInertiaSubgroup p)))
    (hvf : ∀ σ ∈ K', inertiaCyclotomicCharVal p σ = 1 → π (actionConvergent act U k σ v0) = π v0)
    (hvl : Tendsto (fun σ => ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ • (π (actionConvergent act U k σ v0) - π v0))
      (𝓝[{σ | σ ∈ K' ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 (π y0))) : π y0 = π (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k v0) := by
  classical
  have hP := hS.2.2.2.2.2 k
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
  have hd : ∀ t, hasSenDerivativeAtRadius p act (torsionPointRadius p k) act.G U (u t) (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k (u t)) := fun t =>
    hdiff _ (by rw [hu]; exact (a t).2)
  obtain ⟨Linv, hLinv⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 hli'.fintypeLinearCombination_injective)
  have hL : ∀ c : κ → ℂ_[p], Linv (∑ t, c t • π (u t)) = c := fun c => by
    have := LinearMap.congr_fun hLinv c
    rwa [LinearMap.comp_apply, Fintype.linearCombination_apply] at this
  have core := AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.jet_lemma_limit hS.1.1 k π hbd hK hact u (fun t => AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k (u t)) hd Linv hL hspan
  set Th := (Fintype.linearCombination ℂ_[p] fun t => π (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k (u t))).comp Linv with hTh
  have hThy : ∀ y, Th y = ∑ t, Linv y t • π (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k (u t)) := fun y => by
    rw [hTh, LinearMap.comp_apply, Fintype.linearCombination_apply]
  have hall : ∀ v, π (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k v) = Th (π v) := by
    obtain ⟨D, hD0, hD⟩ := AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperator_gaussNorm_bound hS k
    intro v
    have h1 := mem_span_differentiable_vectors (π.comp (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k) - Th.comp π)
      (B := |B| * D + ‖LinearMap.toContinuousLinearMap Th‖ * |B|) hP (fun x => ?_) v
    · rw [Submodule.span_eq_bot.2, Submodule.mem_bot] at h1
      · exact sub_eq_zero.1 h1
      · rintro _ ⟨⟨x, hx⟩, rfl⟩
        obtain ⟨-, -, Hv, hHv, -, hf, hl⟩ := hdiff x hx
        refine sub_eq_zero.2 ((core x (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k x) hHv (fun σ hs h1 => congrArg π (Subtype.ext (hf σ hs h1)))
          (jet_lim π hbd _ (fun σ => actionConvergent act U k σ x) x _ hl)).trans (hThy _).symm)
    · have h0 := vectorGaussNorm_nonneg₂ (r := torsionPointRadius p k) x.1
      have h2 : ‖π (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k x)‖ ≤ |B| * (D * vectorGaussNorm (torsionPointRadius p k) x.1) :=
        ((hbd _).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (vectorGaussNorm_nonneg₂ _))).trans
          (mul_le_mul_of_nonneg_left (hD x x.2).2 (abs_nonneg B))
      have h3 : ‖Th (π x)‖ ≤ ‖LinearMap.toContinuousLinearMap Th‖ * (|B| * vectorGaussNorm (torsionPointRadius p k) x.1) :=
        ((LinearMap.toContinuousLinearMap Th).le_opNorm (π x)).trans (mul_le_mul_of_nonneg_left
          ((hbd x).trans (mul_le_mul_of_nonneg_right (le_abs_self B) h0)) (norm_nonneg _))
      refine (norm_sub_le (π (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS k x)) (Th (π x))).trans ?_
      linarith
  rw [hall, hThy]
  exact core v0 y0 hK' hvf hvl

end

end AbsoluteGrothendieck.DepthThreeToAllJets.JetCoordinates₂
