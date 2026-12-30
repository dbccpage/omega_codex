import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.JetLemmaLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem jet_lemma_limit (hp3 : 2 ≤ p) (k : ℕ) {ι : Type} [Fintype ι]
    (π : convergentVectors p h R (torsionPointRadius p k) →ₗ[ℂ_[p]] ι → ℂ_[p]) {B : ℝ}
    (hbd : ∀ v, ‖π v‖ ≤ B * vectorGaussNorm (torsionPointRadius p k) v.1) {K : Subgroup (padicInertiaSubgroup p)}
    (hK : IsOpen (K : Set (padicInertiaSubgroup p))) (hact : ∀ σ ∈ K, ∀ v, π v = 0 → π (actionConvergent act U k σ v) = 0)
    {κ : Type} [Fintype κ] (u g : κ → convergentVectors p h R (torsionPointRadius p k))
    (hd : ∀ t, hasSenDerivativeAtRadius p act (torsionPointRadius p k) act.G U (u t) (g t)) (Linv : (ι → ℂ_[p]) →ₗ[ℂ_[p]] κ → ℂ_[p])
    (hL : ∀ c : κ → ℂ_[p], Linv (∑ t, c t • π (u t)) = c)
    (hspan : ∀ x, π x ∈ Submodule.span ℂ_[p] (Set.range fun t => π (u t)))
    (v y : convergentVectors p h R (torsionPointRadius p k)) {K' : Subgroup (padicInertiaSubgroup p)} (hK' : IsOpen (K' : Set (padicInertiaSubgroup p)))
    (hvf : ∀ σ ∈ K', inertiaCyclotomicCharVal p σ = 1 → π (actionConvergent act U k σ v) = π v)
    (hvl : Tendsto (fun σ => ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ • (π (actionConvergent act U k σ v) - π v))
      (𝓝[{σ | σ ∈ K' ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 (π y))) :
    π y = ∑ t, Linv (π v) t • π (g t) := by
  have hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p :=
    AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen_atEveryPrime hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_two_le_atEveryPrime p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3)
  choose Hv hHv hHG hfix hlim using fun t => (hd t).2.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hspan v)
  have hcL : Linv (π v) = c := by rw [← hc, hL]
  rw [hcL]
  set A := actionConvergent act U k with hAdef
  have hz : π (v - ∑ t, c t • u t) = 0 := by simp only [map_sub, map_sum, map_smul, hc, sub_self]
  have hA : ∀ σ ∈ K, π (A σ v) = ∑ t, (σ • c t) • π (A σ (u t)) := fun σ hs => by
    have e : A σ (v - ∑ t, c t • u t) = A σ v - ∑ t, (σ • c t) • A σ (u t) := Subtype.ext (by
      simp only [hAdef, actionConvergent, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
      exact act_vector_sub_sum σ c _ _)
    have h1 : π (A σ (v - ∑ t, c t • u t)) = 0 := hact σ hs _ hz
    rw [e, map_sub, map_sum, sub_eq_zero] at h1
    simpa only [map_smul] using h1
  set Hc : Subgroup (padicInertiaSubgroup p) := (⨅ t, Hv t) ⊓ (K ⊓ K') with hHc
  have hHo : IsOpen (Hc : Set (padicInertiaSubgroup p)) := by
    rw [hHc, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (isOpen_iInter_of_finite hHv).inter (hK.inter hK')
  set S : Set (padicInertiaSubgroup p) := {σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1} with hSdef
  set q : padicInertiaSubgroup p → ℂ_[p] := fun σ => ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ with hq
  have l1 : ∀ t, Tendsto (fun σ => q σ • (π (A σ (u t)) - π (u t))) (𝓝[S] 1) (𝓝 (π (g t))) := fun t =>
    jet_lim π hbd q (fun σ => A σ (u t)) (u t) (g t) ((hlim t).mono_left
      (nhdsWithin_mono _ fun σ hs => ⟨Subgroup.mem_iInf.1 hs.1.1 t, hs.2⟩))
  have l2 : ∀ t, Tendsto (fun σ : padicInertiaSubgroup p => σ • c t) (𝓝[S] 1) (𝓝 (c t)) := fun t => by
    have := ((rankOneBaseCp p).orbit_cont (c t)).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have l3 : Tendsto (fun σ => q σ • (π (A σ v) - π v)) (𝓝[S] 1) (𝓝 (π y)) :=
    hvl.mono_left (nhdsWithin_mono _ fun σ hs => ⟨hs.1.2.2, hs.2⟩)
  have l4 := l3.sub (tendsto_finset_sum Finset.univ fun t _ => (l2 t).smul (l1 t))
  obtain ⟨d, hd'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1
    (Submodule.sub_mem _ (hspan y) (Submodule.sum_mem _ fun t (_ : t ∈ Finset.univ) =>
      Submodule.smul_mem _ (c t) (hspan (g t))))
  rw [← hd'] at l4
  have l5 := (Linv.continuous_of_finiteDimensional.tendsto _).comp l4
  rw [hL] at l5
  have hd0 : ∀ t, d t = 0 := fun t => by
    refine hD0 Hc (c t) (d t) hHo (fun σ hs h1 => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 ?_)
    · have h2 := hA σ hs.2.1
      have h3 : ∀ t, A σ (u t) = u t := fun t => Subtype.ext (hfix t σ (Subgroup.mem_iInf.1 hs.1 t) h1)
      simp only [h3] at h2
      have h4 := congrArg Linv ((hvf σ hs.2.2 h1).symm.trans h2)
      rw [hL, hcL] at h4
      exact (congrFun h4 t).symm
    · refine ((continuous_apply t).tendsto _ |>.comp l5).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hs
      have e : q σ • (π (A σ v) - π v) - ∑ t, (σ • c t) • q σ • (π (A σ (u t)) - π (u t)) =
          ∑ t, (q σ * (σ • c t - c t)) • π (u t) := by
        rw [hA σ hs.1.2.1, ← hc, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        generalize σ • c t = x
        module
      simp only [Function.comp_apply, e, hL]
      rfl
  simp only [hd0, zero_smul, Finset.sum_const_zero] at hd'
  exact sub_eq_zero.1 hd'.symm

end

end AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
