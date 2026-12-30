import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.ThetaDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.PrimitiveRow

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn MvPowerSeries Filter Topology
open AbsoluteGrothendieck.OpenSubgroupModule.Sec (hasCyclotomicDeriv sc_l sc_q sc_l_mem sc_l_eq cyclotomicDeriv_inertia_orbit_eq_zero_atEveryPrime hasCyclotomicDeriv_map hasCyclotomicDeriv_congr sc_z0 sc_jet_eq)
open AbsoluteGrothendieck.OpenSubgroupModule.Sen (convergentVectors actionConvergent jetLinearMap jetL_bd jet_lim lin_vec act_vector_sub_sum)
open scoped MvPowerSeries.WithPiTopology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem map_theta_eq_of_hasCyclotomicDeriv_atEveryPrime (hp3 : 2 ≤ p) {V ι : Type} [AddCommGroup V] [Module ℂ_[p] V] [Fintype ι]
    (π : V →ₗ[ℂ_[p]] ι → ℂ_[p]) (A : padicInertiaSubgroup p → V → V) (Th : V →ₗ[ℂ_[p]] V) {K : Subgroup (padicInertiaSubgroup p)}
    (hK : IsOpen (K : Set (padicInertiaSubgroup p)))
    (hlin : ∀ (σ : padicInertiaSubgroup p) (κ : Type) [Fintype κ] (c : κ → ℂ_[p]) (v : V) (u : κ → V),
      A σ (v - ∑ t, c t • u t) = A σ v - ∑ t, (σ • c t) • A σ (u t))
    (hact : ∀ σ ∈ K, ∀ v, π v = 0 → π (A σ v) = 0) (S : Set V)
    (hS : ∀ u ∈ S, hasCyclotomicDeriv (fun σ => π (A σ u)) (π u) (π (Th u)))
    (hsp : ∀ x, ∃ s ∈ Submodule.span ℂ_[p] S, π x = π s ∧ π (Th x) = π (Th s)) (v w : V)
    (hv : hasCyclotomicDeriv (fun σ => π (A σ v)) (π v) (π w)) : π (Th v) = π w := by
  classical
  obtain ⟨κ, a, -, hsp', hli⟩ := exists_linearIndependent' ℂ_[p] (fun u : S => π u)
  haveI : Finite κ := hli.finite
  letI : Fintype κ := Fintype.ofFinite κ
  obtain ⟨u, hu⟩ : ∃ u : κ → V, u = fun t => (a t).1 := ⟨_, rfl⟩
  have huS : ∀ t, u t ∈ S := fun t => by rw [hu]; exact (a t).2
  have hli' : LinearIndependent ℂ_[p] fun t => π (u t) := by rw [hu]; exact hli
  have hspan : ∀ x, π x ∈ Submodule.span ℂ_[p] (Set.range fun t => π (u t)) := fun x => by
    obtain ⟨s, hs, e, -⟩ := hsp x
    have h1 := Submodule.mem_map_of_mem (f := π) hs
    rw [Submodule.map_span, Set.image_eq_range, ← hsp'] at h1
    rw [e, hu]
    exact h1
  obtain ⟨Linv, hLinv⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 hli'.fintypeLinearCombination_injective)
  have hL : ∀ c : κ → ℂ_[p], Linv (∑ t, c t • π (u t)) = c := fun c => by
    have := LinearMap.congr_fun hLinv c
    rwa [LinearMap.comp_apply, Fintype.linearCombination_apply] at this
  have core : ∀ v w, hasCyclotomicDeriv (fun σ => π (A σ v)) (π v) (π w) → π w = ∑ t, Linv (π v) t • π (Th (u t)) := by
    intro v w ⟨⟨K', hK', hvf⟩, l3⟩
    choose Hv hHv hfix using fun t => (hS _ (huS t)).1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hspan v)
    have hcL : Linv (π v) = c := by rw [← hc, hL]
    rw [hcL]
    have hA : ∀ σ ∈ K, π (A σ v) = ∑ t, (σ • c t) • π (A σ (u t)) := fun σ hs => by
      have h1 := hact σ hs (v - ∑ t, c t • u t) (by simp only [map_sub, map_sum, map_smul, hc, sub_self])
      rw [hlin, map_sub, map_sum, sub_eq_zero] at h1
      simpa only [map_smul] using h1
    have l2 : ∀ t, Tendsto (fun σ : padicInertiaSubgroup p => σ • c t) (sc_l p) (𝓝 (c t)) := fun t => by
      have := ((rankOneBaseCp p).orbit_cont (c t)).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have l4 := l3.sub (tendsto_finset_sum Finset.univ fun t _ => (l2 t).smul (hS _ (huS t)).2)
    obtain ⟨d, hd'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1
      (Submodule.sub_mem _ (hspan w) (Submodule.sum_mem _ fun t (_ : t ∈ Finset.univ) =>
        Submodule.smul_mem _ (c t) (hspan (Th (u t)))))
    rw [← hd'] at l4
    have l5 := (Linv.continuous_of_finiteDimensional.tendsto _).comp l4
    rw [hL] at l5
    have hd0 : ∀ t, d t = 0 := fun t => by
      refine cyclotomicDeriv_inertia_orbit_eq_zero_atEveryPrime hp3 (c := c t) ⟨⟨(⨅ t, Hv t) ⊓ (K ⊓ K'), ?_, fun σ hs h1 => ?_⟩, ?_⟩
      · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
        exact (isOpen_iInter_of_finite hHv).inter (hK.inter hK')
      · have h2 := hA σ hs.2.1
        have h3 : ∀ t, π (A σ (u t)) = π (u t) := fun t => hfix t σ (Subgroup.mem_iInf.1 hs.1 t) h1
        simp only [h3] at h2
        have h4 := congrArg Linv ((hvf σ hs.2.2 h1).symm.trans h2)
        rw [hL, hcL] at h4
        exact (congrFun h4 t).symm
      · refine ((continuous_apply t).tendsto _ |>.comp l5).congr' ?_
        filter_upwards [sc_l_mem hK] with σ hs
        have e : sc_q σ • (π (A σ v) - π v) - ∑ t, (σ • c t) • sc_q σ • (π (A σ (u t)) - π (u t)) =
            ∑ t, (sc_q σ * (σ • c t - c t)) • π (u t) := by
          rw [hA σ hs, ← hc, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          generalize σ • c t = x
          module
        simp only [Function.comp_apply, e, hL]
        rfl
    simp only [hd0, zero_smul, Finset.sum_const_zero] at hd'
    exact sub_eq_zero.1 hd'.symm
  obtain ⟨s, hs, e1, e2⟩ := hsp v
  rw [core v w hv, e1, e2]
  clear e1 e2
  induction hs using Submodule.span_induction with
  | mem y hy => exact core y _ (hS y hy)
  | zero => simp
  | add y y' _ _ ih ih' => simp only [map_add, ih, ih', Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | smul b y _ ih => simp only [map_smul, ih, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
