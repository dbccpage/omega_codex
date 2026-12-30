import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.WeightFunctions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem crossedMap_coeff_mem_WS_atEveryPrime {B : BaseAtEveryPrime p} (c : CapAtEveryPrime p B) (hHT : AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ) (V : Subgroup c.F) (hV : V.Normal)
    (hVo : IsOpen (V : Set c.F)) (hN : Up.L0.Rad c.x ≤ V) (ω : V →* (padicIntMvPowerSeries p h)ˣ)
    (hω : ∀ v, constantCoeff (ω v : padicIntMvPowerSeries p h) = 1) (hωN : ∀ v : V, (v : c.F) ∈ Up.L0.Rad c.x → ω v = 1) (j : ℕ) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ B.H0 ∧
      ∀ f, isCrossedMap V (Up.L0.Rad c.x) ω f → ∀ J : Fin h →₀ ℕ, multiIndexTotalDegree J < j →
        (fun y => GaussFieldAbelConverse.zc p (coeff J (f y))) ∈ WeightFunctionSpan p (actionExtendById c.ρ) H Set.univ := by
  have : (Up.L0.Rad c.x).Normal := Subgroup.is_normal_topologicalClosure _
  have hq : Topology.IsQuotientMap c.pr := c.pr_cont.isClosedMap.isQuotientMap c.pr_cont c.pr_surjective₅
  have hVb : IsOpen ((V.map c.pr : Subgroup B.F) : Set B.F) := by
    rw [← hq.isOpen_preimage, ← Subgroup.coe_comap,
      Subgroup.comap_map_eq_self fun y hy => hN ((c.pr_ker y).1 hy)]
    exact hVo
  obtain ⟨H, hHo, hH0, hH⟩ := hHT (V.map c.pr) (hV.map _ c.pr_surjective₅) hVb j
  refine ⟨H, hHo, hH0, fun f hf J hJ => ?_⟩
  let g : B.F → ℂ_[p] := fun z => GaussFieldAbelConverse.zc p (coeff J (f (Function.surjInv c.pr_surjective₅ z)))
  have hg : ∀ y, g (c.pr y) = GaussFieldAbelConverse.zc p (coeff J (f y)) := by
    intro y
    have hr : y⁻¹ * Function.surjInv c.pr_surjective₅ (c.pr y) ∈ Up.L0.Rad c.x := by
      rw [← c.pr_ker, map_mul, map_inv, Function.surjInv_eq c.pr_surjective₅, inv_mul_cancel]
    have := crossed_map_mul_right_of_mem hN hωN hf y hr
    rw [mul_inv_cancel_left] at this
    show GaussFieldAbelConverse.zc p (coeff J (f _)) = _
    rw [this]
  have hd : ∀ (v : V) (y : c.F), g (c.pr v * c.pr y) - g (c.pr v) = GaussFieldAbelConverse.zc p (coeff J (ω v * f y)) := by
    intro v y
    rw [← map_mul, hg, hg, hf.2.1, ← map_sub, ← map_sub, add_sub_cancel_left]
  have hJet : IsJetFunctional p (V.map c.pr) j g := by
    refine ⟨hq.continuous_iff.2 ?_, ?_, ?_, fun l hl hlj y => ?_⟩
    · have : g ∘ c.pr = fun y => GaussFieldAbelConverse.zc p (coeff J (f y)) := funext hg
      rw [this]
      exact continuous_zc.comp ((WithPiTopology.continuous_coeff ℤ_[p] J).comp hf.1)
    · rw [← map_one c.pr, hg, hf.2.2 1 (one_mem _), map_zero, map_zero]
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ y
      obtain ⟨y, rfl⟩ := c.pr_surjective₅ y
      have e1 := hd (⟨w, hw⟩ * (⟨u, hu⟩ * ⟨v, hv⟩)) y
      have e2 := hd (⟨w, hw⟩ * (⟨v, hv⟩ * ⟨u, hu⟩)) y
      simp only [Subgroup.coe_mul, map_mul c.pr, map_mul ω] at e1 e2
      rw [e1, e2, mul_comm (ω ⟨u, hu⟩)]
    · obtain ⟨y, rfl⟩ := c.pr_surjective₅ y
      exact dif_eq_zero_of_degree_lt V c.pr ω hω J l hl _ (f y) 0 (by simp) (fun v => hd v y) (by omega)
  have h1 : g ∈ WeightFunctionSpan p (actionExtendById B.ρ) H Set.univ := by
    refine Submodule.span_mono ?_ (hH g hJet)
    rintro f' ⟨-, k, hk⟩
    exact ⟨k, trivial, fun σ hσ y => by rw [actionExtendById_of_mem _ (hH0 hσ)]; exact hk ⟨σ, hH0 hσ⟩ hσ y⟩
  have h2 := comp_mem_WS_of_equivariant (actionExtendById c.ρ) (actionExtendById B.ρ) H c.pr
    (fun σ hσ y => by rw [actionExtendById_of_mem _ (hH0 hσ), actionExtendById_of_mem _ (hH0 hσ), c.pr_eq]) h1
  simpa only [hg] using h2

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
