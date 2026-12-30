import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.JetFunctionals.GroupLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.JetFunctionals.IteratedDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.JetFunctionals.DivisibilitySubgroup
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
  MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem jetFunctionals_spanned_by_weight_vectors : relationFunctionalsWeightSpanned p := by
  intro X hJ M ζ hζ j
  classical
  obtain ⟨n, hn⟩ := constantCoeff_translate_groupElem_sub_one hζ
  have hab := M.pair.2.2.1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (JetFunctionals.isOpen_divisibilitySubgroup p M.V_open M.ab hab n) (JetFunctionals.powDivisibleSubgroup p M.V M.ab hab n).one_mem
  have hNV : ∀ v ∈ N.toSubgroup, v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ n ∣ M.ab v i := fun v hv => hN hv
  obtain ⟨H, hHo, hH0, hsp⟩ := hJ N.toSubgroup N.isOpen' N.isNormal' (j + 1)
  refine ⟨H ⊓ M.act.G, hHo.inter M.act.G_open, inf_le_right, fun l hl => ?_⟩
  have hs := hsp (fun y : X.F => if y ∈ M.V then translatedJetFunctional hζ l (M.D (surfaceGroupLiftSection p X y)) else 0)
    ⟨continuous_translatedJetFunctional_extend_zero hζ hl, fun L hL hLj y => by
      by_cases hy : y ∈ M.V
      · have key := iteratedDiff_twistedCocycle_eq_ite N.toSubgroup j (fun m P => (m : ℕ∞) ≤ (iwasawaShiftRingHom hζ P).order)
          (fun P v => P * (th p (M.ab v) - 1)) (fun P z => translatedJetFunctional hζ l (P • M.D (surfaceGroupLiftSection p X (z * y))))
          (fun P v => translatedJetFunctional hζ l (P • M.D (surfaceGroupLiftSection p X v)))
          (fun m P hP v hv => by
            rw [map_mul]
            refine le_trans ?_ le_order_mul
            push_cast
            exact add_le_add hP (one_le_order_iff_constCoeff_eq_zero.2 (hn _ (hNV v hv).2)))
          (fun P v hv z hz => by
            rw [mul_assoc]
            exact translatedJetFunctional_deriv_lift_cocycle hζ hl (hNV v hv).1 (M.V.mul_mem (hNV z hz).1 hy) P)
          (fun m P hP hm z => translatedJetFunctional_smul_eq_zero_of_le_order hζ hl hP hm _) (fun m P hP hm z => translatedJetFunctional_smul_eq_zero_of_le_order hζ hl hP hm _)
          L hL 0 1 0 (by simp) (by omega)
        rw [ite_self] at key
        refine (iteratedDiff_congr_of_eqOn_subgroup N.toSubgroup L hL _ _ fun z hz => ?_).trans key
        rw [one_smul, zero_add]
        exact if_pos (M.V.mul_mem (hNV z hz).1 hy)
      · refine (iteratedDiff_congr_of_eqOn_subgroup N.toSubgroup L hL _ _ fun z hz => if_neg fun e => hy ?_).trans
          (iteratedDiff_zero_fun (A := ℂ_[p]) L)
        simpa using M.V.mul_mem (M.V.inv_mem (hNV z hz).1) e⟩
  let r : (X.F → ℂ_[p]) →ₗ[ℂ_[p]] (M.V → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : M.V → X.F)
  have e : (fun y : M.V => l fun r => AbsoluteGrothendieck.L0.shift p ζ (zA p (M.D (surfaceGroupLiftSection p X (y : X.F)) r))) =
      r (fun y : X.F => if y ∈ M.V then translatedJetFunctional hζ l (M.D (surfaceGroupLiftSection p X y)) else 0) := by
    funext y
    exact (if_pos y.2).symm
  rw [e]
  refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span r hs)
  rintro _ ⟨f, ⟨-, k, hk⟩, rfl⟩
  unfold WeightFunctionSpan
  refine Submodule.subset_span ⟨k, Set.mem_univ k, fun σ hσ y => ?_⟩
  have hσ0 : σ ∈ X.H0 := M.pair.1 hσ.2
  have hy : X.ρ ⟨σ, hσ0⟩ (y : X.F) ∈ M.V := (M.pair.2.1 ⟨σ, hσ0⟩ hσ.2 y).2 y.2
  have ea : acW p X.ρ M.V σ y = ⟨X.ρ ⟨σ, hσ0⟩ y, hy⟩ := by
    rw [acW, dif_pos ⟨hσ0, hy⟩]
  simp only [r, LinearMap.funLeft_apply, ea]
  exact hk ⟨σ, hσ0⟩ hσ.1 y

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA
