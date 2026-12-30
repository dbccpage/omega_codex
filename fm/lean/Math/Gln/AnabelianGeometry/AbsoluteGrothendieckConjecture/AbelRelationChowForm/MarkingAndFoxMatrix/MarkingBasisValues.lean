import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.MarkingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.MarkingAndFoxMatrix
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.DeterminantFactorization
  AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem detWeightEqAddCuspWeights_holds : DetWeightEqAddCuspWeights p := by
  intro hG hp R h N U UA Y H w cA x φ hH hU hdet _ hS ξ ⟨n, hn⟩ k H2 l hH2 hl hk
  obtain ⟨⟨E, hE, hEC, -⟩, hgrp, hpush, -⟩ := (hG.ev h).2.2 n ξ hn
  obtain ⟨⟨Rm, hR⟩, hPg, -⟩ := hG.pu.2 R h Y
  obtain ⟨huq, -, -, -, -, -, -, hlast⟩ := hG.sw hp
  have hT : Tor p fun i => ev p ξ (grp p (Y i)) := ⟨n, fun i => by
    change ev p ξ (grp p (Y i)) ^ _ = 1
    rw [hgrp, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ => by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]⟩
  have h1 := hlast (fun σ => ev p (fun i => ev p ξ (grp p (Y i))) (cA σ)) (k - w) l (H ⊓ H2) (hH.inter hH2) hl
    fun σ hσ => by
      have e1 := hk σ hσ.2
      have e2 : (U σ).det = Rm (UA σ).det := by
        rw [hU σ hσ.1, AlgHom.map_det]
        exact congrArg Matrix.det (Matrix.ext fun i j => (hR _).symm)
      rw [e2, hdet σ hσ.1, map_mul, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, ← MvPowerSeries.c_eq_algebraMap,
        ← hE, map_mul, hEC, hE, hR, hpush] at e1
      have e3 : cyclotomicCharPow p σ k = padicIntToComplexPadic p ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * cyclotomicCharPow p σ (k - w) := by
        change (rankOneBaseCp p).ι _ = (rankOneBaseCp p).ι _ * (rankOneBaseCp p).ι _
        rw [← map_mul, ← Units.val_mul, ← _root_.zpow_add, add_sub_cancel]
      rw [e3, mul_assoc, mul_assoc] at e1
      exact mul_left_cancel₀ ((inertiaCyclotomicChar p σ ^ w).isUnit.map (rankOneBaseCp p).ι).ne_zero e1
  have h2 := huq _ _ _ h1 (hS _ hT)
  rw [cuspWeightSum] at h2
  simp only [← hPg, hpush]
  push_cast at h2
  linear_combination h2

theorem genusZeroOpenSubgroupMarking_of_threeCusps (h3 : OpenSubgroupHasThreeCusps p) : GenusZeroOpenSubgroupMarking p := by
  intro X hg hn hNS V hV
  obtain ⟨g', m, α', β', y, hMS, hC, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n X.α X.β X.x X.hyp.1.2.2.1
    X.hyp.2.1 V hV ⟨0, by omega⟩
  obtain ⟨H1, h1, ρ1, hρ, hM1, hZ, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup p X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp V g' _
    α' β' y hV hMS hC
  refine ⟨g', _, α', β', y, H1, h1, ρ1, ?_, hMS, hC, hρ, hM1,
    hZ (cuspSupportOfNoStableClass_holds p X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp hNS)⟩
  have key : ∀ (g : ℕ) (α β : Fin g → X.F), g = 0 → MarkSys p α β X.x → 3 ≤ m + 1 := fun g α β h0 hM => by
    subst h0
    exact h3 X.F X.n α β X.x hM hn V g' _ α' β' y hV hMS hC
  exact key _ _ _ hg X.hyp.2.1

theorem freeProPBasisOfSubgroup_holds : FreeProPBasisOfSubgroup p := by
  intro F _ _ V R b hb P _ _ hP a
  obtain ⟨f, ⟨h1, h2⟩, h3⟩ := hb P hP a
  refine ⟨f.comp (⊤ : Subgroup V).subtype, ⟨h1.comp_continuous continuous_subtype_val, h2⟩, fun g hg => ?_⟩
  have := h3 (g.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom)
    ⟨hg.1.comp_continuous (continuous_id.subtype_mk _), hg.2⟩
  rw [← this]
  rfl
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.MarkingAndFoxMatrix
