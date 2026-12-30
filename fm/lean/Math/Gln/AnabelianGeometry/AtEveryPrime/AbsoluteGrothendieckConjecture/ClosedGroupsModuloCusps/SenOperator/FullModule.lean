import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.FullModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Existence.WeightBases
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Existence.WeightOneOccurs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.OpenSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.OpenSubgroupPreimage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.MarkedModuleExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0
open AbsoluteGrothendieck.L0 (form chi GaussField₂ eps)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
variable {X : CtxAtEveryPrime p}

theorem exists_module_data_on_comap_atEveryPrime (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V.comap X.pr) (act : OpenInertiaAction p (d + 1 + e))
    (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (hV : IsOpen (V : Set X.F))
    (hb : IsFreeProPBasis p (V.comap X.pr) R b) (hP : Pair p X.ρ V act ab) (hH : openActionHodgeTateData p d e act c up) :
    (∃ D T lam, Up.L0.IsModAtEveryPrime X.P (V.comap X.pr) d e R b (fun y => ab (X.pr y)) D T lam) ∧
      Up.L0.Rad X.P.x ≤ V.comap X.pr ∧ ∀ y ∈ Up.L0.Rad X.P.x, ab (X.pr y) = 0 := by
  have h1 : Up.L0.Rad X.P.x ≤ V.comap X.pr := fun y hy => by
    rw [Subgroup.mem_comap, (X.pr_ker y).2 hy]; exact V.one_mem
  have h2 : ∀ y ∈ Up.L0.Rad X.P.x, ab (X.pr y) = 0 := fun y hy => by
    rw [(X.pr_ker y).2 hy]
    funext i
    have := (hP.2.2.1 i).2 1 V.one_mem 1 V.one_mem
    simpa using this
  exact ⟨((b0_upEx_atEveryPrime p).2.2.2 X.P).2.1 _ d e R b act _ c up (hV.preimage X.pr_cont) hb h1 h2
    (pair_comp_proj_atEveryPrime (fun _ => Subgroup.mem_comap) hP) hH, h1, h2⟩

theorem exists_isFreeProPBasis_of_isOpen₂_atEveryPrime (W : Subgroup X.P.F) (hW : IsOpen (W : Set X.P.F)) : ∃ (R : ℕ) (b : Fin R → W), IsFreeProPBasis p W R b := by
  obtain ⟨g', m, α', β', y, hMS, -, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.P.F X.P.g X.P.n X.P.α X.P.β X.P.x
    X.P.hyp.1.2.2.1 X.P.hyp.2.1 W hW ⟨0, X.P.hyp.2.1.1⟩
  exact ⟨_, _, WeightOneOccurrence.free_of_top W _ _ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.iso0_free p hMS)⟩

theorem exists_surjective_full_coordinates_atEveryPrime (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) {R : ℕ} {b : Fin R → V.comap X.pr}
    (hb : IsFreeProPBasis p (V.comap X.pr) R b) :
    (∀ φ, isContinuousHomToCp p V φ → (∀ r, φ ⟨X.pr (b r), (b r).2⟩ = 0) → φ = 0) ∧
    ∃ (h : ℕ) (ab : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun y => ab y i) ∧ (∀ x, ∃ v ∈ V, ab v = x) ∧
      Full p X.ρ V ab := by
  have hW : ∀ y, y ∈ V.comap X.pr ↔ X.pr y ∈ V := fun _ => Subgroup.mem_comap
  have hWo : IsOpen (V.comap X.pr : Set X.P.F) := hV.preimage X.pr_cont
  have hex : ∀ φ, isContinuousHomToCp p V φ → ∀ y : V.comap X.pr, φ ⟨X.pr y, y.2⟩ =
      ∑ r, φ ⟨X.pr (b r), (b r).2⟩ * (rankOneBaseCp p).ι (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.padicAbelianization hb y r) := fun φ hφ y =>
    cl_expand p X.P.hyp.1.2.2.1 hWo hb _ (isHom_comp_pr_preimage_atEveryPrime hW hφ) y
  refine ⟨fun φ hφ h0 => funext fun v => ?_, ?_⟩
  · obtain ⟨y, hy, e⟩ := exists_mem_preimage_subgroup_proj_eq_atEveryPrime hW v.2
    have := hex φ hφ ⟨y, hy⟩
    simp only [h0, zero_mul, Finset.sum_const_zero, e] at this
    exact this
  let b' : Fin R → V := fun r => ⟨X.pr (b r), (b r).2⟩
  obtain ⟨h, κ, hκ, hker⟩ := cl_lat p (cl_A p X.ρ b') (cl_A_sat p X.ρ b')
  have hk : ∀ y : V.comap X.pr, cl_ab p hb κ y = 0 ↔ ∀ φ ∈ HomsOfWeight₂ p X.ρ V 1, φ ⟨X.pr y, y.2⟩ = 0 := fun y => by
    rw [cl_ab_V p hb κ y, hker]
    refine forall₂_congr fun φ hφ => ?_
    obtain ⟨_, -, -, hφ, -⟩ := hφ
    rw [hex φ hφ y]
  let s := Function.surjInv X.pr_surjective₅
  have hs : ∀ v, X.pr (s v) = v := Function.surjInv_eq X.pr_surjective₅
  have he : ∀ y ∈ V.comap X.pr, cl_ab p hb κ y = cl_ab p hb κ (s (X.pr y)) := fun y hy => by
    have hy' : s (X.pr y) ∈ V.comap X.pr := (hW _).2 (by rw [hs]; exact hy)
    have hm := mul_mem hy' (inv_mem hy)
    have h0 := (hk ⟨_, hm⟩).2 fun φ hφ => by
      obtain ⟨_, -, -, hφ, -⟩ := hφ
      refine Eq.trans (congrArg φ (Subtype.ext ?_)) (cl_hom_one p hφ)
      simp [hs]
    funext i
    have h1 := (cl_ab_hom p hb κ i).2 _ hm y hy
    simp only [inv_mul_cancel_right] at h1
    rw [h1, show cl_ab p hb κ (s (X.pr y) * y⁻¹) = 0 from h0, Pi.zero_apply, zero_add]
  refine ⟨h, fun v => cl_ab p hb κ (s v), fun i => isHom_of_isHom_preimage₂_atEveryPrime hW hWo (fun y hy => congrFun (he y hy) i)
    (cl_ab_hom p hb κ i), fun x => ?_, fun v => ?_⟩
  · obtain ⟨a', rfl⟩ := hκ x
    obtain ⟨y, rfl⟩ := cl_ab_onto p hWo hb a'
    exact ⟨X.pr y, y.2, (he y y.2).symm.trans (cl_ab_V p hb κ y)⟩
  · have := hk ⟨s v, (hW _).2 (by rw [hs]; exact v.2)⟩
    simp only [hs] at this
    exact this

theorem exists_isFull_module_of_isOpen_atEveryPrime (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ M : ModAtEveryPrime X, M.V = V ∧ M.IsFull := by
  obtain ⟨R, b, hb⟩ := exists_isFreeProPBasis_of_isOpen₂_atEveryPrime (V.comap X.pr) (hV.preimage X.pr_cont)
  obtain ⟨h0, h, ab, hab, hon, hF⟩ := exists_surjective_full_coordinates_atEveryPrime V hV hb
  obtain ⟨⟨hp, -, -, -, hAct, hG1⟩, -⟩ := X.hyp
  obtain ⟨act, hP, hsp⟩ := ClosedSurfaceGroupGalois.Ey.exists_action_of_full_atEveryPrime X.ρ hp WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime hAct hG1 X.w01 hV
    (b := fun r => ⟨X.pr (b r), (b r).2⟩) h0 hab hon hF
  obtain ⟨d, e, hh, c, up, hHT⟩ := (show hodgeTateDataOfFullPairAtEveryPrime p from @AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction.exists_hodgeTateData_of_full_pair_atEveryPrime p _) (WeightLinearAlgebra.stableSubspaceWeightBasis_holds p) WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime hp
    X.H0 X.F X.ρ hAct V hV h act ab hP hF hsp (ClosedSurfaceGroupGalois.Ey.exists_ne_zero_mem_Hw_one_atEveryPrime (ClosedSurfaceGroupGalois.CycleJets.open_subgroup_closed_surface_group_atEveryPrime p) X.toBaseAtEveryPrime V hV)
  subst hh
  obtain ⟨⟨D, T, lam, hM⟩, hc⟩ := exists_module_data_on_comap_atEveryPrime V d e R b act ab c up hV hb hP hHT
  exact ⟨⟨V, ⟨V.comap X.pr, d, e, R, b, _, D, T, lam, hM, hc⟩, ab, fun _ => Subgroup.mem_comap, fun _ _ => rfl⟩, rfl, hF⟩

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
