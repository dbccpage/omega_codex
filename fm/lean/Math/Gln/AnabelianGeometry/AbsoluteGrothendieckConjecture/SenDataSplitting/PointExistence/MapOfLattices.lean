import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightOneDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.AbelianizationFactoring
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.CommonKernel

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem map_of_lattices_holds : Pi_Cut p := by
  intro hD X M M' hle hF
  obtain ⟨cc, hw, -, -, hinj⟩ := hD X M
  obtain ⟨-, -, act, -, -, -, hP, -⟩ := M.ex
  obtain ⟨hV', -, act', -, -, -, hP', -⟩ := M'.ex
  have hker : ∀ v : M'.V, M'.ab (v : X.F) = 0 → M.ab (v : X.F) = 0 := by
    intro v hv
    refine hinj _ fun j => ?_
    have hwj := hw j
    rw [Mod.FormHasWeight, HomsOfWeight₂, Set.mem_setOf_eq] at hwj
    obtain ⟨H, hHo, hH0, ⟨hc, hadd⟩, hE⟩ := hwj
    refine (hF v).1 hv (fun u : M'.V => form (cc j) (M.ab u)) ?_
    rw [HomsOfWeight₂, Set.mem_setOf_eq]
    refine ⟨H, hHo, hH0, ⟨?_, fun u w => hadd ⟨u, hle u.2⟩ ⟨w, hle w.2⟩⟩,
      fun σ hσ u hu => hE σ hσ ⟨u, hle u.2⟩ (hle hu)⟩
    have hin : Continuous fun u : M'.V => (⟨(u : X.F), hle u.2⟩ : M.V) :=
      continuous_subtype_val.subtype_mk _
    refine (hc.comp hin).congr fun u => ?_
    rfl
  have hφ : ∀ i : Fin M.h, isContinuousHomToCp p M'.V fun v : M'.V => (rankOneBaseCp p).ι (M.ab (v : X.F) i) := by
    intro i
    refine ⟨?_, fun u w => ?_⟩
    · exact (AbsoluteGrothendieck.MultivariableSenOperator.Inst.continuous_algebraMap_padic_padicComplex₂.comp continuous_subtype_val).comp
        (((hP.2.2.1 i).1.mono hle).comp_continuous continuous_subtype_val fun v => v.2)
    · have h := (hP.2.2.1 i).2 u (hle u.2) w (hle w.2)
      simp only at h
      show (rankOneBaseCp p).ι (M.ab ((u : X.F) * w) i) = _
      rw [h, map_add]
  choose l hl using fun i => AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction.ht_factor hV' hP'.2.2.1 hP'.2.2.2.1 (hφ i) fun v hv => by
    simp only [hker v hv, Pi.zero_apply, map_zero]
  choose s hs hsab using fun k : Fin M'.h => hP'.2.2.2.1 (Pi.single k 1)
  have hlk : ∀ i k, (rankOneBaseCp p).ι (M.ab (s k) i) = l i k := fun i k => by
    rw [hl i ⟨s k, hs k⟩, Finset.sum_eq_single k
      (fun k' _ hk' => by simp [hsab k, Pi.single_eq_of_ne hk']) (by simp)]
    simp [hsab k]
  let A : Matrix (Fin M.h) (Fin M'.h) ℤ_[p] := fun i k => M.ab (s k) i
  refine ⟨Matrix.mulVecLin A, fun v hv => ?_⟩
  rw [Matrix.mulVecLin_apply]
  funext i
  refine sub_eq_zero.mp (AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_iota_inj p ?_)
  rw [map_sub, sub_eq_zero, hl i ⟨v, hv⟩]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, A, hlk]

end
end AbsoluteGrothendieck.W71.Ex
