import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.ModuleAlgebraicPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.HodgeTateData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.CommonKernelPairExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.CommonKernelStability
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RestrictionToInertia
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.AlgebraicStableLattices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.DepthZeroSteps.QuotientLatticePoint

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ex

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_module_algebraic_point_common_kernel_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {S : Set (X.F → ℂ_[p])} (hS : S ⊆ CrossedProductTowers.WeightOneHomomorphismsAtEveryPrime A V) {w0 : X.F → ℂ_[p]} (hw0 : w0 ∈ S)
    (hnz : ∃ v ∈ V, w0 v ≠ 0) :
    ∃ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.V = V ∧ z.Alg A ∧ ∀ v ∈ V, M.ab v = 0 ↔ ∀ w ∈ S, w v = 0 := by
  obtain ⟨M0, rfl, -⟩ := (hEx.2.2.2 X).1 V hV
  have hb := M0.ex.2.1
  obtain ⟨U, hUo, hU⟩ := exists_open_stabilizing_common_kernel_atEveryPrime hV hb hS hw0
  let Φ : Set (M0.V → ℂ_[p]) := (fun (w : X.F → ℂ_[p]) (v : M0.V) => w v) '' S
  have hΦ0 : ∀ v : M0.V, (∀ φ ∈ Φ, φ v = 0) ↔ ∀ w ∈ S, w v = 0 := fun v =>
    ⟨fun h w hw => h _ ⟨w, hw, rfl⟩, by rintro h _ ⟨w, hw, rfl⟩; exact h w hw⟩
  have hΦh : ∀ φ ∈ Φ, isContinuousHomToCp p M0.V φ := by rintro _ ⟨w, hw, rfl⟩; exact isHom_of_mem_weightOneHoms_atEveryPrime (hS hw)
  have hΦw : Φ ⊆ HomsOfWeight₂ p X.ρ M0.V 1 := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨W, hWo, hW⟩ := (hS hw).2.2
    exact mem_Hw_of_eigenConditionOn_atEveryPrime A hWo (isHom_of_mem_weightOneHoms_atEveryPrime (hS hw)) fun σ hσ u =>
      ⟨(hW σ hσ u u.2).1, by rw [zpow_one]; exact (hW σ hσ u u.2).2⟩
  obtain ⟨h, act, ab, hP, hK, hsp⟩ := exists_pair_common_kernel_atEveryPrime p X.ρ X.hyp.1 X.w01 M0.V hV M0.R M0.b hb hΦh (inertiaPartOfInf₂AtEveryPrime A U)
    (inertiaPartOfInf₂_open_atEveryPrime A hUo) (by
      intro σ hσ v hm h0
      have hσ' := Subgroup.mem_inf.1 hσ
      have hr : A.ρ1 ⟨_, hσ'.2⟩ = X.ρ σ := A.res σ ⟨_, hσ'.2⟩ rfl
      have h1 := (hU ⟨_, hσ'.2⟩ hσ'.1 v v.2).2 ((hΦ0 v).1 h0)
      rw [hr] at h1
      exact (hΦ0 ⟨_, hm⟩).2 h1)
  obtain ⟨d, e, hh, c, up, hHT⟩ := exists_hodgeTate_data_of_pair_atEveryPrime (WeightLinearAlgebra.stableSubspaceWeightBasis_holds p) WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime X.hyp.1.1 X.ρ X.hyp.1.2.2.2.2.1 hV hP
    hΦw hK hsp (by
      obtain ⟨v, hv, h0⟩ := hnz
      exact ⟨_, ⟨w0, hw0, rfl⟩, fun h1 => h0 (congrFun h1 ⟨v, hv⟩)⟩)
  subst hh
  obtain ⟨D, T, hM⟩ := (hEx.2.2.2 X).2.1 M0.V d e M0.R M0.b act ab c up hV hb hP hHT
  let M : ModAtEveryPrime X := ⟨M0.V, d, e, M0.R, M0.b, ab, D, T, hM⟩
  have hker : ∀ v ∈ M0.V, M.ab v = 0 ↔ ∀ w ∈ S, w v = 0 := fun v hv => (hK ⟨v, hv⟩).trans (hΦ0 ⟨v, hv⟩)
  obtain ⟨z, hz⟩ := W80.Mult.exists_point_isAlgebraicFormOnOpen₂_atEveryPrime hEx A M hUo fun u hu v hv h0 =>
    (hker _ (hU u hu v hv).1).2 ((hU u hu v hv).2 ((hker v hv).1 h0))
  obtain ⟨U2, a1, a2, a3⟩ := W72.Sex.exists_common_open_form_equivariant₂_atEveryPrime (A := A) hUo z.c fun l => by
    obtain ⟨W, b1, -, b2⟩ := hz l
    exact ⟨W ⊓ U, b1.inter hUo, inf_le_right, fun u hu => b2 u hu.1⟩
  exact ⟨M, z, rfl, ⟨U2, a1, fun u hu v hv => ⟨(hU u (a2 hu) v hv).1, a3 u hu v hv⟩⟩, hker⟩

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
