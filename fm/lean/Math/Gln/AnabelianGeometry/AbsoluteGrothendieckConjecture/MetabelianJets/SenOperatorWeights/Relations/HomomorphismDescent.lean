import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.LatticeRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem complexHom_eq_zero_of_forall_padicHom_eq_zero (X : SurfaceGroupLiftData p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {φ : V → ℂ_[p]}
    (hφ : isContinuousHomToCp p V φ) (v : V) (hv : ∀ l, IsHom p V l → l v = 0) : φ v = 0 := by
  classical
  obtain ⟨γ, a, b, hS, -⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p X.hyp.2.2.1 _ _ X.lift.2.2.2.2.1 V hV
  obtain ⟨π, hπ, he, -⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_dual_homs p (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_surf p hS)
  have hzc : Continuous (GaussFieldAbelConverse.zc p) :=
    (AddMonoidHomClass.isometry_of_norm (GaussFieldAbelConverse.zc p) (fun a : ℤ_[p] => padicComplex_norm_algebraMap (a : ℚ_[p]))).continuous
  have hg : ∀ j, φ (Sum.elim a b j) - ∑ i, φ (Sum.elim a b i) * GaussFieldAbelConverse.zc p (π i (Sum.elim a b j : V)) = 0 := by
    intro j
    simp only [he, apply_ite (GaussFieldAbelConverse.zc p), map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_self]
  have h0 := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_zero_of_surf (p := p) V hV a b hS
    (fun y : V => φ y - ∑ i, φ (Sum.elim a b i) * GaussFieldAbelConverse.zc p (π i y))
    ⟨hφ.1.sub (continuous_finset_sum _ fun i _ => continuous_const.mul (hzc.comp (hπ i).1.domRestrict)),
      fun u w => by
        have e : ∀ i, π i ((u * w : V) : X.F) = π i u + π i w := fun i => (hπ i).2 _ u.2 _ w.2
        simp only [hφ.2, e, map_add, mul_add, Finset.sum_add_distrib]
        ring⟩
    (fun i => hg (Sum.inl i)) (fun i => hg (Sum.inr i))
  have h1 := congrFun h0 v
  simpa [hv _ (hπ _)] using h1

theorem complexHom_eq_zero_of_ker_pr_of_padicHom_pr_eq_zero (X : SurfaceGroupLiftData p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {φ : V.comap X.pr → ℂ_[p]}
    (hφ : isContinuousHomToCp p (V.comap X.pr) φ) (hk : ∀ y : V.comap X.pr, X.pr y = 1 → φ y = 0)
    (y : V.comap X.pr) (hy : ∀ l, IsHom p V l → l (X.pr y) = 0) : φ y = 0 := by
  let π : V.comap X.pr → V := fun z => ⟨X.pr z, z.2⟩
  have hc : Continuous π := (X.lift.2.2.1.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective π := fun v => by
    obtain ⟨z, hz⟩ := X.lift.2.2.2.1 (v : X.F)
    exact ⟨⟨z, by rw [Subgroup.mem_comap, hz]; exact v.2⟩, Subtype.ext hz⟩
  have : CompactSpace (V.comap X.pr) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ (isOpen_comap_pr X hV)).isCompact
  have hq : Topology.IsQuotientMap π := (hc.isClosedMap).isQuotientMap hc hs
  have hwd : ∀ z z', π z = π z' → φ z = φ z' := fun z z' e => by
    have e1 : X.pr z = X.pr z' := congrArg Subtype.val e
    have e2 := hφ.2 (z * z'⁻¹) z'
    rw [inv_mul_cancel_right, hk (z * z'⁻¹) (by simp [e1]), zero_add] at e2
    exact e2
  choose s hs' using hs
  have hf : ∀ z, φ (s (π z)) = φ z := fun z => hwd _ _ (hs' _)
  have hH : isContinuousHomToCp p V fun v => φ (s v) := by
    refine ⟨hq.continuous_iff.mpr ?_, fun u v => ?_⟩
    · have : (fun v => φ (s v)) ∘ π = φ := funext hf
      rw [this]
      exact hφ.1
    · rw [← hφ.2]
      refine hwd _ _ ?_
      rw [hs']
      refine Subtype.ext ?_
      have e1 : X.pr (s u) = u := congrArg Subtype.val (hs' u)
      have e2 : X.pr (s v) = v := congrArg Subtype.val (hs' v)
      show (u : X.F) * v = X.pr ((s u : X.Ph) * s v)
      rw [map_mul, e1, e2]
  rw [← hf y]
  exact complexHom_eq_zero_of_forall_padicHom_eq_zero X hV hH (π y) hy

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
