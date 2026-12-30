import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.CommutatorClass.IndependentCommutator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.CommutatorClass.CongruenceSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelationStatements

open scoped MvPowerSeries.WithPiTopology

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.I
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W72 AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X)

theorem cocycle_eq_zero_of_mem_modPowerKernels_atEveryPrime (hI : ClassHypotheses₂AtEveryPrime p) (ξ : M.V → MvPowerSeries (Fin M.h) ℤ_[p]) (hc : Continuous ξ)
    (hξ : ∀ v w, ξ (v * w) = ξ v + characterSeries (M.ab v) * ξ w) (y : M.V)
    (hy : ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → y.1 ∈ W ∧ ∀ l, IsHom p W l → l y = 0) : ξ y = 0 := by
  classical
  refine eq_of_forall_sub_mem_maximalIdeal_pow p fun k => ?_
  have hW : M.IsModPowerKernel k (abCongruenceSubgroupAtEveryPrime M k) := fun v => Iff.rfl
  obtain ⟨M', e, -⟩ := (hI.ex.2.2.2 X).1 _ (isOpen_of_isModPowerKernel₃_atEveryPrime M hW)
  rw [← e] at hW
  obtain ⟨hy1, hy2⟩ := hy k _ hW
  have hle : M'.V ≤ M.V := fun v hv => ((hW v).mp hv).1
  haveI : CompactSpace M'.V := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ (isOpen_moduleSubgroup_atEveryPrime M')).isCompact
  obtain ⟨g, s, hs⟩ := exists_closed_surface_presentation_atEveryPrime M' hI.cu
  rw [sub_zero]
  refine mem_ideal_of_forall_hom_eq_zero₂ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p X.hyp.1.2.2.1 (isOpen_moduleSubgroup_atEveryPrime M')) hs _ (isClosed_maximalIdeal_pow₂ k)
    (fun v => ξ (Subgroup.inclusion hle v)) (hc.comp (continuous_subtype_val.subtype_mk _)) (fun v w => ?_)
    ⟨y, hy1⟩ fun l hl hl' => ?_
  · choose b hb using ((hW v).mp v.2).2
    have e : M.ab v = (p : ℤ_[p]) ^ k • b := funext hb
    rw [map_mul, hξ, show ∀ a b c : MvPowerSeries (Fin M.h) ℤ_[p], a + b * c - a - c = (b - 1) * c from
      fun a b c => by ring]
    refine Ideal.mul_mem_right _ _ ?_
    rw [Subgroup.coe_inclusion, e]
    exact characterSeries_pow_smul_sub_one_mem k b
  · have := hy2 (fun x => if h : x ∈ M'.V then l ⟨x, h⟩ else 0) ⟨?_, fun a ha b hb => ?_⟩
    · simpa [hy1] using this
    · rw [continuousOn_iff_continuous_restrict]
      exact hl.congr fun v => by simp [v.2]
    · simp only [dif_pos ha, dif_pos hb, dif_pos (M'.V.mul_mem ha hb)]
      exact hl' ⟨a, ha⟩ ⟨b, hb⟩

theorem false_of_independent_of_mem_modPowerKernels_atEveryPrime (hI : ClassHypotheses₂AtEveryPrime p) (h3 : 3 ≤ M.h) (g1 g2 w c y : M.V) (hc : c = g1 * g2 * g1⁻¹ * g2⁻¹)
    (hy' : y = w * c * w⁻¹ * c⁻¹) (hl : LinearIndependent ℤ_[p] ![M.ab g1, M.ab g2]) (hw : M.ab w ≠ 0)
    (hy : ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → y.1 ∈ W ∧ ∀ l, IsHom p W l → l y = 0) : False := by
  haveI : CompactSpace M.V := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ (isOpen_moduleSubgroup_atEveryPrime M)).isCompact
  obtain ⟨g, s, hs⟩ := exists_closed_surface_presentation_atEveryPrime M hI.cu
  have ha : ∀ v w : M.V, M.ab (v * w : M.V) = M.ab v + M.ab w := fun v w => ab_mul_eq_add₄_atEveryPrime M v.2 w.2
  let ψ : M.V →* (MvPowerSeries (Fin M.h) ℤ_[p])ˣ := ((ProPSurfaceGroupDuality.CoefficientRings.universalPadicCharacter p M.h).comp
    (MonoidHom.mk' (fun v : M.V => Multiplicative.ofAdd (M.ab v)) fun v w => by rw [ha, ofAdd_add])).toHomUnits
  have hψ : ∀ v, (ψ v : MvPowerSeries (Fin M.h) ℤ_[p]) = characterSeries (M.ab v) := fun v => rfl
  refine not_forall_cocycle_commutator_eq_zero (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p X.hyp.1.2.2.1 (isOpen_moduleSubgroup_atEveryPrime M)) hs h3 (fun v => M.ab v) (continuous_ab_subtype_atEveryPrime M) ha
    (fun a => by obtain ⟨v, hv, e⟩ := exists_mem_ab_eq_of_lattice_atEveryPrime M a; exact ⟨⟨v, hv⟩, e⟩) ψ hψ g1 g2 hl fun ξ hξ => ?_
  have hm : ∀ v w, ξ (v * w) = ξ v + characterSeries (M.ab v) * ξ w := hξ.2
  have h0 := cocycle_eq_zero_of_mem_modPowerKernels_atEveryPrime M hI ξ hξ.1 hm y hy
  have b1 : M.ab c = 0 := hc ▸ (commutator_mem_and_ab_eq_zero₄_atEveryPrime M g1.2 g2.2).2
  have b2 : M.ab y = 0 := hy' ▸ (commutator_mem_and_ab_eq_zero₄_atEveryPrime M w.2 c.2).2
  have e1 := hm y (c * w)
  rw [show y * (c * w) = w * c by rw [hy']; group, h0, b2, characterSeries_zero, hm, hm, b1, characterSeries_zero] at e1
  have e2 : (characterSeries (M.ab w) - 1) * ξ c = 0 := by linear_combination e1
  have e3 := hm c (g2 * g1)
  rw [show c * (g2 * g1) = g1 * g2 by rw [hc]; group, b1, characterSeries_zero, hm, hm,
    (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (characterSeries_ne_one hw))] at e3
  linear_combination e3

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.I
