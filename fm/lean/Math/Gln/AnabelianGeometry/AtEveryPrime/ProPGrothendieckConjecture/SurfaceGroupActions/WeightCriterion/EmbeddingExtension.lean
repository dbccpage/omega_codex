import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.EmbeddingExtension
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

section
variable {p : ℕ} [Fact p.Prime]
variable {Y : ClosedProPSurfaceGroupAtEveryPrime p} (Z : AcAtEveryPrime Y)

theorem exists_openSubgroup_kappa_mapsTo_atEveryPrime (O : OpenSubgroup Y.Q) : ∃ U : OpenSubgroup Z.E, ∀ e ∈ U, ∀ u ∈ O, Z.κ e u ∈ O := by
  have c : Continuous fun x : Z.E × Y.Q => Z.κ x.1 x.2 := by
    rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff]
    simp only [Function.comp_def, fun e q => (Z.inn e q).1]
    have := Z.con.1
    fun_prop
  have := O.isClosed.isCompact.eventually_forall_of_forall_eventually (x₀ := (1 : Z.E)) (P := fun e u => Z.κ e u ∈ O)
    fun u hu => (O.isOpen.preimage c).mem_nhds (by simpa using hu)
  obtain ⟨T, h1, h2, h3⟩ := mem_nhds_iff.1 this
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h2 h3
  exact ⟨U.toOpenSubgroup, fun e he => h1 (hU he)⟩

omit Z in
theorem exists_zc_one_extend_atEveryPrime (O : OpenSubgroup Y.Q) (ψ : O → ℂ_[p]) (c : Continuous ψ) (a : ∀ u v, ψ (u * v) = ψ u + ψ v) : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ ∀ u : O, l u = ψ u := by
  have e : ∀ u : O, Function.extend Subtype.val ψ 0 u.1 = ψ u := Subtype.val_injective.extend_apply _ _
  refine ⟨Function.extend Subtype.val ψ 0, ⟨continuousOn_const, continuousOn_iff_continuous_domRestrict.2 (c.congr fun u => (e u).symm), rfl, fun u hu v hv => ⟨by simp, ?_⟩⟩, e⟩
  simpa [← e] using a ⟨u, hu⟩ ⟨v, hv⟩

end

end ProPGrothendieck.SurfaceActionWeightCriterion
