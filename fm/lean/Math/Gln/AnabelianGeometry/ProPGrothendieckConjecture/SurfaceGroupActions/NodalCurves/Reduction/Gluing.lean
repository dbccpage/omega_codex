import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.DirectionPoints

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem reductionGraphStatement_of_nrm_ga1_reg_chr_cnt : FunctionAndNormValues₂ → GaussValueGroupApproximation → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula → ReductionGraphStatement := by
  intro hN _ hR _ hK K _ _ _ k _ _ _ O π hπ T B g X Φ hT hX
  have hfin := finite_setOf_exists_pq Φ hR hK hπ hT hX hN
  letI : Fintype {z : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace | ∃ w, VertexPlaceRelation Φ z w} := hfin.fintype
  have hp : ∀ z : {z : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace | ∃ w, VertexPlaceRelation Φ z w},
      ∃ w, VertexPlaceRelation Φ z.1 w := fun z => z.2
  let ι : {z : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace | ∃ w, VertexPlaceRelation Φ z w} →
      {z : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace | ∃ w, VertexPlaceRelation Φ z w} :=
    fun z => ⟨Classical.choose (hp z), z.1, pq_symm Φ (Classical.choose_spec (hp z))⟩
  have hι : ∀ z, VertexPlaceRelation Φ z.1 (ι z).1 := fun z => Classical.choose_spec (hp z)
  have hv : ∀ η, ι (ι η) = η ∧ ι η ≠ η := fun η =>
    ⟨Subtype.ext (pq_right_unique Φ hR hK hπ hT hX (hι (ι η)) (pq_symm Φ (hι η))),
      fun e => pq_irrefl Φ hR hK hπ hT hX η.1 (by have := hι η; rw [e] at this; exact this)⟩
  refine ⟨_, inferInstance, Subtype.val, Subtype.val_injective, ι, hv, fun z w => ?_⟩
  constructor
  · rintro ⟨η, h1, h2⟩
    rw [← h1, ← h2]
    exact hι η
  · intro h
    exact ⟨⟨z, w, h⟩, rfl, pq_right_unique Φ hR hK hπ hT hX (hι ⟨z, w, h⟩) h⟩

end ProPGrothendieck.NodalCurveReduction
