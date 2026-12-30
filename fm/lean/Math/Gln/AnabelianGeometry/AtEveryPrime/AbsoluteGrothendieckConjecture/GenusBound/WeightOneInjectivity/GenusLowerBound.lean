import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.WeightOneInjectivity.GenusLowerBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.PlacesOverCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGenerators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.PowerRootsAtPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.FreeSystem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement


namespace AbsoluteGrothendieck.W83.WeightOneInjectivity₃
open AbsoluteGrothendieck.W83.En AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem le_genus_fixedField_top_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)]
    (hn : 2 ≤ X.n) (hF : T.Full) : X.g ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) := by
  classical
  have hG := h.w.gal
  have hE := hF.1
  obtain ⟨ι, π, i1, i3, i4, i5, i6, i8⟩ := exists_galois_quotient_valuationSubring_conj_atEveryPrime T.toPre0AtEveryPrime hG hE
  have hP : ProP p X.F := X.hyp.1.2.2.1
  have hx := CoordinateOnTheLine.cusp_generator_ne_one_of_two_le_atEveryPrime A h.w.cuspCondition₂ hn
  have hcl := (h.w.cuspCondition₂ X A ⊤ isOpen_univ).1
  have hinj := CoordinateOnTheLine.cuspBasePlace_injective_atEveryPrime T.toPre0AtEveryPrime hF hx hcl
  have hker : ∀ γ, FixesMaxProPUnramifiedOutside p (Finset.univ.image (CoordinateOnTheLine.cuspBasePlaceAtEveryPrime T.toPre0AtEveryPrime hF)) γ → π γ = 1 := by
    intro γ hγ
    by_contra hne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := π γ)) (Ne.symm hne)
    refine hN (hγ (N.toSubgroup.comap π) inferInstance (N.isOpen.preimage i3) ?_ ?_) rfl
    · rw [Subgroup.index_comap_of_surjective _ i4]
      exact hP _ N.isOpen inferInstance
    · intro a O' ha hO' δ hδ
      have h0 : ∀ r : T.M ⊤, (r : T.KK) ∈ O'.comap ι ↔ r ∈ a.1 := fun r => by
        rw [← hO', ValuationSubring.mem_comap, i1]; rfl
      let O1 : Place (Qb p) T.KK := ⟨O'.comap ι, fun c => (h0 (algebraMap (Qb p) (T.M ⊤) c)).mpr (a.2.1 c),
        fun ht => a.2.2 (eq_top_iff.mpr fun r _ => (h0 r).mp (ht ▸ ValuationSubring.mem_top _))⟩
      have hm : T.MapsPlaceTo₃ (π δ) O1 O1 := (moves_place_iff_lineAction_atEveryPrime _ hE _ _ _).2 fun z => by
        show ι z ∈ O' ↔ ι _ ∈ O'
        rw [← i5]
        exact hδ _
      rcases hF.2.2.2 O1 with h6 | ⟨c, t, h6⟩
      · show π δ ∈ N.toSubgroup
        rw [h6 _ hm]
        exact one_mem _
      · exact (ha (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, (CoordinateOnTheLine.fixedFieldPlace_top_eq_of_mv_atEveryPrime _ hE (CoordinateOnTheLine.mv_cuspGroupPlace_of_stabilizer_eq_cyc_conj_atEveryPrime _ hF O1 c t h6)).trans
          (Subtype.ext (ValuationSubring.ext _ _ h0))⟩)).elim
  obtain ⟨m, hm, b, hb⟩ := exists_freeSys_top_atEveryPrime X
  obtain ⟨g1, g2⟩ := h.genG (T.M ⊤) (Finset.univ.image (CoordinateOnTheLine.cuspBasePlaceAtEveryPrime T.toPre0AtEveryPrime hF)) m X.F b π
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩ hP hb i3 i4 hker
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at g1 g2
  omega

end

end AbsoluteGrothendieck.W83.WeightOneInjectivity₃
