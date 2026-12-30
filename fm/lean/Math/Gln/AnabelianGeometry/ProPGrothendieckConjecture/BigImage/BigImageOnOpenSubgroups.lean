import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.WeightsGiveGoodLayers

noncomputable section
namespace ProPGrothendieck.BigImage₂
open ProPGrothendieck.MonodromyTensorLemmas
theorem bigImage_and_noLineKeepsTraces_of_six_le_index (bg : BigImageOnProperLayers) (nt : NoLineKeepsTracesUnderWeights) : MultiplicityOne₅.ForAllContinuousActions fun p _ Y E _ _ k => Kw p k → MulAut.conj.range ≤ k.range → ∀ (V : OpenSubgroup Y.Q) (b : E →* MulAut V.toSubgroup), 6 ≤ V.toSubgroup.index → (∀ e y, (b e y : Y.Q) = k e y) → BigImageAtGeneralCharacters p b ∧ NoLineKeepsTraces p b := by
  intro p hp Y E _ _ _ k ck kw inn V b i be
  obtain ⟨x, y, sf⟩ := exists_surface_generators_of_openSubgroup Y V
  let Z : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := V.toSubgroup, q4 := isCompact_iff_compactSpace.1 V.isClosed.isCompact, g := _, a := x, b := y, odd := Y.odd, pro := SurfaceActionWeightCriterion.exists_index_eq_prime_pow_of_isOpen Y _ V.isOpen, sf := sf }
  have cb : Continuous fun z : E × V.toSubgroup => b z.1 z.2 := continuous_induced_rng.2 ((ck.comp (continuous_id.prodMap continuous_subtype_val)).congr fun z => (be z.1 z.2).symm)
  have aw {T} (h : ForAllWeightedActions T) : T p Z E b := h p Z E b cb (weights_restrict_openSubgroup kw be) (Nat.succ_le_succ (i.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt Y.sf.1))))
  have : V.toSubgroup.Normal := ⟨fun u o g => let ⟨e, q⟩ := inn ⟨g, rfl⟩; ((be e ⟨u, o⟩).trans (DFunLike.congr_fun q u)).subst (motive := (· ∈ V.toSubgroup)) (b e ⟨u, o⟩).2⟩
  obtain ⟨a, m, l, cl, u, v⟩ := exists_root_of_inner_on_proper_layer (V := V) (by omega)
  obtain ⟨e, q⟩ := inn ⟨a, rfl⟩
  replace q : b e = MulAut.conjNormal a := MulEquiv.ext fun z => Subtype.ext ((be e z).trans (DFunLike.congr_fun q z.1))
  exact ⟨aw bg ⟨e, ⟨_, m⟩, l, cl, by rw [q, ← map_pow]; exact MulEquiv.ext fun _ => Subtype.ext rfl, fun z => by rw [q, u], v⟩, aw nt⟩
end ProPGrothendieck.BigImage₂
