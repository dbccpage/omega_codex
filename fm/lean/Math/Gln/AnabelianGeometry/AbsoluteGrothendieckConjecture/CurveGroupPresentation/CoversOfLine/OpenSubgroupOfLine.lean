import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.CoversOfLine.InertiaOutsidePoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.Existence

namespace AbsoluteGrothendieck.CurveGroupType.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo)
open AbsoluteGrothendieck.GenusZeroProLGluing (Out)
noncomputable section

theorem isOpen_map_of_range_index_ne_zero {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G'] (j : G →* G') (hj : Continuous j)
    (hi : j.range.index ≠ 0) (N : Subgroup G) (hN : IsOpen (N : Set G)) : IsOpen (N.map j : Set G') := by
  have : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (N.map j).FiniteIndex := ⟨by
    rw [Subgroup.index_map]
    exact mul_ne_zero (Subgroup.finiteIndex_of_le (le_sup_left : N ≤ N ⊔ j.ker)).index_ne_zero hi⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (hj.isClosedMap _ (N.isClosed_of_isOpen hN))

set_option synthInstance.maxHeartbeats 200000 in
theorem openSubgroupOfLine_statement : Cov_Cut := by
  intro k _ _ _ M _ _ _ _ _ F _ _ _ _ _ _ m y D S π hl hy ⟨p1, p2, p3⟩
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have : Algebra.IsAlgebraic (RatFunc k) (AlgebraicClosure M) := Algebra.IsAlgebraic.trans _ M _
  have : IsAlgClosure (RatFunc k) (AlgebraicClosure M) := ⟨inferInstance, this⟩
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ (RatFunc k) (AlgebraicClosure M)
  have := PuncturedLineGroup.LineFundamentalGroup.as_cpt (K := k) (Ω := AlgebraicClosure M)
  let r : GaM M →* (AlgebraicClosure M ≃ₐ[RatFunc k] AlgebraicClosure M) := AlgEquiv.restrictScalarsHom (RatFunc k)
  have r1 : Continuous r := CurveSurfaceGroup.as_res_cont
  have r2 : r.range.index = Module.finrank (RatFunc k) M := index_range_restrictScalarsHom_eq_finrank (k := k)
  have hpos : Module.finrank (RatFunc k) M ≠ 0 := Module.finrank_pos.ne'
  have r3 := isOpen_map_of_range_index_ne_zero r r1 (r2 ▸ hpos) ⊤ isOpen_univ
  let j : GaM M →* Geo k (AlgebraicClosure M) := r.codRestrict _ fun γ => mem_geometricGroup_ratFunc _
  have j1 : Continuous j := r1.subtype_mk _
  have j2 : Function.Injective j := fun a b h =>
    AlgEquiv.restrictScalarsHom_injective (RatFunc k) (congrArg Subtype.val h)
  have j3 : j.range.index = Module.finrank (RatFunc k) M := by
    have e : j.range = r.range.comap (Geo k (AlgebraicClosure M)).subtype := by
      ext δ
      exact ⟨fun ⟨γ, h⟩ => ⟨γ, congrArg Subtype.val h⟩, fun ⟨γ, h⟩ => ⟨γ, Subtype.ext h⟩⟩
    rw [e, Subgroup.index_comap_of_surjective _ fun δ => ⟨⟨δ, mem_geometricGroup_ratFunc δ⟩, rfl⟩, r2]
  have key : ∀ N : Subgroup (GaM M), IsOpen (N : Set (GaM M)) →
      (∀ (V : Place k M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S → CurveSurfaceGroup.Ine V O δ → δ ∈ N) →
      π.ker ≤ N.map j := fun N hN hI δ hδ => by
    refine (N.map j).normalCore_le ((PuncturedLineGroup.LineFundamentalGroup.fixesMaximalUnramifiedOutside_iff_mem_admissible δ).1 ((p3 δ).1 hδ) _ ⟨inferInstance,
      (isOpen_normalCore_and_index_pos _ (isOpen_map_of_range_index_ne_zero j j1 (j3 ▸ hpos) N hN)).1, fun η hη g => ?_⟩)
    obtain ⟨⟨γ, -, h1⟩, V, O, h2, h3, h4⟩ := mem_and_exists_place_of_inertiaOutsidePoints hl hy _ r3 (fun γ => ⟨γ, trivial, rfl⟩) (inertiaOutsidePoints_conj hη g.1)
    rw [← h1] at h4
    exact ⟨γ, hI V O γ h2 ⟨h3, h4⟩, Subtype.ext h1⟩
  have k1 : π.ker ≤ j.range := by
    rw [MonoidHom.range_eq_map]
    exact key ⊤ isOpen_univ fun _ _ _ _ _ => trivial
  have u1 : (j.range.map π).index = Module.finrank (RatFunc k) M := by rw [Subgroup.index_map_eq _ p2 k1, j3]
  have u2 : j.range.map π = (π.comp j).range := MonoidHom.map_range _ _
  refine ⟨(π.comp j).range, (π.comp j).rangeRestrict, ?_, u2 ▸ u1, ⟨fun γ δ h => ?_, fun δ => ?_⟩,
    (p1.comp j1).subtype_mk _, MonoidHom.rangeRestrict_surjective _, fun γ => ⟨fun h N _ hN hI => ?_, fun h => ?_⟩⟩
  · rw [MonoidHom.range_eq_map (π.comp j)]
    exact isOpen_map_of_range_index_ne_zero (π.comp j) (p1.comp j1) (by rw [← u2, u1]; exact hpos) ⊤ isOpen_univ
  · exact congrArg π (Subtype.ext (AlgEquiv.ext fun z => (h z).symm))
  · rw [← u2, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self k1]
    exact ⟨fun ⟨γ, h⟩ => ⟨γ, fun z => h ▸ rfl⟩, fun ⟨γ, h⟩ => ⟨γ, Subtype.ext (AlgEquiv.ext fun z => (h z).symm)⟩⟩
  · obtain ⟨γ', h1, h2⟩ := key N hN hI (show j γ ∈ π.ker from congrArg Subtype.val h)
    exact j2 h2 ▸ h1
  · refine Subtype.ext ((p3 (j γ)).2 ((PuncturedLineGroup.LineFundamentalGroup.fixesMaximalUnramifiedOutside_iff_mem_admissible _).2 fun V hV => ?_))
    exact h (V.comap j) (hV.1.comap j) (hV.2.1.preimage j1) fun W O δ hW hδ => hV.2.2 _ (inertiaOutsidePoints_restrictScalars hl hy hW hδ)

end
end AbsoluteGrothendieck.CurveGroupType.Cv
