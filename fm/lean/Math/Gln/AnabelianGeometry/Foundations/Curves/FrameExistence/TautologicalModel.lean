import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.FunctionFieldAlgebra
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.FunctionFieldBaseIsomorphism
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.FunctionFieldOverSubfield
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochDimension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Uniformizer
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

open Classical

namespace PadicSections.G.SelfModelExistence

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B

theorem curveIsModelOfItsFunctions_holds : PadicSections.G.FunctionsOverBaseAlgebra.CurveIsModelOfItsFunctions := by
  intro p k Ω _ _ _ hp hU C hC
  letI := PadicSections.G.FunctionsOverBaseAlgebra.baseFunctionsAlgebra C
  haveI hk : IsAlgClosed k := hU.2.1.isAlgClosed
  haveI hΩ : IsAlgClosed Ω := hU.2.2.1
  haveI : IsScalarTower k (C.FunctionSubfieldOver (k0 k k Ω)) C.F := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap k C.F c = algebraMap Ω C.F (algebraMap k Ω c)
    exact IsScalarTower.algebraMap_apply k Ω C.F c
  have hFL0 : C.FunctionSubfieldOver (k0 k k Ω) = C.F₀ := by
    apply le_antisymm
    · refine Subfield.closure_le.2 (Set.union_subset (fun _ h => h) ?_)
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := (AlgHom.mem_fieldRange).1 ha
      show algebraMap Ω C.F (algebraMap k Ω c) ∈ C.F₀
      rw [← IsScalarTower.algebraMap_apply]; exact hC.1.2.2.2.1 c
    · exact fun z hz => Subfield.subset_closure (Or.inl hz)
  have hmem : ∀ x : C.F, x ∈ C.FunctionSubfieldOver (k0 k k Ω) ↔ x ∈ C.F₀ := fun x => by rw [hFL0]
  have htr : Algebra.trdeg k (k0 k k Ω) < Cardinal.aleph0 := by
    have halg : Algebra.IsAlgebraic k (k0 k k Ω) := by
      constructor
      intro x
      obtain ⟨c, hc⟩ := (AlgHom.mem_fieldRange).1 x.2
      have e : x = algebraMap k (k0 k k Ω) c := Subtype.ext hc.symm
      rw [e]; exact isAlgebraic_algebraMap c
    rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos
  have hF1L := FunctionFieldOverSubfield.funField hp hU hC.1 (k0 k k Ω) htr
  let g : k →+* k0 k k Ω :=
    { toFun := fun c => ⟨algebraMap k Ω c, (AlgHom.mem_fieldRange).2 ⟨c, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => (algebraMap k Ω).injective (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨c, hc⟩ := (AlgHom.mem_fieldRange).1 x.2
    exact ⟨c, Subtype.ext hc⟩
  have hF1 : B.IsFunField k (C.FunctionSubfieldOver (k0 k k Ω)) :=
    PadicSections.G.BaseFunctionField.isFun_base _ (FunctionAlgebraEvaluation.rationalFunctionsAlgebra C (k0 k k Ω)) (RingEquiv.ofBijective g hg)
      (fun c => rfl) hF1L
  have hgen : IntermediateField.adjoin Ω (Set.range (algebraMap (C.FunctionSubfieldOver (k0 k k Ω)) C.F)) = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hz : z ∈ C.FunctionSubfieldOver ⊤ := by rw [hC.1.2.2.2.2.1]; trivial
    refine (Subfield.closure_le.2 ?_ : C.FunctionSubfieldOver ⊤ ≤
      (IntermediateField.adjoin Ω (Set.range (algebraMap (C.FunctionSubfieldOver (k0 k k Ω)) C.F))).toSubfield) hz
    rintro _ (hz0 | ⟨a, -, rfl⟩)
    · exact IntermediateField.subset_adjoin Ω _ ⟨⟨_, (hmem _).2 hz0⟩, rfl⟩
    · exact IntermediateField.algebraMap_mem _ a
  obtain ⟨t, ht0, htnc⟩ := Cv.exists_nonconstant_of_Md0 C hC.1
  have ht : Transcendental Ω (algebraMap (C.FunctionSubfieldOver (k0 k k Ω)) C.F ⟨t, (hmem t).2 ht0⟩) :=
    fun halg => htnc (hC.1.1.2.2 t halg)
  have hli : ∀ (ι : Type) (b : ι → C.FunctionSubfieldOver (k0 k k Ω)), LinearIndependent k b →
      LinearIndependent Ω (fun i => algebraMap (C.FunctionSubfieldOver (k0 k k Ω)) C.F (b i)) := by
    intro ι b hb
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have hb' : LinearIndependent k (fun i : s => ((b i : C.FunctionSubfieldOver (k0 k k Ω)) : C.F)) :=
      (hb.comp (fun i : s => (i : ι)) Subtype.val_injective).map'
        (IsScalarTower.toAlgHom k (C.FunctionSubfieldOver (k0 k k Ω)) C.F).toLinearMap
        (LinearMap.ker_eq_bot.2 (RingHom.injective _))
    have h6 := hC.1.2.2.2.2.2.1 s.card (fun n => ((b (s.equivFin.symm n) : _) : C.F))
      (fun n => (hmem _).1 (b _).2) (hb'.comp s.equivFin.symm s.equivFin.symm.injective)
    have h7 := h6.comp s.equivFin s.equivFin.injective
    convert h7 using 1
    ext i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  have hM : UltralimitFunctionField.IsModel k Ω (C.FunctionSubfieldOver (k0 k k Ω)) C.F := ⟨hk, hΩ, hF1, hC.1.1, hgen, _, ht⟩
  obtain ⟨hex, hcases⟩ := place_extension_of_linearDisjoint hli hM
  choose e he using fun y => (hex y).exists
  have hLSp : ∀ D : B.HDiv k (C.FunctionSubfieldOver (k0 k k Ω)), B.LSp (Finsupp.mapDomain e D) =
      Submodule.span Ω (algebraMap (C.FunctionSubfieldOver (k0 k k Ω)) C.F '' (B.LSp D : Set (C.FunctionSubfieldOver (k0 k k Ω)))) := fun D =>
    le_antisymm (riemannRochSpace_mapDomain_le_span hM e he D) (span_image_le_riemannRochSpace_mapDomain hM e he D)
  have hPt : ∀ V : C.CurvePlace₂, C.IsRationalPointOver (k0 k k Ω) V ↔ V ∈ Set.range e := by
    intro V
    constructor
    · rintro ⟨⟨t', ht', hu⟩, -⟩
      rcases hcases V with hoff | ⟨y, hy⟩
      · exfalso
        set s : C.FunctionSubfieldOver (k0 k k Ω) := ⟨t', ht'⟩
        have hs0 : s ≠ 0 := by
          intro h0
          have : t' = 0 := congrArg Subtype.val h0
          exact B.Voc_unif_ne_zero V hu (by rw [this]; exact map_zero _)
        have h1 : V.1.valuation (algebraMap (C.FunctionSubfieldOver (k0 k k Ω)) C.F s) = 1 :=
          valuation_eq_one_of_mem_of_inv_mem₄ V.1 ((map_ne_zero _).2 hs0) (hoff s) (by rw [← map_inv₀]; exact hoff s⁻¹)
        have := hu.1
        change V.1.valuation (algebraMap (C.FunctionSubfieldOver (k0 k k Ω)) C.F s) < 1 at this
        rw [h1] at this
        exact lt_irrefl _ this
      · exact ⟨y, (hex y).unique (he y) hy⟩
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨π, hπ⟩ := (PadicSections.V.CBaseT_base k (C.FunctionSubfieldOver (k0 k k Ω)) hF1).2.1 y
        exact ⟨algebraMap (C.FunctionSubfieldOver (k0 k k Ω)) C.F π, π.2, isUnif_algebraMap hF1 hgen y (e y) (he y) hπ⟩
      · intro f hf hfV
        set a : C.FunctionSubfieldOver (k0 k k Ω) := ⟨f, hf⟩
        have ha : a ∈ y.1 := by
          rw [← he y]; exact hfV
        obtain ⟨c, hc'⟩ := PadicSections.V.CPDeg1_value hF1 y ha
        refine ⟨algebraMap k Ω c, (AlgHom.mem_fieldRange).2 ⟨c, rfl⟩, ?_⟩
        have e2 := valuation_algebraMap_lt_one y (e y) (he y) hc'
        rw [map_sub] at e2
        exact e2
  refine ⟨e, hF1, hC, fun c => rfl, rfl, (Subfield.fieldRange_subtype _).symm, fun v V => ⟨?_, ?_⟩, hPt,
    fun v t ht => isUnif_algebraMap hF1 hgen v (e v) (he v) ht, fun D => hLSp D⟩
  · rintro rfl; exact he v
  · intro h; exact (hex v).unique h (he v)

end PadicSections.G.SelfModelExistence
