import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Kummer

variable {k κ F : Type} [Field k] [Field κ] [Field F] [Algebra κ F] {C : FieldCurve k}
  {i : F →+* C.Ω} (h : IsGeometricField C κ i)
include h

theorem isAlgebraic_iff (x : C.Ω) : IsAlgebraic k x ↔ ∃ c, i (algebraMap κ F c) = x :=
  (Set.ext_iff.1 h.constants x).symm

theorem exists_eq_of_mem {x : C.Ω} (hx : x ∈ C.F) : ∃ f, i f = x :=
  h.range.ge (Subfield.subset_closure (.inl hx))

def constantsEquiv : κ ≃+* algebraicClosure k C.Ω :=
  .ofBijective ((i.comp (algebraMap κ F)).codRestrict (algebraicClosure k C.Ω) fun c =>
      mem_algebraicClosure_iff.2 ((isAlgebraic_iff h _).2 ⟨c, rfl⟩))
    ⟨RingHom.injective _, fun x =>
      ((isAlgebraic_iff h _).1 (mem_algebraicClosure_iff.1 x.2)).imp fun _ => Subtype.ext⟩

theorem isAlgClosed : IsAlgClosed κ :=
  have : IsAlgClosed (algebraicClosure k C.Ω) := IsAlgClosure.isAlgClosed k
  .of_ringEquiv _ _ (constantsEquiv h).symm

theorem isIntegral : i.IsIntegral := by
  let j : C.F →+* F := i.rangeRestrictFieldEquiv.symm.toRingHom.comp
    ((algebraMap C.F C.Ω).codRestrict i.fieldRange fun x => exists_eq_of_mem h x.2)
  have hj : i.comp j = algebraMap C.F C.Ω := RingHom.ext fun _ =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply _)
  exact RingHom.IsIntegral.tower_top j i (hj ▸ Algebra.IsIntegral.isIntegral)

theorem fg : (⊤ : IntermediateField κ F).FG := by
  obtain ⟨S, hS⟩ := C.fg
  refine IntermediateField.fg_def.2
    ⟨i ⁻¹' S, S.finite_toSet.preimage i.injective.injOn, top_unique fun z _ => ?_⟩
  let E := (IntermediateField.adjoin κ (i ⁻¹' S)).toSubfield.map i
  have hκ (x) (hx : IsAlgebraic k x) : x ∈ E := by
    obtain ⟨c, rfl⟩ := (isAlgebraic_iff h x).1 hx
    exact ⟨_, IntermediateField.algebraMap_mem _ c, rfl⟩
  have hF : (IntermediateField.adjoin k (S : Set C.Ω)).toSubfield ≤ E := by
    refine Subfield.closure_le.2 ?_
    rintro x (⟨c, rfl⟩ | hx)
    · exact hκ _ (isAlgebraic_algebraMap c)
    · obtain ⟨f, rfl⟩ := exists_eq_of_mem h (hS.le (IntermediateField.subset_adjoin _ _ hx))
      exact ⟨f, IntermediateField.subset_adjoin _ _ hx, rfl⟩
  rw [hS] at hF
  obtain ⟨w, hw, e⟩ := h.range.le.trans (Subfield.closure_le.2 (Set.union_subset hF hκ)) ⟨z, rfl⟩
  exact i.injective e ▸ hw

theorem fn : ProPGrothendieck.FW.Fn κ F := by
  refine ⟨fg h, ?_⟩
  let := i.toAlgebra
  let := (i.comp (algebraMap κ F)).toAlgebra
  let := ((constantsEquiv h).symm.toRingHom.comp (algebraMap k _)).toAlgebra
  have : IsScalarTower κ F C.Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower k κ C.Ω := .of_algebraMap_eq fun c =>
    (congrArg Subtype.val ((constantsEquiv h).apply_symm_apply (algebraMap k _ c))).symm
  have : Algebra.IsIntegral F C.Ω := ⟨isIntegral h⟩
  have : Algebra.IsAlgebraic k κ := ⟨fun c =>
    (isAlgebraic_algebraMap_iff (algebraMap κ C.Ω).injective).1 ((isAlgebraic_iff h _).2 ⟨c, rfl⟩)⟩
  have e := trdeg_add_eq k κ (A := C.Ω)
  rwa [← trdeg_add_eq κ F (A := C.Ω), ← trdeg_add_eq k C.F (A := C.Ω), C.trdeg,
    trdeg_eq_zero (R := k) (A := κ), trdeg_eq_zero (R := F) (A := C.Ω),
    trdeg_eq_zero (R := C.F) (A := C.Ω), zero_add, add_zero, add_zero] at e

theorem mem_geometric_iff (s : C.Ω ≃ₐ[C.F] C.Ω) : s ∈ C.geometric ↔ ∀ f, s (i f) = i f := by
  rw [C.mem_geometric]
  refine ⟨fun hs f => ?_, fun hs x hx => ?_⟩
  · refine RingHom.eqOn_field_closure (f := (s : C.Ω →+* C.Ω)) (g := .id _) ?_ (h.range.le ⟨f, rfl⟩)
    rintro x (hx | hx)
    exacts [s.commutes ⟨x, hx⟩, hs x hx]
  · obtain ⟨c, rfl⟩ := (isAlgebraic_iff h x).1 hx
    exact hs _

variable [CharZero k]

theorem fixed_iff (y : C.Ω) : (∀ s ∈ C.geometric, s y = y) ↔ ∃ f, i f = y := by
  refine ⟨fun hy => ?_, fun ⟨f, hf⟩ s hs => hf ▸ (mem_geometric_iff h s).1 hs f⟩
  let E : IntermediateField C.F C.Ω :=
    i.fieldRange.toIntermediateField fun x => exists_eq_of_mem h x.2
  exact (InfiniteGalois.fixedField_fixingSubgroup E).le fun s =>
    hy s ((mem_geometric_iff h s).2 fun f => s.2 ⟨i f, f, rfl⟩)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Kummer
