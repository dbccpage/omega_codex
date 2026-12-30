import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.SectionRiemann
open Module SectionsAndComplements.FunctionField₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (dx exists_isUnif_thm dx_ne_zero_of_uniformiser)
open scoped IntermediateField Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def placeEquiv : SectionsAndComplements.FunctionField₂.Place k F ≃ AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F where
  toFun w := ⟨w.1, w.2.mem, w.2.ne⟩
  invFun w := ⟨w.1, w.2.2, w.2.1⟩

theorem exists_algebra_ratFunc (hF : IsCurve k F) :
    ∃ _ : Algebra (RatFunc k) F, FiniteDimensional (RatFunc k) F ∧ IsScalarTower k (RatFunc k) F := by
  obtain ⟨t, ht, _⟩ := hF.finite
  let e := RatFunc.algEquivOfTranscendental t ht
  let i : RatFunc k →ₐ[k] F := k⟮t⟯.val.comp e.toAlgHom
  let := i.toRingHom.toAlgebra
  refine ⟨this, ?_, .of_algebraMap_eq fun a => (i.commutes a).symm⟩
  exact Module.Finite.of_equiv_equiv e.symm.toRingEquiv (.refl F)
    (RingHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply x))

section genus
variable (k F) [CharZero k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F]

theorem finrank_kaehlerDifferential : finrank F Ω[F⁄k] = 1 := by
  have := Algebra.FormallyEtale.of_isSeparable (RatFunc k) F
  have : Algebra.FormallyEtale k[X] (RatFunc k) := .of_isLocalization (nonZeroDivisors k[X])
  have := Module.Free.of_equiv (KaehlerDifferential.polynomialEquiv k).symm
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (RatFunc k) F).finrank_eq,
    finrank_baseChange,
    ← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] (RatFunc k)).finrank_eq,
    finrank_baseChange, (KaehlerDifferential.polynomialEquiv k).finrank_eq, finrank_self]

variable [IsAlgClosed k]

theorem bijective_lift_dx : Function.Bijective (dx k F).liftKaehlerDifferential := by
  have := isSimpleModule_iff_finrank_eq_one.2 (finrank_kaehlerDifferential k F)
  refine LinearMap.bijective_of_ne_zero fun h => ?_
  obtain ⟨c, hc⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.exists_const_of_dx_eq_zero (k := k) (f := algebraMap (RatFunc k) F RatFunc.X)
    (by rw [← Derivation.liftKaehlerDifferential_comp_D, h, LinearMap.zero_apply])
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).2
    (RatFunc.transcendental_X (K := k)) (hc ▸ isAlgebraic_algebraMap c)

variable {k F} in
theorem mem_span_iff_differentialOrder_nonneg (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) (ω : Ω[F⁄k]) :
    ω ∈ Submodule.span k {ω | ∃ a ∈ V.1, ∃ b ∈ V.1, ω = a • KaehlerDifferential.D k F b} ↔
      0 ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.formOrder₂ V ((dx k F).liftKaehlerDifferential ω) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have hd := dx_ne_zero_of_uniformiser V ht
  rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ordw_eq_ord_div_dx_uniformizer V ht, ← AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord]
  refine ⟨fun h => ?_, fun h => Submodule.subset_span
    ⟨_, h, t, (V.1.valuation_le_one_iff t).1 ht.2.1.le, (bijective_lift_dx k F).1 (by simp [hd])⟩⟩
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simpa [mul_div_assoc] using mul_mem ha (AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx_div_dx_mem_of_isUnif V t ht hd b hb)
  | zero => simp
  | add _ _ _ _ h h' => simpa [add_div] using add_mem h h'
  | smul c _ _ h =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_div_assoc]
    exact mul_mem (V.2.1 c) h

variable {k F} in
theorem mem_regular_iff (ω : Ω[F⁄k]) : ω ∈ regular k F ↔
    (dx k F).liftKaehlerDifferential ω ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.WW (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F) := by
  simp only [regular, Submodule.mem_iInf]
  refine ⟨fun h => .inr fun V => (mem_span_iff_differentialOrder_nonneg V ω).1 (h V.1 ⟨V.2.2, V.2.1⟩),
    fun h w hw => (mem_span_iff_differentialOrder_nonneg (placeEquiv ⟨w, hw⟩) ω).2 ?_⟩
  rcases h with h | h
  · rw [h, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ordw_zero_eq_zero]
  · exact h _

theorem gen_eq_finrank_regular : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F = finrank k (regular k F) := by
  let e := (LinearEquiv.ofBijective _ (bijective_lift_dx k F)).restrictScalars k
  have : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.WW (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F) = (regular k F).map e.toLinearMap :=
    Set.ext (e.surjective.forall.2 fun ω => (mem_regular_iff ω).symm.trans e.injective.mem_set_image.symm)
  rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm, this, Submodule.span_eq, e.finrank_map_eq]

end genus

theorem map_stab {E : Type} [Field E] [Algebra F E] [IsGalois F E] (L : IntermediateField F E)
    [Normal F L] (w : ValuationSubring E) :
    (stab F w).map (AlgEquiv.restrictNormalHom L) = stab F (w.comap (algebraMap L E)) := by
  have key (γ : E ≃ₐ[F] E) (x : L) :
      AlgEquiv.restrictNormalHom L γ x ∈ w.comap (algebraMap L E) ↔ γ x ∈ w := by
    rw [← AlgEquiv.restrictNormalHom_apply]
    rfl
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun γ h x => (key γ x).trans (h x))
    fun σ h => ?_
  obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective E σ
  obtain ⟨τ, hτ⟩ := Places.exists_smul_eq_of_comap_eq (F := L) (V := w.comap (γ : E →+* E)) (W := w)
    (SetLike.ext fun x => (key γ x).symm.trans (h x)) rfl
  refine ⟨γ * τ.symm.restrictScalars F,
    fun x => (Places.mem_smul_iff τ _ x).symm.trans (SetLike.ext_iff.1 hτ x), ?_⟩
  ext x
  rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
  exact congrArg γ (τ.symm.commutes x)

variable [IsAlgClosed k] [CharZero k] [CharZero F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

theorem inertial_of_mem_decomposition {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F} {w : ValuationSubring (AlgebraicClosure F)}
    {σ : SectionsAndComplements.FunctionField₂.Gal F} (hσ : AbsoluteGrothendieck.CurveSurfaceGroup.Ine V w σ) : Inertial w σ := by
  refine ⟨fun x => (hσ.2 x).symm, fun x hx => w.mem_nonunits_iff.2 ?_⟩
  obtain ⟨a, ha⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.fr_res hσ.1 hx
  simpa using w.valuation.map_sub_lt ((AbsoluteGrothendieck.CurveSurfaceGroup.fr_vlt w σ.toRingEquiv hσ.2 _).2 ha) ha

theorem mem_unr_iff_fixed_by_decomposition (S : Set (ValuationSubring F)) (x : AlgebraicClosure F) : x ∈ unr k F S ↔
    ∀ (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) w (σ : SectionsAndComplements.FunctionField₂.Gal F), V.1 ∉ S → AbsoluteGrothendieck.CurveSurfaceGroup.Ine V w σ → σ x = x := by
  rw [unr, IntermediateField.mem_fixedField_iff]
  refine (Subgroup.closure_le (MulAction.stabilizer (SectionsAndComplements.FunctionField₂.Gal F) x)).trans
    ⟨fun h V w σ hV hσ => h ⟨w, ⟨?_, fun a => hσ.1.ge (V.2.1 a)⟩, hσ.1 ▸ hV, inertial_of_mem_decomposition hσ⟩,
      fun h σ ⟨w, hw, hS, hσ⟩ =>
        h ⟨w.comap (algebraMap F _), hw.mem, ?_⟩ w σ hS ⟨rfl, fun z => (hσ.1 z).symm⟩⟩
  · exact fun e => V.2.2 (top_unique fun _ _ => hσ.1.le (e.ge trivial))
  · exact fun e => hw.ne (top_unique fun y _ => Places.mem_of_isAlgebraic (F := F) (V := w)
      (fun a => e.ge (ValuationSubring.mem_top a)) (Algebra.IsAlgebraic.isAlgebraic y))

variable (k) in
theorem isGalois_unramified (S : Set (ValuationSubring F)) : IsGalois F (unr k F S) := by
  suffices Normal F (unr k F S) from {}
  refine IntermediateField.normal_iff_forall_map_le'.2 ?_
  rintro τ _ ⟨x, hx, rfl⟩
  exact (mem_unr_iff_fixed_by_decomposition S _).2 fun V w σ hV hσ =>
    τ.symm_apply_eq.1 ((mem_unr_iff_fixed_by_decomposition S x).1 hx V _ _ hV (AbsoluteGrothendieck.CurveSurfaceGroup.place_inertia_conj hσ τ⁻¹))

theorem curveFundamentalGroup_restrictNormalHom {S : Set (ValuationSubring F)} [IsGalois F (unr k F S)]
    {T : Finset (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F)} (hT : ∀ V, V ∈ T ↔ V.1 ∈ S) :
    AbsoluteGrothendieck.CurveGroupType.IsUnramifiedOutsideGroup T (AlgEquiv.restrictNormalHom (unr k F S)) := by
  have hc := InfiniteGalois.restrictNormalHom_continuous (unr k F S)
  have hker (γ : SectionsAndComplements.FunctionField₂.Gal F) :
      AlgEquiv.restrictNormalHom (unr k F S) γ = 1 ↔ γ ∈ (unr k F S).fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker]
  refine ⟨hc, AlgEquiv.restrictNormalHom_surjective _, fun γ => ⟨fun h N _ hN hI => ?_, fun h => ?_⟩⟩
  · refine (InfiniteGalois.fixingSubgroup_fixedField ⟨N, N.isClosed_of_isOpen hN⟩).le
      (IntermediateField.fixingSubgroup_antitone (fun x hx => ?_) ((hker γ).1 h))
    exact (mem_unr_iff_fixed_by_decomposition S x).2 fun V w σ hV hσ => hx ⟨σ, hI V w σ (mt (hT V).1 hV) hσ⟩
  · by_contra hγ
    obtain ⟨U, hU⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_ne (Ne.symm hγ)
    refine hU (h (U.toSubgroup.comap (AlgEquiv.restrictNormalHom (unr k F S))) inferInstance
      (U.isOpen.preimage hc) fun V w σ hV hσ => ?_) rfl
    exact Subgroup.ker_le_comap _ _
      ((hker σ).2 fun x => (mem_unr_iff_fixed_by_decomposition S x.1).1 x.2 V w σ (mt (hT V).2 hV) hσ)

end Layers.SectionRiemann

open Layers.SectionRiemann in
theorem section_riemannExistence : SectionsAndComplements.FunctionField₂.RiemannExistenceStatement := by
  classical
  intro k F _ _ _ _ _ g r s hk hF hg hs
  obtain ⟨_, _, _⟩ := exists_algebra_ratFunc hF
  obtain rfl : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F = g := (gen_eq_finrank_regular k F).trans (Module.finrank_eq_of_rank_eq hg)
  let S := Set.range fun j => (s j).1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := isGalois_unramified k S
  have hT : AbsoluteGrothendieck.CurveGroupType.Lists (placeEquiv ∘ s) (Finset.univ.image (placeEquiv ∘ s)) :=
    ⟨placeEquiv.injective.comp hs, by simp⟩
  obtain ⟨a, b, c, -, h, hc, -⟩ := AbsoluteGrothendieck.CurveGroupType.curveGroup_typeTheorem_holds k F (SectionsAndComplements.FunctionField₂.FundamentalGroupOutside k F S) r _ _ _ hk hT
    (curveFundamentalGroup_restrictNormalHom fun V => (hT.2 V).trans (exists_congr fun _ => Subtype.ext_iff))
  refine ⟨a, b, c, ⟨h.1, fun P _ _ a' b' c' h' => ?_⟩, fun j => ?_⟩
  · simpa only [funext_iff, Function.comp_apply] using h.2 P a' b' c' h'
  · obtain ⟨w, hw, hI⟩ := hc j
    refine ⟨w.comap (algebraMap (SectionsAndComplements.FunctionField₂.unr k F S) _), hw, .trans ?_ (map_stab _ w)⟩
    exact Subgroup.ext fun σ => (hI σ).symm.trans (exists_congr fun γ => and_congr_left'
      ⟨fun h z => (h.2 z).symm, fun h => ⟨hw, fun z => (h z).symm⟩⟩)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
