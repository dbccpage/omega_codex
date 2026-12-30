import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationUltrapower
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.HomologyField

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
open IntermediateField

namespace Curves
open Polynomial
variable (k L E : Type) [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E] [Algebra L E]
  [IsScalarTower k L E]

theorem trdeg_eq_of_isAlgebraic [Algebra.IsAlgebraic k L] : Algebra.trdeg L E = Algebra.trdeg k E := by
  rw [← trdeg_add_eq k L, trdeg_eq_zero (A := L), zero_add]

theorem isAlgebraic_of_trdeg_eq_one (h : Algebra.trdeg k E = 1) (hL : Algebra.Transcendental k L) :
    Algebra.trdeg k L = 1 ∧ Algebra.IsAlgebraic L E := by
  rw [← trdeg_add_eq k L] at h
  have h1 : Algebra.trdeg k L = 1 :=
    le_antisymm (le_self_add.trans h.le) (Cardinal.one_le_iff_pos.2 (trdeg_pos k L))
  exact ⟨h1, trdeg_eq_zero_iff.1 (Cardinal.add_one_inj.1 (by rw [zero_add, add_comm]; rwa [h1] at h))⟩

attribute [local instance] Polynomial.algebra in
open scoped RatFunc in
theorem finiteDimensional_constants [Algebra.IsAlgebraic k L] [Algebra.EssFiniteType k E]
    (h : Algebra.trdeg k E = 1) : FiniteDimensional k L := by
  obtain ⟨x, hx⟩ := trdeg_ne_zero_iff.1 (h.trans_ne one_ne_zero)
  let : Algebra k[X] E := (aeval x).toAlgebra
  let : Algebra L[X] E := (aeval x).toAlgebra
  have : FaithfulSMul k[X] E :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 hx)
  have : FaithfulSMul L[X] E :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 (hx.extendScalars L))
  have : IsScalarTower k[X] L[X] E := .of_algebraMap_eq fun P => (aeval_map_algebraMap L x P).symm
  have : IsScalarTower k k[X] E := .of_algebraMap_eq fun c => (aeval_C x c).symm
  have : IsScalarTower k (RatFunc k) E := .to₁₃₄ k k[X] _ E
  have := (isAlgebraic_of_trdeg_eq_one k (RatFunc k) E h ⟨_, RatFunc.transcendental_X⟩).2
  have := Algebra.EssFiniteType.of_comp k (RatFunc k) E
  have : FunctionField k E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact FunctionField.finiteDimensional_of_constantExtension E

theorem exists_constants [IsAlgClosure k L] (h : Algebra.trdeg k E = 1) (J : Finset E) {x : E}
    (hJ : x ∈ J) (hx : Transcendental k x) : ∃ (K : IntermediateField k L) (F : IntermediateField K E),
    FiniteDimensional k K ∧ adjoin K (J : Set E) = F ∧ F.toSubfield = (adjoin k (J : Set E)).toSubfield ∧
      Algebra.trdeg K F = 1 ∧ algebraicClosure K F = ⊥ ∧ Algebra.IsAlgebraic F E := by
  let K := (adjoin k (J : Set E)).comap (IsScalarTower.toAlgHom k L E)
  let F := (adjoin k (J : Set E)).toSubfield.toIntermediateField fun c : K => c.2
  have : IsScalarTower k F E := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k F := essFiniteType_iff.2 (fg_adjoin_finset (F := k) J)
  obtain ⟨hF, hE⟩ := isAlgebraic_of_trdeg_eq_one k F E h
    ⟨⟨x, subset_adjoin k _ hJ⟩, fun h => hx (h.algebraMap (A := E))⟩
  refine ⟨K, F, finiteDimensional_constants k K F hF,
    le_antisymm (adjoin_le_iff.2 (subset_adjoin k _)) ?_, rfl,
    (trdeg_eq_of_isAlgebraic k K F).trans hF, bot_unique fun y hy => ?_, hE⟩
  · exact (adjoin_le_iff (T := (adjoin K (J : Set E)).restrictScalars k)).2 (subset_adjoin K _)
  · obtain ⟨c, hc⟩ :=
      (Reduction.Homology.range_eq_setOf_isAlgebraic (IsScalarTower.toAlgHom k L E)).superset
        (((mem_algebraicClosure_iff.1 hy).algebraMap (A := E)).restrictScalars k)
    exact ⟨⟨c, Set.mem_of_eq_of_mem (s := (F : Set E)) hc y.2⟩, Subtype.ext hc⟩

end Curves
open Curves

theorem exists_coordinate {k : Type} [Field k] (C : FieldCurve k) (κ : Type) [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [Algebra κ C.Ω] [IsScalarTower k κ C.Ω] :
    ∃ (_ : Algebra (RatFunc κ) C.Ω) (J : Finset C.Ω), IsScalarTower κ (RatFunc κ) C.Ω ∧
      IsAlgClosure (RatFunc κ) C.Ω ∧ coordinate κ C.Ω ∈ J ∧ adjoin k (J : Set C.Ω) = C.F := by
  classical
  obtain ⟨x, hx⟩ := trdeg_ne_zero_iff.1 (C.trdeg.trans_ne one_ne_zero)
  obtain ⟨J, hJ⟩ := C.fg
  replace hx : Transcendental κ x.1 :=
    ((transcendental_algebraMap_iff (algebraMap C.F C.Ω).injective).2 hx).extendScalars κ
  obtain ⟨f, hf⟩ : ∃ f : RatFunc κ →ₐ[κ] C.Ω, f .X = x :=
    ⟨IsFractionRing.liftAlgHom (transcendental_iff_injective.1 hx),
      (IsFractionRing.lift_algebraMap (transcendental_iff_injective.1 hx) Polynomial.X).trans
        (Polynomial.aeval_X _)⟩
  algebraize [f.toRingHom]
  refine ⟨inferInstance, insert x.1 J, inferInstance, ⟨inferInstance,
    (isAlgebraic_of_trdeg_eq_one κ _ _ ?_ ⟨_, RatFunc.transcendental_X⟩).2⟩,
    Finset.mem_insert.2 (.inl hf), ?_⟩
  · rw [trdeg_eq_of_isAlgebraic k, ← trdeg_add_eq k C.F, C.trdeg, trdeg_eq_zero, add_zero]
  · rw [Finset.coe_insert, Set.insert_eq, adjoin_union, hJ, sup_eq_right, adjoin_simple_le_iff]
    exact x.2

theorem exists_numberField (κ : Type) {Ω : Type} [Field κ] [CharZero κ] [IsAlgClosure ℚ κ] [Field Ω]
    [Algebra κ Ω] [Algebra (RatFunc κ) Ω] [IsScalarTower κ (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (J : Finset Ω) (hJ : coordinate κ Ω ∈ J) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra L κ) (_ : Algebra L Ω)
      (F : IntermediateField L Ω), IsScalarTower L κ Ω ∧ IsAlgClosure L κ ∧ adjoin L (J : Set Ω) = F ∧
      F.toSubfield = Subfield.closure J ∧ Algebra.trdeg L F = 1 ∧ algebraicClosure L F = ⊥ ∧
      Algebra.IsAlgebraic F Ω := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  have := IsLocalization.isAlgebraic (RatFunc κ) (nonZeroDivisors (Polynomial κ))
  have h : Algebra.trdeg ℚ Ω = 1 := by
    rw [← trdeg_eq_of_isAlgebraic ℚ κ, ← trdeg_add_eq κ (RatFunc κ), trdeg_eq_zero (A := Ω),
      ← trdeg_add_eq κ (Polynomial κ), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero, add_zero]
  have hx : Transcendental κ (coordinate κ Ω) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc κ) Ω).injective).2 RatFunc.transcendental_X
  obtain ⟨L, F, _, hF, hclosure, hcurve⟩ := exists_constants ℚ κ Ω h J hJ fun h => hx (h.tower_top κ)
  refine ⟨L, inferInstance, .of_module_finite ℚ L, inferInstance, inferInstance, F, inferInstance,
    ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩, hF, ?_, hcurve⟩
  rw [hclosure, adjoin_toSubfield, Subfield.closure_union, sup_eq_right, Subfield.closure_le]
  rintro _ ⟨q, rfl⟩
  exact SubfieldClass.ratCast_mem _ q

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
