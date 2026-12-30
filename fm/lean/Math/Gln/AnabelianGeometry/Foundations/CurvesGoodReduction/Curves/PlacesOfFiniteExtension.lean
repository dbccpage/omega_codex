import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace PadicSections
namespace V

open B

section Tower

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem nonZeroDivisors_le_comap_aeval {x : F} (hx : Transcendental k x) :
    nonZeroDivisors (Polynomial k) ≤
      (nonZeroDivisors F).comap (Polynomial.aeval x : Polynomial k →ₐ[k] F) := by
  intro p hp
  simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
  intro h
  exact hp ((transcendental_iff_injective.1 hx) (h.trans (map_zero _).symm))

noncomputable def CPBase_lift {x : F} (hx : Transcendental k x) : RatFunc k →ₐ[k] F :=
  RatFunc.liftAlgHom (Polynomial.aeval x) (nonZeroDivisors_le_comap_aeval hx)

theorem CPBase_lift_X {x : F} (hx : Transcendental k x) : CPBase_lift hx RatFunc.X = x := by
  unfold CPBase_lift
  rw [RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X]
  simp

theorem CPBase_findim [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    (hF : IsFunField k F) {x : F} (hX : algebraMap (RatFunc k) F RatFunc.X = x)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) F) :
    FiniteDimensional (RatFunc k) F := by
  let ψ : RatFunc k →ₐ[k] F := IsScalarTower.toAlgHom k (RatFunc k) F
  have hψ : ∀ r, ψ r = algebraMap (RatFunc k) F r := fun r => rfl
  have hEL : (IntermediateField.adjoin k {x}).toSubalgebra ≤ ψ.range := by
    have h1 : IntermediateField.adjoin k {x} ≤ ψ.fieldRange := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨RatFunc.X, hX⟩
    intro y hy
    have := h1 hy
    rw [← AlgHom.fieldRange_toSubalgebra]
    exact this
  let e := AlgEquiv.ofInjectiveField ψ
  let σ : IntermediateField.adjoin k {x} →+* RatFunc k :=
    e.symm.toRingHom.comp (Subalgebra.inclusion hEL).toRingHom
  have hσ : ∀ y, algebraMap (RatFunc k) F (σ y) = (y : F) := by
    intro y
    have h1 : ((e (e.symm (Subalgebra.inclusion hEL y)) : F)) =
        ψ (e.symm (Subalgebra.inclusion hEL y)) := rfl
    rw [AlgEquiv.apply_symm_apply] at h1
    rw [← hψ]
    exact h1.symm
  have hint : ∀ a : F, IsIntegral (RatFunc k) a := by
    intro a
    have h := (halg.isAlgebraic a).ringHom_of_comp_eq σ (RingHom.id F) σ.injective
      (by ext y; simp [hσ])
    exact h.isIntegral
  obtain ⟨S, hS⟩ := hF.1
  have htop : IntermediateField.adjoin (RatFunc k) (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ IntermediateField.adjoin k (S : Set F) := by rw [hS]; trivial
    have hle : IntermediateField.adjoin k (S : Set F) ≤
        (IntermediateField.adjoin (RatFunc k) (S : Set F)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin (RatFunc k) (S : Set F)
    exact hle hy
  have : FiniteDimensional (RatFunc k) (IntermediateField.adjoin (RatFunc k) (S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin (fun a _ => hint a)
  rw [htop] at this
  exact (IntermediateField.topEquiv (F := RatFunc k) (E := F)).toLinearEquiv.finiteDimensional

end Tower


section Bridge

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

omit [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] in
theorem CPBase_unif_iff (V : HPlace k F) (t : F) :
    IsUnif V t ↔ AbsoluteGrothendieck.ResiduesAndForms.C.Res.IsUnif (k := k) (F := F) V t := by
  constructor
  · intro h
    refine ⟨?_, h.1, h.2⟩
    intro h0
    exact Voc_unif_ne_zero V h (by rw [h0, map_zero])
  · intro h
    exact ⟨h.2.1, h.2.2⟩

theorem CPBase_unif (V : HPlace k F) : ∃ t : F, IsUnif V t := by
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm (k := k) (F := F) V
  exact ⟨t, (CPBase_unif_iff V t).2 ht⟩

theorem inL_iff_mem_riemannRochSpace₂ (D : HDiv k F) (f : F) :
    InL D f ↔ f ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL (k := k) (F := F) D := by
  constructor
  · intro h
    by_cases hf : f = 0
    · exact Or.inl hf
    · refine Or.inr fun V => ?_
      obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm (k := k) (F := F) V
      have := (AbsoluteGrothendieck.ClassGroupPTorsion.C.val_le_zpow_iff V ht f (-(D V))).1 (h V t ((CPBase_unif_iff V t).2 ht))
      exact this.resolve_left hf
  · intro h V t ht
    refine (AbsoluteGrothendieck.ClassGroupPTorsion.C.val_le_zpow_iff V ((CPBase_unif_iff V t).1 ht) f (-(D V))).2 ?_
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (h V)

theorem lSp_eq_span_riemannRochSpace (D : HDiv k F) :
    LSp D = Submodule.span k (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL (k := k) (F := F) D) := by
  unfold LSp
  congr 1
  ext f
  exact inL_iff_mem_riemannRochSpace₂ D f

theorem CPBase_div (f : F) (hf : f ≠ 0) : ∃ D : HDiv k F, IsDivOf k F f D :=
  ⟨Finsupp.ofSupportFinite (fun V => AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f) (AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_finite f),
    fun V t ht => AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_spec V ((CPBase_unif_iff V t).1 ht) hf⟩

theorem CPBase_L0 : Module.finrank k (LSp (0 : HDiv k F)) = 1 := by
  rw [lSp_eq_span_riemannRochSpace]
  exact AbsoluteGrothendieck.ClassGroupPTorsion.C.finrank_riemannRochSpace_zero₂

theorem CPBase_inf : Infinite (HPlace k F) := AbsoluteGrothendieck.ClassGroupPTorsion.C.infinite_place₃

omit [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] in
theorem CPBase_deg (hdeg : ∀ V : HPlace k F, V.deg = 1) (D : HDiv k F) :
    HDiv.deg D = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg (k := k) (F := F) D := by
  unfold HDiv.deg AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg
  exact Finsupp.sum_congr (fun V _ => by rw [hdeg V]; simp)

theorem CPBase_genus (hdeg : ∀ V : HPlace k F, V.deg = 1) : ∃ g : ℕ, IsGenus k F g := by
  obtain ⟨g, hg, -⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.rrs k F
  refine ⟨g, fun D => ⟨?_, ?_⟩, ?_⟩
  · rw [lSp_eq_span_riemannRochSpace]
    exact AbsoluteGrothendieck.ClassGroupPTorsion.C.finiteDimensional_riemannRochSpace₃ D
  · rw [lSp_eq_span_riemannRochSpace, CPBase_deg hdeg]
    exact hg.1 D
  · obtain ⟨D, hD⟩ := hg.2
    refine ⟨(show HDiv k F from D), ?_⟩
    rw [lSp_eq_span_riemannRochSpace, CPBase_deg hdeg]
    exact hD

end Bridge

def FormsRankOne : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → Module.finrank F (KaehlerDifferential k F) = 1

theorem CPBase_main (hD1 : PlacesHaveDegreeOne.{0}) (hOm : FormsRankOne) : CurveBasicProperties.{0} := by
  intro k F _ _ _ _ hF
  obtain ⟨x, hx, halg⟩ := hF.2.1
  let _ : Algebra (RatFunc k) F := (CPBase_lift hx).toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) F :=
    IsScalarTower.of_algebraMap_eq (fun c => ((CPBase_lift hx).commutes c).symm)
  have : FiniteDimensional (RatFunc k) F := CPBase_findim hF (CPBase_lift_X hx) halg
  exact ⟨CPBase_genus (hD1 k F hF), CPBase_unif, CPBase_div, CPBase_L0, CPBase_inf, hD1 k F hF,
    hOm k F hF⟩

end V
end PadicSections
