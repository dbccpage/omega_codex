import Gln.AnabelianGeometry.PadicSection.RationalPoint.ConfigurationDefs
import Gln.AnabelianGeometry.PadicSection.RationalPoint.ConfigurationGenus
import Gln.AnabelianGeometry.PadicSection.Basic.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Config
open SectionsAndComplements.FunctionField₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine FixesMaxProPUnramifiedExtension)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {X : Curve p}

section
variable {K : Type} [Field K] [Algebra X.k K] [Algebra K X.geometric]
  [IsScalarTower X.k K X.geometric] [Algebra.IsAlgebraic X.k K]

variable (K) in
theorem isPlace_iff_exists_comap_eq (w : ValuationSubring X.Ω) :
    IsPlace X.k w ↔ ∃ η : Place K X.geometric, w.comap (algebraMap X.geometric X.Ω) = η.1 := by
  have : IsScalarTower X.k X.geometric X.Ω := .of_algebraMap_eq fun _ => rfl
  rw [← isPlace_comap_iff (F := X.geometric) w]
  refine ⟨fun h => ⟨⟨_, fun c => ?_, h.ne⟩, rfl⟩, fun ⟨η, h⟩ => h ▸ ⟨η.2.2, fun c => ?_⟩⟩
  · exact h.mem_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  · rw [IsScalarTower.algebraMap_apply X.k K]
    exact η.2.1 _

theorem mem_proKernel_iff_exists (C : Set (ValuationSubring X.Ω)) (S : Finset (Place K X.geometric))
    (hC : ∀ (w : ValuationSubring X.Ω) (η : Place K X.geometric),
      w.comap (algebraMap X.geometric X.Ω) = η.1 → (w ∈ C ↔ η ∈ S)) (σ : X.Galois) :
    σ ∈ proKernel X C ↔ ∃ δ : X.Ω ≃ₐ[X.geometric] X.Ω, FixesMaxProPUnramifiedExtension p S δ ∧ δ.restrictScalars X.F = σ := by
  let e := X.geometric.fixingSubgroupEquiv.symm
  have he : Continuous e := continuous_induced_rng.2
    (AbsoluteGrothendieck.CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun x z => (AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq z (x z)).mem_nhds rfl)
  have hS (δ : X.Ω ≃ₐ[X.geometric] X.Ω) :
      FixesMaxProPUnramifiedExtension p S δ ↔ δ ∈ proPKernel p {δ | ∃ η w, η ∉ S ∧ Ine η w δ} := by
    rw [mem_proPKernel]
    exact forall₄_congr fun N _ _ _ => imp_congr_left
      ⟨fun h δ ⟨η, w, hη, hw⟩ => h η w δ hη hw, fun h η w δ hη hw => h ⟨η, w, hη, hw⟩⟩
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨e.symm σ, (hS _).2 (map_mem_proPKernel e.symm.toMonoidHom
      (he.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)) ?_ hσ), rfl⟩
    rintro τ ⟨w, hwC, hw, hτ⟩
    obtain ⟨η, hη⟩ := (isPlace_iff_exists_comap_eq K w).1 hw
    exact ⟨η, w, mt (hC w η hη).2 hwC, hη, fun z => (hτ.1 z).symm⟩
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨e δ, map_mem_proPKernel e.toMonoidHom he ?_ ((hS δ).1 hδ), rfl⟩
    rintro τ ⟨η, w, hηS, hη, hτ⟩
    have hw := (isPlace_iff_exists_comap_eq K w).2 ⟨η, hη⟩
    exact ⟨w, mt (hC w η hη).1 hηS, hw,
      (Curve.inertial_iff hw).2 ⟨Curve.smul_eq_iff_forall.2 fun z => (hτ z).symm, (e τ).2⟩⟩

end

theorem exists_isModel (B : Constants X) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (Qb p)) M)
      (_ : FiniteDimensional (RatFunc (Qb p)) M) (_ : Algebra (Qb p) M)
      (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (_ : Algebra M X.Ω) (_ : IsAlgClosure M X.Ω)
      (_ : Algebra X.F M) (_ : IsScalarTower X.F M X.Ω) (_ : Normal X.F M),
      IsModel M (B.Γ.subtype.comp B.res) ∧ 2 ≤ gen (Qb p) M ∧
      (∀ w : ValuationSubring X.Ω, IsPlace X.k w →
        ∃ η : Place (Qb p) M, w.comap (algebraMap M X.Ω) = η.1) ∧
      ∀ (C : Set (ValuationSubring X.Ω)) (S : Finset (Place (Qb p) M)),
        (∀ (w : ValuationSubring X.Ω) (η : Place (Qb p) M), w.comap (algebraMap M X.Ω) = η.1 →
          (w ∈ C ↔ η ∈ S)) →
        ∀ σ, σ ∈ proKernel X C ↔ ∃ δ : X.Ω ≃ₐ[M] X.Ω, FixesMaxProPUnramifiedExtension p S δ ∧ δ.restrictScalars X.F = σ := by
  have halg (c : Qb p) : IsAlgebraic X.k (B.ι c) := (B.isAlgebraic_iff _).2 ⟨c, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : X.k →+* Qb p, ∀ c, B.ι (κ c) = algebraMap X.k X.Ω c :=
    ⟨B.ι.rangeRestrictFieldEquiv.symm.toRingHom.comp ((algebraMap X.k X.Ω).codRestrict B.ι.fieldRange
      fun c => (B.isAlgebraic_iff _).1 (isAlgebraic_algebraMap c)),
      fun c => B.ι.rangeRestrictFieldEquiv_apply_symm_apply _⟩
  let : Algebra X.k (Qb p) := κ.toAlgebra
  let : Algebra (Qb p) X.geometric :=
    (B.ι.codRestrict X.geometric fun c => Curve.mem_geometric_of_isAlgebraic (halg c)).toAlgebra
  have : IsScalarTower X.k (Qb p) X.geometric := .of_algebraMap_eq fun c => Subtype.ext (hκ c).symm
  have : Algebra.IsAlgebraic X.k (Qb p) :=
    ⟨fun c => (isAlgebraic_algHom_iff ⟨B.ι, hκ⟩ B.ι.injective).1 (halg c)⟩
  have hgen : IntermediateField.adjoin X.F (Set.range (algebraMap (Qb p) X.geometric)) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    exact congrArg (IntermediateField.adjoin X.F) (Set.ext fun a => (B.isAlgebraic_iff a).symm)
  obtain ⟨_, _, _⟩ := exists_algebra_ratFunc X.isCurve hgen
  refine ⟨X.geometric, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨inferInstance, inferInstance⟩, inferInstance, inferInstance, inferInstance,
    ⟨continuous_subtype_val.comp B.continuous, ?_, fun γ c => (B.ι_res γ c).symm, fun γ => ?_⟩,
    two_le_gen _ _ X.isCurve X.two_le_genus, fun w => (isPlace_iff_exists_comap_eq _ w).1,
    mem_proKernel_iff_exists⟩
  · rw [MonoidHom.coe_range, MonoidHom.coe_comp, B.surjective.range_comp]
    simpa using B.isOpen
  · rw [MonoidHom.comp_apply, map_eq_one_iff _ B.Γ.subtype_injective, ← MonoidHom.mem_ker, B.ker]
    exact ⟨fun h => ⟨X.geometric.fixingSubgroupEquiv ⟨γ, h⟩, rfl⟩,
      fun ⟨δ, h⟩ => h ▸ (X.geometric.fixingSubgroupEquiv.symm δ).2⟩

end MainClauses.AnabelianReciprocity.PadicSection.Point.Config
