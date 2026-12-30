import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.FiniteExtensionRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.OpenSubgroupCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.InertiaImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.QuadraticConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Places

namespace AbsoluteGrothendieck.CurveGroupType.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsScalarTower (RatFunc k) M Ω] [IsGalois M Ω] [IsGalois (RatFunc k) Ω]
  [IsAlgClosed Ω]

theorem isOpen_normalCore_and_index_pos {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (H : Subgroup G)
    (hH : IsOpen (H : Set G)) : IsOpen (H.normalCore : Set G) ∧ 0 < H.normalCore.index := by
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen hH)),
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩

theorem mem_of_stabilises_of_unramified {O : ValuationSubring Ω} {V0 : Place k (RatFunc k)} {V : Place k M}
    (h0 : O.comap (algebraMap (RatFunc k) Ω) = V0.1) (h : O.comap (algebraMap M Ω) = V.1) {t : RatFunc k}
    (ht0 : IsUnif V0 t) (ht : IsUnif V (algebraMap (RatFunc k) M t)) (H : Subgroup (Ω ≃ₐ[RatFunc k] Ω))
    (hH : IsOpen (H : Set (Ω ≃ₐ[RatFunc k] Ω))) (hM : ∀ γ : Ω ≃ₐ[M] Ω, γ.restrictScalars (RatFunc k) ∈ H)
    {δ : Ω ≃ₐ[RatFunc k] Ω} (hδ : stabilisesValuationRing O δ) : δ ∈ H := by
  obtain ⟨ho, hn⟩ := isOpen_normalCore_and_index_pos H hH
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc k) Ω t) hn
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hr
    exact (map_ne_zero_iff _ (algebraMap (RatFunc k) Ω).injective).2 ht0.1 hr.symm
  obtain ⟨ν, ζ, -, h2, -, h4⟩ := stabiliser_cyclic_mod_open_subgroup h0 ht0 H hH hn hr
  obtain ⟨μ, ξ, g1, g2, g3, -⟩ := stabiliser_cyclic_mod_open_subgroup h ht ⊤ isOpen_univ hn (hr.trans (IsScalarTower.algebraMap_apply _ M Ω t))
  obtain ⟨j, j1, j2⟩ := h4 (μ.restrictScalars (RatFunc k)) g1
  obtain ⟨i, i1, -⟩ := h4 δ hδ
  have e1 : ξ = ζ ^ j := eq_of_algebraMap_mul_eq hr0 (g3.symm.trans j2)
  have e2 : j.Coprime H.normalCore.index := (h2.pow_iff_coprime hn j).1 (e1 ▸ g2)
  have e3 : ν ^ j ∈ H := (H.mul_mem_cancel_left (H.inv_mem (hM μ))).1 j1
  have e4 : ν ^ H.normalCore.index ∈ H := H.normalCore_le (H.normalCore.pow_index_mem ν)
  have e5 : ν ∈ H := by
    have e6 : ν ^ ((j.gcd H.normalCore.index : ℕ) : ℤ) ∈ H := by
      rw [Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      exact H.mul_mem (H.zpow_mem e3 _) (H.zpow_mem e4 _)
    rwa [e2.gcd_eq_one, Nat.cast_one, zpow_one] at e6
  exact H.inv_mem_iff.1 ((H.mul_mem_cancel_right (H.pow_mem e5 i)).1 i1)

theorem mem_geometricGroup_ratFunc (δ : Ω ≃ₐ[RatFunc k] Ω) : δ ∈ LocalLinesDensityOne.Geo k Ω := fun z hz => by
  obtain ⟨c, rfl⟩ := minpoly.degree_eq_one_iff.mp
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hz.isIntegral))
  exact algEquiv_fixes_constant δ c

theorem algebraMap_X_sub_C_ratFunc (a : k) : algebraMap k[X] (RatFunc k) (X - C a) = RatFunc.X - RatFunc.C a := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem algebraMap_ratFunc_X_sub_C (a : k) : algebraMap (RatFunc k) Ω (RatFunc.X - RatFunc.C a) =
    algebraMap (RatFunc k) Ω RatFunc.X - algebraMap k Ω a := by
  rw [map_sub, IsScalarTower.algebraMap_apply k (RatFunc k) Ω, RatFunc.algebraMap_eq_C]

theorem liesOver_X_sub_C_iff_mem_nonunits {O : ValuationSubring Ω} {V : Place k M} (h : O.comap (algebraMap M Ω) = V.1) (a : k) :
    LiesOver V (X - C a) ↔ algebraMap (RatFunc k) Ω RatFunc.X - algebraMap k Ω a ∈ O.nonunits := by
  unfold LiesOver
  rw [← h, comap_valuation_lt_one_iff₆, ← IsScalarTower.algebraMap_apply, algebraMap_X_sub_C_ratFunc, algebraMap_ratFunc_X_sub_C, ValuationSubring.mem_nonunits_iff]

theorem index_range_restrictScalarsHom_eq_finrank : ((AlgEquiv.restrictScalarsHom (RatFunc k) : (Ω ≃ₐ[M] Ω) →* (Ω ≃ₐ[RatFunc k] Ω)).range).index =
    Module.finrank (RatFunc k) M := by
  let φ := IsScalarTower.toAlgHom (RatFunc k) M Ω
  have h1 : (AlgEquiv.restrictScalarsHom (RatFunc k) : (Ω ≃ₐ[M] Ω) →* (Ω ≃ₐ[RatFunc k] Ω)).range =
      φ.fieldRange.fixingSubgroup := by
    ext δ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro ⟨γ, rfl⟩ _ ⟨z, rfl⟩
      exact γ.commutes z
    · intro h
      exact ⟨AlgEquiv.ofRingEquiv (f := δ.toRingEquiv) fun z => h _ ⟨z, rfl⟩, AlgEquiv.ext fun _ => rfl⟩
  rw [h1, ← IntermediateField.finrank_eq_fixingSubgroup_index]
  exact (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finrank_eq.symm

end
end AbsoluteGrothendieck.CurveGroupType.Cv
