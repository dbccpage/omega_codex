import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.RationalFunctionGaloisGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.PlaceDeterminedByFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.RootSystemsTransitive
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra (RatFunc (Qb p)) Ω] [IsScalarTower (RatFunc (Qb p)) M Ω]

theorem exists_restrict_of_fixes_primitive_element (T : Ω →+* Ω) (σ : padicAbsGaloisGroup p)
    (hT : ∀ g, T (algebraMap (RatFunc (Qb p)) Ω g) = algebraMap (RatFunc (Qb p)) Ω (ratFuncConstantMap σ g))
    (hy : T (algebraMap M Ω (functionFieldPowerBasis (Qb p) M).gen) = algebraMap M Ω (functionFieldPowerBasis (Qb p) M).gen) :
    ∃ a : M →+* M, (∀ z, T (algebraMap M Ω z) = algebraMap M Ω (a z)) ∧
      ∀ c, a (algebraMap (Qb p) M c) = algebraMap (Qb p) M (σ c) := by
  have hi := (algebraMap M Ω).injective
  have h : ∀ z : M, ∃ z', T (algebraMap M Ω z) = algebraMap M Ω z' := by
    intro z
    have hz : z ∈ Algebra.adjoin (RatFunc (Qb p)) {(functionFieldPowerBasis (Qb p) M).gen} := by
      rw [(functionFieldPowerBasis (Qb p) M).adjoin_gen_eq_top]; trivial
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact ⟨x, by rw [hx]; exact hy⟩
    | algebraMap g =>
      exact ⟨algebraMap _ M (ratFuncConstantMap σ g), by
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hT]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, map_add, ha, hb]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [map_mul, map_mul, map_mul, ha, hb]⟩
  choose a ha using h
  refine ⟨⟨⟨⟨a, hi ?_⟩, fun x y => hi ?_⟩, hi ?_, fun x y => hi ?_⟩, ha, fun c => hi ?_⟩
  · rw [← ha, map_one, map_one]
  · simp only [map_mul, ← ha]
  · simp only [map_zero, ← ha]
  · simp only [map_add, ← ha]
  · show algebraMap M Ω (a _) = _
    rw [← ha, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M,
      IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M Ω, hT, sR_C]

theorem preserves_place_of_fixes_finite_set (Ω : Type) [Field Ω] [Algebra M Ω] [Algebra (RatFunc (Qb p)) Ω] [IsScalarTower (RatFunc (Qb p)) M Ω]
    (W : Place (Qb p) M) : ∃ Z : Set Ω, Z.Finite ∧ ∀ (T : Ω →+* Ω) (σ : padicAbsGaloisGroup p),
    (∀ g, T (algebraMap (RatFunc (Qb p)) Ω g) = algebraMap (RatFunc (Qb p)) Ω (ratFuncConstantMap σ g)) →
    (∀ z ∈ Z, T z = z) → (∀ z : M, ∃ z' : M, T (algebraMap M Ω z) = algebraMap M Ω z') ∧
      ∀ z z' : M, T (algebraMap M Ω z) = algebraMap M Ω z' → (z ∈ W.1 ↔ z' ∈ W.1) := by
  obtain ⟨Z, hZ, h⟩ := exists_finite_set_determining_place W
  refine ⟨algebraMap M Ω '' insert (functionFieldPowerBasis (Qb p) M).gen Z, (hZ.insert _).image _, fun T σ hT hf => ?_⟩
  obtain ⟨a, ha, hc⟩ := exists_restrict_of_fixes_primitive_element (M := M) T σ hT (hf _ ⟨_, Set.mem_insert _ _, rfl⟩)
  refine ⟨fun z => ⟨_, ha z⟩, fun z z' hz => ?_⟩
  rw [← (algebraMap M Ω).injective ((ha z).symm.trans hz)]
  exact h a (fun c => ⟨_, hc c⟩) (fun w hw => (algebraMap M Ω).injective
    ((ha w).symm.trans (hf _ ⟨w, Set.mem_insert_of_mem _ hw, rfl⟩))) z

def geometricGaloisInclusion₂ (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (Qb p)) M] [Algebra (RatFunc (Qb p)) Ω]
    [IsScalarTower (RatFunc (Qb p)) M Ω] (δ : Ω ≃ₐ[M] Ω) : Ω ≃ₐ[padicRatFuncSubfield p] Ω :=
  AlgEquiv.ofRingEquiv (f := δ.toRingEquiv) fun f => by
    show δ (algebraMap (RatFunc (Qb p)) Ω f.1) = algebraMap (RatFunc (Qb p)) Ω f.1
    rw [IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M Ω, δ.commutes]

theorem isOpen_fixingSubgroup_of_finite_set {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L] {Z : Set L} (hZ : Z.Finite) :
    IsOpen ((fixingSubgroup (L ≃ₐ[K] L) Z : Subgroup (L ≃ₐ[K] L)) : Set (L ≃ₐ[K] L)) := by
  have : ((fixingSubgroup (L ≃ₐ[K] L) Z : Subgroup (L ≃ₐ[K] L)) : Set (L ≃ₐ[K] L)) =
      ⋂ z ∈ Z, {σ : L ≃ₐ[K] L | σ z = z} := by
    ext σ
    simp [mem_fixingSubgroup_iff]
  rw [this]
  exact hZ.isOpen_biInter fun z _ => open_eval z (fun w => w = z)

theorem isClosed_fixingSubgroup_set {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L] (Z : Set L) :
    IsClosed ((fixingSubgroup (L ≃ₐ[K] L) Z : Subgroup (L ≃ₐ[K] L)) : Set (L ≃ₐ[K] L)) := by
  have : ((fixingSubgroup (L ≃ₐ[K] L) Z : Subgroup (L ≃ₐ[K] L)) : Set (L ≃ₐ[K] L)) =
      ⋂ z ∈ Z, {σ : L ≃ₐ[K] L | σ z = z} := by
    ext σ
    simp [mem_fixingSubgroup_iff]
  rw [this]
  exact isClosed_biInter fun z _ => isClosed_setOf_algEquiv_apply z (fun w => w = z)

end
end AbsoluteGrothendieck.CurveSurfaceGroup
