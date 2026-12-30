import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G
open B

variable {k F F₁ : Type} [Field k] [Field F] [Algebra k F] [Field F₁] [Algebra k F₁]
  [Algebra F F₁] [IsScalarTower k F F₁]

theorem fg_top_of_adjoin_simple_eq_top (y : F₁) (hy : IsIntegral F y) (hgen : IntermediateField.adjoin F {y} = ⊤)
    (hF : (⊤ : IntermediateField k F).FG) : (⊤ : IntermediateField k F₁).FG := by
  classical
  obtain ⟨S, hS⟩ := hF
  let φ := IsScalarTower.toAlgHom k F F₁
  refine ⟨insert y (S.image φ), ?_⟩
  set K := IntermediateField.adjoin k (↑(insert y (S.image φ)) : Set F₁)
  have hK : ∀ c : F, algebraMap F F₁ c ∈ K := by
    intro c
    have h1 : φ c ∈ (IntermediateField.adjoin k (S : Set F)).map φ := by
      rw [hS]; exact ⟨c, trivial, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    refine IntermediateField.adjoin.mono k _ _ ?_ h1
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_image] at *
    exact Set.mem_insert_of_mem _ hz
  have hyK : y ∈ K := IntermediateField.subset_adjoin k _ (by simp)
  rw [eq_top_iff]
  intro a ha0
  clear ha0
  have ha : a ∈ Algebra.adjoin F ({y} : Set F₁) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hy.isAlgebraic, hgen]
    trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hyK
  | algebraMap c => exact hK c
  | add x z _ _ hx hz => exact K.add_mem hx hz
  | mul x z _ _ hx hz => exact K.mul_mem hx hz

theorem isAlgebraic_of_adjoin_simple_eq_top (y : F₁) (hy : IsIntegral F y) (hgen : IntermediateField.adjoin F {y} = ⊤) :
    Algebra.IsAlgebraic F F₁ := by
  have : FiniteDimensional F (IntermediateField.adjoin F {y}) :=
    IntermediateField.adjoin.finiteDimensional hy
  rw [hgen] at this
  have : FiniteDimensional F F₁ :=
    (IntermediateField.topEquiv (F := F) (E := F₁)).toLinearEquiv.finiteDimensional
  exact Algebra.IsAlgebraic.of_finite F F₁

theorem isFunField_of_adjoin_simple_eq_top [IsAlgClosed k] (y : F₁) (hy : IsIntegral F y)
    (hgen : IntermediateField.adjoin F {y} = ⊤) (hF : IsFunField k F) : IsFunField k F₁ := by
  obtain ⟨hfg, ⟨x, hx, hal⟩, -⟩ := hF
  refine ⟨fg_top_of_adjoin_simple_eq_top y hy hgen hfg, ⟨algebraMap F F₁ x,
    (transcendental_algebraMap_iff (algebraMap F F₁).injective).2 hx, ?_⟩, ?_⟩
  · have hF1 := isAlgebraic_of_adjoin_simple_eq_top y hy hgen
    set E₀ := IntermediateField.adjoin k ({x} : Set F)
    let φ := IsScalarTower.toAlgHom k F F₁
    have hE : IntermediateField.adjoin k ({algebraMap F F₁ x} : Set F₁) = E₀.map φ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [hE]
    have : Algebra.IsAlgebraic E₀ F₁ := Algebra.IsAlgebraic.trans E₀ F F₁
    refine ⟨fun a => ?_⟩
    refine IsAlgebraic.of_ringHom_of_comp_eq (R := E₀.map φ) (S := E₀) (A := F₁) (B := F₁)
      (f := (IntermediateField.equivMap E₀ φ).symm.toRingEquiv.toRingHom) (g := RingHom.id F₁)
      (Algebra.IsAlgebraic.isAlgebraic a) (IntermediateField.equivMap E₀ φ).symm.surjective
      Function.injective_id ?_
    ext c
    change φ ((IntermediateField.equivMap E₀ φ).symm c : F) = (c : F₁)
    have := congrArg Subtype.val ((IntermediateField.equivMap E₀ φ).apply_symm_apply c)
    rw [← this]
    rfl
  · intro a ha
    exact RingHom.mem_range.mp (minpoly.mem_range_of_degree_eq_one k a
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral)))

end G
end PadicSections
