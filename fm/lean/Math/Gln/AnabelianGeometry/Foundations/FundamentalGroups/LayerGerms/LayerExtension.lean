import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerInduction.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.DegreeInvariance

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

section One
variable (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l j : ℕ)
  (S : Set (HPlace K F))

abbrev frattiniLayerSuccExtension : IntermediateField (FrattiniLayerField K F E l j S) (twT K F E l S) :=
  IntermediateField.extendScalars (frattiniLayerField_le_succ K F E l j S)

def succLayerEquivExtension : FrattiniLayerField K F E l (j + 1) S ≃ₐ[F] frattiniLayerSuccExtension K F E l j S where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

instance k5_galF : IsGalois F (FrattiniLayerField K F E l (j + 1) S) := by
  haveI := isGalois_tower_field K F E l S
  infer_instance

theorem isGalois_frattiniLayerSuccExtension : IsGalois (FrattiniLayerField K F E l j S) (frattiniLayerSuccExtension K F E l j S) := by
  haveI : IsGalois F (frattiniLayerSuccExtension K F E l j S) := IsGalois.of_algEquiv (succLayerEquivExtension K F E l j S)
  exact IsGalois.tower_top_of_isGalois F (FrattiniLayerField K F E l j S) (frattiniLayerSuccExtension K F E l j S)

end One

section Two
variable (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l j : ℕ)
  (S : Set (HPlace K F))

theorem fdeg_map_algEquiv {K E1 E2 : Type} [Field K] [Field E1] [Field E2] [Algebra K E1] [Algebra K E2]
    (e : E1 ≃ₐ[K] E2) (x : E1) : functionDegree₂ K E2 (e x) = functionDegree₂ K E1 x := by
  unfold functionDegree₂
  let K0 := IntermediateField.adjoin K ({x} : Set E1)
  have hE' : IntermediateField.adjoin K ({e x} : Set E2) = K0.map (e : E1 →ₐ[K] E2) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [hE']
  exact (Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K0 (e : E1 →ₐ[K] E2)).toRingEquiv
      e.toRingEquiv (by ext a; rfl)).symm

abbrev k5AlgK : Algebra K (frattiniLayerSuccExtension K F E l j S) :=
  ((algebraMap (FrattiniLayerField K F E l j S) (frattiniLayerSuccExtension K F E l j S)).comp
    ((algebraMap F (FrattiniLayerField K F E l j S)).comp (algebraMap K F))).toAlgebra

theorem mdeg_layer_extension (y : twT K F E l S) (hy : y ∈ FrattiniLayerField K F E l (j + 1) S) :
    letI := k5AlgK K F E l j S
    layerDegree₂ K F E l (j + 1) S y = functionDegree₂ K (frattiniLayerSuccExtension K F E l j S) ⟨y, hy⟩ := by
  letI := k5AlgK K F E l j S
  unfold layerDegree₂
  rw [dif_pos hy]
  letI : Algebra K (FrattiniLayerField K F E l (j + 1) S) :=
    ((algebraMap F (FrattiniLayerField K F E l (j + 1) S)).comp (algebraMap K F)).toAlgebra
  let e : FrattiniLayerField K F E l (j + 1) S ≃ₐ[K] frattiniLayerSuccExtension K F E l j S :=
    { succLayerEquivExtension K F E l j S with commutes' := fun _ => rfl }
  exact (fdeg_map_algEquiv e ⟨y, hy⟩).symm

end Two

section Three
variable (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l j : ℕ)
  (S : Set (HPlace K F))

theorem layerDegree_succ_eq_finrank_mul (y : twT K F E l S) (hy : y ∈ FrattiniLayerField K F E l j S) :
    layerDegree₂ K F E l (j + 1) S y = Module.finrank (FrattiniLayerField K F E l j S) (frattiniLayerSuccExtension K F E l j S) * layerDegree₂ K F E l j S y := by
  have hy1 : y ∈ FrattiniLayerField K F E l (j + 1) S := frattiniLayerField_le_succ K F E l j S hy
  rw [mdeg_layer_extension K F E l j S y hy1]
  letI := k5AlgK K F E l j S
  letI : Algebra K (FrattiniLayerField K F E l j S) := ((algebraMap F (FrattiniLayerField K F E l j S)).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K (FrattiniLayerField K F E l j S) (frattiniLayerSuccExtension K F E l j S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := fdeg_algebraMap_eq_finrank_mul_fdeg (k := K) (F := FrattiniLayerField K F E l j S) (E := frattiniLayerSuccExtension K F E l j S) ⟨y, hy⟩
  have h2 : layerDegree₂ K F E l j S y = functionDegree₂ K (FrattiniLayerField K F E l j S) ⟨y, hy⟩ := by
    unfold layerDegree₂; rw [dif_pos hy]
  rw [h2, ← h]
  rfl

theorem layerDegree_succ_algEquiv_apply (σ : frattiniLayerSuccExtension K F E l j S ≃ₐ[FrattiniLayerField K F E l j S] frattiniLayerSuccExtension K F E l j S) (z : frattiniLayerSuccExtension K F E l j S) :
    layerDegree₂ K F E l (j + 1) S ((σ z : frattiniLayerSuccExtension K F E l j S) : twT K F E l S) =
      layerDegree₂ K F E l (j + 1) S (z : twT K F E l S) := by
  rw [mdeg_layer_extension K F E l j S _ (σ z).2, mdeg_layer_extension K F E l j S _ z.2]
  letI := k5AlgK K F E l j S
  letI : Algebra K (FrattiniLayerField K F E l j S) := ((algebraMap F (FrattiniLayerField K F E l j S)).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K (FrattiniLayerField K F E l j S) (frattiniLayerSuccExtension K F E l j S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact fdeg_aut_apply (σ.restrictScalars K) z

theorem finrank_frattiniLayerSuccExtension_le (h : FiniteDimensional F (FrattiniLayerField K F E l (j + 1) S)) :
    FiniteDimensional (FrattiniLayerField K F E l j S) (frattiniLayerSuccExtension K F E l j S) ∧
      Module.finrank (FrattiniLayerField K F E l j S) (frattiniLayerSuccExtension K F E l j S) ≤ Module.finrank F (FrattiniLayerField K F E l (j + 1) S) := by
  haveI : FiniteDimensional F (frattiniLayerSuccExtension K F E l j S) := LinearEquiv.finiteDimensional (succLayerEquivExtension K F E l j S).toLinearEquiv
  haveI : FiniteDimensional (FrattiniLayerField K F E l j S) (frattiniLayerSuccExtension K F E l j S) :=
    Module.Finite.of_restrictScalars_finite F _ _
  haveI : FiniteDimensional F (FrattiniLayerField K F E l j S) := FiniteDimensional.left F (FrattiniLayerField K F E l j S) (frattiniLayerSuccExtension K F E l j S)
  refine ⟨inferInstance, ?_⟩
  haveI : Module.Free (FrattiniLayerField K F E l j S) (frattiniLayerSuccExtension K F E l j S) := Module.Free.of_divisionRing _ _
  rw [(succLayerEquivExtension K F E l j S).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank F (FrattiniLayerField K F E l j S)]
  exact Nat.le_mul_of_pos_left _ Module.finrank_pos

theorem algEquiv_eq_one_of_fixes_layer_generators₂ {R : ℕ} (ys : Fin R → twT K F E l S) (hys : ∀ t, ys t ∈ FrattiniLayerField K F E l (j + 1) S)
    (hgen : FrattiniLayerField K F E l (j + 1) S =
      IntermediateField.adjoin F ((FrattiniLayerField K F E l j S : Set (twT K F E l S)) ∪ Set.range ys))
    (σ : frattiniLayerSuccExtension K F E l j S ≃ₐ[FrattiniLayerField K F E l j S] frattiniLayerSuccExtension K F E l j S)
    (hσ : ∀ t, σ ⟨ys t, hys t⟩ = ⟨ys t, hys t⟩) : σ = 1 := by
  have hS : frattiniLayerSuccExtension K F E l j S = IntermediateField.adjoin (FrattiniLayerField K F E l j S) (Set.range ys) := by
    ext x
    rw [IntermediateField.mem_extendScalars]
    have h1 : FrattiniLayerField K F E l j S ≤ IntermediateField.adjoin F ((FrattiniLayerField K F E l j S : Set (twT K F E l S)) ∪ Set.range ys) :=
      hgen ▸ frattiniLayerField_le_succ K F E l j S
    have h2 := IntermediateField.extendScalars_adjoin h1
    have h3 : x ∈ IntermediateField.adjoin (FrattiniLayerField K F E l j S) ((FrattiniLayerField K F E l j S : Set (twT K F E l S)) ∪ Set.range ys) ↔
        x ∈ IntermediateField.adjoin F ((FrattiniLayerField K F E l j S : Set (twT K F E l S)) ∪ Set.range ys) := by
      rw [← h2]; exact IntermediateField.mem_extendScalars h1
    refine (SetLike.ext_iff.1 hgen x).trans (h3.symm.trans ?_)
    symm
    constructor
    · intro hx
      exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right hx
    · intro hx
      refine (IntermediateField.adjoin_le_iff.2 ?_) hx
      rintro z (hz | hz)
      · exact IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : FrattiniLayerField K F E l j S)
      · exact IntermediateField.subset_adjoin _ _ hz
  have hφ : ((frattiniLayerSuccExtension K F E l j S).val.comp σ.toAlgHom) = (frattiniLayerSuccExtension K F E l j S).val := by
    refine IntermediateField.algHom_ext_of_eq_adjoin (FrattiniLayerField K F E l j S) hS ?_
    rintro x ⟨t, rfl⟩
    have := hσ t
    simp only [AlgHom.comp_apply, IntermediateField.val_mk]
    exact congrArg Subtype.val this
  ext z
  have := congrArg (fun φ => φ z) hφ
  exact congrArg Subtype.val this

end Three
end UltralimitFunctionField
end G
end PadicSections
