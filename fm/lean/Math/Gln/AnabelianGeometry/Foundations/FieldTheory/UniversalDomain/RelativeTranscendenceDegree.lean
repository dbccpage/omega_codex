import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ClosureOfCompositum

noncomputable section

namespace PadicSections.G.RelativeTranscendenceDegree

open IntermediateField Cardinal

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem trdeg_rel (L E : IntermediateField K Ω) :
    Algebra.trdeg K ↥(L ⊔ E) = Algebra.trdeg K L + Algebra.trdeg L (adjoin L (E : Set Ω)) := by
  have hr : (adjoin L (E : Set Ω)).restrictScalars K = L ⊔ E := by
    rw [restrictScalars_adjoin_eq_sup, adjoin_self]
  let A := adjoin L (E : Set Ω)
  let e : (A.restrictScalars K) ≃ₐ[K] A :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have : FaithfulSMul L A := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap L A).injective
  rw [← hr, e.trdeg_eq, trdeg_add_eq K L (A := A)]

theorem alg_eq {E G : IntermediateField K Ω} (h : E ≤ G) (hG : ∀ y ∈ G, IsAlgebraic E y) :
    Algebra.trdeg K G = Algebra.trdeg K E := by
  let _ : Algebra E G := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E G Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower K E G := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul E G := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap E G).injective
  have : Algebra.IsAlgebraic E G := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E G Ω) (Subtype.val_injective)).1 (hG x x.2)⟩
  have h0 : Algebra.trdeg E G = 0 := trdeg_eq_zero_iff.2 inferInstance
  rw [← trdeg_add_eq K E (A := G), h0, add_zero]

theorem alg_sup {E F G : IntermediateField K Ω} (hG : ∀ y ∈ G, IsAlgebraic E y) :
    ∀ y ∈ G ⊔ F, IsAlgebraic ↥(E ⊔ F) y := by
  have hle : G ⊔ F ≤ (algebraicClosure ↥(E ⊔ F) Ω).restrictScalars K := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · rw [mem_restrictScalars, mem_algebraicClosure_iff]
      exact PadicSections.G.TranscendenceDegreeOfClosure.alg_mono le_sup_left (hG y hy)
    · rw [mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨y, (le_sup_right : F ≤ E ⊔ F) hy⟩ : ↥(E ⊔ F))
  intro y hy
  have := hle hy
  rw [mem_restrictScalars, mem_algebraicClosure_iff] at this
  exact this

theorem cardinal_add_left_cancel_of_lt_aleph0 {a b c : Cardinal} (ha : a < ℵ₀) (h : a + b = a + c) : b = c :=
  Cardinal.eq_of_add_eq_add_left h ha

end PadicSections.G.RelativeTranscendenceDegree
