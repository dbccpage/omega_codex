import Mathlib

noncomputable section

namespace PadicSections
namespace G

section

variable {L A K : Type} [Field L] [Field A] [Algebra L A] [Field K] [Algebra K A] [Algebra L K]

def restrictScalarsIntermediateField (E : IntermediateField K A)
    (hLK : ∀ y : L, algebraMap K A (algebraMap L K y) = algebraMap L A y) : IntermediateField L A :=
  E.toSubfield.toIntermediateField (fun c => by rw [← hLK]; exact E.algebraMap_mem _)

theorem restrictScalarsIntermediateField_mem (E : IntermediateField K A)
    (hLK : ∀ y : L, algebraMap K A (algebraMap L K y) = algebraMap L A y) (x : A) :
    x ∈ restrictScalarsIntermediateField E hLK ↔ x ∈ E := Iff.rfl

theorem finite_separable_restrictScalarsField (E : IntermediateField K A) [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (hLK : ∀ y : L, algebraMap K A (algebraMap L K y) = algebraMap L A y)
    (F : IntermediateField L A) [FiniteDimensional L F] [Algebra.IsSeparable L F]
    (hF : ∀ x : K, algebraMap K A x ∈ F) (hFs : ∀ y ∈ F, ∃ x : K, algebraMap K A x = y) :
    FiniteDimensional L (restrictScalarsIntermediateField E hLK) ∧ Algebra.IsSeparable L (restrictScalarsIntermediateField E hLK) := by
  have hinjK : Function.Injective (algebraMap K A) := (algebraMap K A).injective
  let f0 : K →+* F :=
    { toFun := fun x => ⟨algebraMap K A x, hF x⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hf0 : Function.Bijective f0 := by
    refine ⟨fun a b hab => hinjK ?_, fun y => ?_⟩
    · have := congrArg (fun z : F => (z : A)) hab
      simpa [f0] using this
    · obtain ⟨x, hx⟩ := hFs (y : A) y.2
      exact ⟨x, by ext; simp [f0, hx]⟩
  let ι : K ≃+* F := RingEquiv.ofBijective f0 hf0
  have hι : (algebraMap L F).comp (RingEquiv.refl L).toRingHom = ι.toRingHom.comp (algebraMap L K) := by
    ext y
    show algebraMap L A y = algebraMap K A (algebraMap L K y)
    rw [hLK]
  have hrK : Module.finrank L K = Module.finrank L F := Algebra.finrank_eq_of_equiv_equiv _ ι hι
  have : FiniteDimensional L K := by
    apply Module.finite_of_finrank_pos
    rw [hrK]
    exact Module.finrank_pos
  have hι' : (algebraMap L K).comp (RingEquiv.refl L) = (ι.symm : F →+* K).comp (algebraMap L F) := by
    ext y
    apply ι.injective
    apply Subtype.ext
    show algebraMap K A (algebraMap L K y) = ((ι (ι.symm (algebraMap L F y)) : F) : A)
    rw [RingEquiv.apply_symm_apply, hLK]
    rfl
  have : Algebra.IsSeparable L K := Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl L) ι.symm hι'
  letI : Algebra L E := ((algebraMap K E).comp (algebraMap L K)).toAlgebra
  have : IsScalarTower L K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional L E := Module.Finite.trans K E
  have : Algebra.IsSeparable L E := Algebra.IsSeparable.trans L K E
  let g : E ≃+* restrictScalarsIntermediateField E hLK :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      map_mul' := fun a b => rfl
      map_add' := fun a b => rfl }
  have hg : (algebraMap L (restrictScalarsIntermediateField E hLK)).comp (RingEquiv.refl L).toRingHom =
      g.toRingHom.comp (algebraMap L E) := by
    ext y
    show algebraMap L A y = algebraMap K A (algebraMap L K y)
    rw [hLK]
  have hr : Module.finrank L E = Module.finrank L (restrictScalarsIntermediateField E hLK) :=
    Algebra.finrank_eq_of_equiv_equiv _ g hg
  refine ⟨?_, Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl L) g hg⟩
  apply Module.finite_of_finrank_pos
  rw [← hr]
  exact Module.finrank_pos

end

end G
end PadicSections

end
