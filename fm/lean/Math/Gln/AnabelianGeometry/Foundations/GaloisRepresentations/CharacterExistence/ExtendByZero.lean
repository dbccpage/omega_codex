import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.GoodValuation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.Embedding
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.OpenNormalSubgroup

noncomputable section

namespace PadicSections
namespace G
namespace ExtendPartialHom

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem clChar (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] : CharP (Cl K) p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p

theorem exists_good (hR : DensityEvaluationRootConditions p l D) (i : ℕ) : ∃ u, GoodEvaluation.Good p D i u := by
  obtain ⟨S, hS, hG⟩ := GoodEvaluation.aa hR.2.2.1 i
  obtain ⟨u, hu, hb, -⟩ := hR.1.2.2 ⊤ (by simp) inferInstance 1 S hS
  exact ⟨u, hG u hu hb⟩

theorem p_nonunit [CharP (Cl K) p] (hR : DensityEvaluationRootConditions p l D) :
    ¬ IsUnit ((p : ℕ) : Subring.closure (algebraicConstants p D)) := by
  intro h
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
  have h1 : ((p : ℕ) : D.Om) * (b : D.Om) = 1 := by
    have := congrArg Subtype.val hb
    simpa using this
  obtain ⟨i, hi⟩ := hR.2.2.1.2.1 (b : D.Om)
  obtain ⟨u, hG⟩ := exists_good hR i
  have h2 := congrArg (D.ev i u) h1
  rw [PartialRingHom.map_mul (GoodEvaluation.partialHom_of_good hG) (natCast_mem _ p) hi, PartialRingHom.map_natCast
    (GoodEvaluation.partialHom_of_good hG), CharP.cast_eq_zero, zero_mul, hG.1] at h2
  exact zero_ne_one h2

open Classical in
def ext {Om F : Type} [Field Om] [Field F] (A : Subring Om) (φ : A →+* F) (x : Om) : F :=
  if h : x ∈ A then φ ⟨x, h⟩ else 0

theorem ext_mem {Om F : Type} [Field Om] [Field F] {A : Subring Om} (φ : A →+* F) {x : Om}
    (h : x ∈ A) : ext A φ x = φ ⟨x, h⟩ := by
  unfold ext; rw [dif_pos h]

theorem isRingHomOn_ext {Om F : Type} [Field Om] [Field F] (A : Subring Om) (φ : A →+* F) :
    PartialRingHom.IsRingHomOn₂ A (ext A φ) := by
  refine ⟨?_, fun x hx y hy => ⟨?_, ?_⟩⟩
  · rw [ext_mem φ A.one_mem]; exact map_one φ
  · rw [ext_mem φ (A.add_mem hx hy), ext_mem φ hx, ext_mem φ hy, ← map_add]; rfl
  · rw [ext_mem φ (A.mul_mem hx hy), ext_mem φ hx, ext_mem φ hy, ← map_mul]; rfl

end ExtendPartialHom
end G
end PadicSections
