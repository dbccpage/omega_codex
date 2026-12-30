import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.ClosureTransport.FixingGroups
import Gln.AnabelianGeometry.Foundations.Statements.CanonicalModel.Basic
noncomputable section
open Classical NumberField
namespace PadicSections.G.RationalClosureTransport

variable {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra ℚ Ω₁] [Algebra ℚ Ω₂]

def fr (e : Ω₂ ≃ₐ[ℚ] Ω₁) (K : IntermediateField ℚ Ω₂) : K ≃+* K.map (e : Ω₂ →ₐ[ℚ] Ω₁) where
  toFun x := ⟨e x, ⟨x, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y, by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy]
    simpa using hx⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

theorem fr_coe (e : Ω₂ ≃ₐ[ℚ] Ω₁) (K : IntermediateField ℚ Ω₂) (x : K) :
    ((fr e K x : K.map (e : Ω₂ →ₐ[ℚ] Ω₁)) : Ω₁) = e (x : Ω₂) := rfl

theorem fr_symm_coe (e : Ω₂ ≃ₐ[ℚ] Ω₁) (K : IntermediateField ℚ Ω₂) (y : K.map (e : Ω₂ →ₐ[ℚ] Ω₁)) :
    (((fr e K).symm y : K) : Ω₂) = e.symm (y : Ω₁) := by
  apply e.injective
  rw [AlgEquiv.apply_symm_apply, ← fr_coe, RingEquiv.apply_symm_apply]

theorem ideal_ne_bot {A B : Type} [CommRing A] [CommRing B] (R : A ≃+* B) (I : Ideal A) (h : I ≠ ⊥) :
    I.map (R : A →+* B) ≠ ⊥ := by
  intro h'
  apply h
  have := Ideal.map_of_equiv (I := I) R
  rw [h', Ideal.map_bot] at this
  exact this.symm

theorem ideal_mem {A B : Type} [CommRing A] [CommRing B] (R : A ≃+* B) (I : Ideal A) (c : B) :
    c ∈ I.map (R : A →+* B) ↔ R.symm c ∈ I := by
  rw [Ideal.map_comap_of_equiv, Ideal.mem_comap]

theorem ideal_le {A B : Type} [CommRing A] [CommRing B] (R : A ≃+* B) (I J : Ideal A) :
    I.map (R : A →+* B) ≤ J.map (R : A →+* B) ↔ I ≤ J := by
  refine ⟨fun h => ?_, Ideal.map_mono⟩
  have := Ideal.map_mono (f := (R.symm : B →+* A)) h
  rwa [Ideal.map_of_equiv, Ideal.map_of_equiv] at this

end PadicSections.G.RationalClosureTransport
