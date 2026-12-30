import Mathlib

noncomputable section

namespace PadicSections.G
namespace GenBCStepAutA

open scoped TensorProduct

def TwistedAlgebraAlong {ka : Type} [Field ka] (C : Type) [CommRing C] (_f : ka →+* C) : Type := C

instance instCommRingTw {ka : Type} [Field ka] (C : Type) [CommRing C] (f : ka →+* C) :
    CommRing (TwistedAlgebraAlong C f) := ‹CommRing C›

instance instAlgebraTw {ka : Type} [Field ka] (C : Type) [CommRing C] (f : ka →+* C) :
    Algebra ka (TwistedAlgebraAlong C f) := f.toAlgebra

section
variable {ka A B : Type} [Field ka] [CommRing A] [CommRing B] [Algebra ka A] [Algebra ka B]

def twL (τ : ka →+* ka) (γ : A →+* A)
    (hA : ∀ c, γ (algebraMap ka A c) = algebraMap ka A (τ c)) :
    A →ₐ[ka] TwistedAlgebraAlong (A ⊗[ka] B) ((algebraMap ka (A ⊗[ka] B)).comp τ) where
  toRingHom := ((Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[ka] B).comp γ :)
  commutes' c := by
    show (γ (algebraMap ka A c)) ⊗ₜ[ka] (1 : B) = algebraMap ka (A ⊗[ka] B) (τ c)
    rw [hA, Algebra.TensorProduct.algebraMap_apply]

def twR (τ : ka →+* ka) (θ : B →+* B)
    (hB : ∀ c, θ (algebraMap ka B c) = algebraMap ka B (τ c)) :
    B →ₐ[ka] TwistedAlgebraAlong (A ⊗[ka] B) ((algebraMap ka (A ⊗[ka] B)).comp τ) where
  toRingHom := (((Algebra.TensorProduct.includeRight : B →ₐ[ka] A ⊗[ka] B) : B →+* A ⊗[ka] B).comp θ :)
  commutes' c := by
    show (Algebra.TensorProduct.includeRight : B →ₐ[ka] A ⊗[ka] B) (θ (algebraMap ka B c)) =
      algebraMap ka (A ⊗[ka] B) (τ c)
    rw [hB, AlgHom.commutes]

def twHom (τ : ka →+* ka) (γ : A →+* A) (θ : B →+* B)
    (hA : ∀ c, γ (algebraMap ka A c) = algebraMap ka A (τ c))
    (hB : ∀ c, θ (algebraMap ka B c) = algebraMap ka B (τ c)) :
    A ⊗[ka] B →+* A ⊗[ka] B :=
  ((Algebra.TensorProduct.lift (twL (B := B) τ γ hA) (twR (A := A) τ θ hB)
    (fun _ _ => Commute.all _ _)).toRingHom :)

theorem twHom_tmul (τ : ka →+* ka) (γ : A →+* A) (θ : B →+* B)
    (hA : ∀ c, γ (algebraMap ka A c) = algebraMap ka A (τ c))
    (hB : ∀ c, θ (algebraMap ka B c) = algebraMap ka B (τ c)) (a : A) (b : B) :
    twHom τ γ θ hA hB (a ⊗ₜ b) = γ a ⊗ₜ θ b := by
  show (twL (B := B) τ γ hA a) * (twR (A := A) τ θ hB b) = _
  show (γ a ⊗ₜ[ka] (1 : B)) * ((1 : A) ⊗ₜ[ka] θ b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem twHom_left_inv (τ τ' : ka →+* ka) (γ γ' : A →+* A) (θ θ' : B →+* B)
    (hA : ∀ c, γ (algebraMap ka A c) = algebraMap ka A (τ c))
    (hB : ∀ c, θ (algebraMap ka B c) = algebraMap ka B (τ c))
    (hA' : ∀ c, γ' (algebraMap ka A c) = algebraMap ka A (τ' c))
    (hB' : ∀ c, θ' (algebraMap ka B c) = algebraMap ka B (τ' c))
    (h1 : ∀ a, γ' (γ a) = a) (h2 : ∀ b, θ' (θ b) = b) :
    Function.LeftInverse (twHom τ' γ' θ' hA' hB') (twHom τ γ θ hA hB) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [twHom_tmul, twHom_tmul, h1, h2]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end

theorem uniq {A' L' Lb : Type} [Field A'] [Field L'] [Field Lb] [Algebra A' L'] (jL : Lb →+* L')
    (htop : IntermediateField.adjoin A' (Set.range jL) = ⊤) (f g : L' →+* L')
    (hA : ∀ a, f (algebraMap A' L' a) = g (algebraMap A' L' a)) (hj : ∀ x, f (jL x) = g (jL x)) :
    f = g := by
  let E : IntermediateField A' L' :=
    { carrier := (RingHom.eqLocusField f g : Set L')
      mul_mem' := fun hx hy => (RingHom.eqLocusField f g).mul_mem hx hy
      one_mem' := (RingHom.eqLocusField f g).one_mem
      add_mem' := fun hx hy => (RingHom.eqLocusField f g).add_mem hx hy
      zero_mem' := (RingHom.eqLocusField f g).zero_mem
      algebraMap_mem' := hA
      inv_mem' := fun _ hx => (RingHom.eqLocusField f g).inv_mem hx }
  have hle : IntermediateField.adjoin A' (Set.range jL) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨x, rfl⟩; exact hj x
  ext y
  have : y ∈ E := hle (htop ▸ IntermediateField.mem_top)
  exact this

end GenBCStepAutA
end PadicSections.G
