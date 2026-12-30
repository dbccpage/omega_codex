import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TensorProductDomain

noncomputable section

namespace PadicSections.G.TwistedTensorAlgebra

open TensorProduct

section Tw

variable (k Ω Fk : Type) [Field k] [Field Ω] [Algebra k Ω] [Field Fk] [Algebra k Fk]

def TwistedConstantTensor (_d : k ≃+* k) : Type := Ω ⊗[k] Fk

instance instCommRingTw (d : k ≃+* k) : CommRing (TwistedConstantTensor k Ω Fk d) := inferInstanceAs (CommRing (Ω ⊗[k] Fk))

@[reducible] def twAlg (d : k ≃+* k) : Algebra k (TwistedConstantTensor k Ω Fk d) :=
  ((algebraMap k (Ω ⊗[k] Fk)).comp d.toRingHom).toAlgebra

variable {k Ω Fk}

def twHom (d : k ≃+* k) (σ : Ω ≃+* Ω) (s : Fk ≃+* Fk)
    (hσ : ∀ c, σ (algebraMap k Ω c) = algebraMap k Ω (d c))
    (hs : ∀ c, s (algebraMap k Fk c) = algebraMap k Fk (d c)) : Ω ⊗[k] Fk →+* Ω ⊗[k] Fk :=
  letI := twAlg k Ω Fk d
  let f : Ω →ₐ[k] TwistedConstantTensor k Ω Fk d :=
    { toRingHom := (Algebra.TensorProduct.includeLeftRingHom : Ω →+* Ω ⊗[k] Fk).comp σ.toRingHom
      commutes' := fun c => by
        show (σ (algebraMap k Ω c)) ⊗ₜ[k] (1 : Fk) = algebraMap k (Ω ⊗[k] Fk) (d c)
        rw [hσ, Algebra.TensorProduct.algebraMap_apply] }
  let g : Fk →ₐ[k] TwistedConstantTensor k Ω Fk d :=
    { toRingHom := (Algebra.TensorProduct.includeRight : Fk →ₐ[k] Ω ⊗[k] Fk).toRingHom.comp s.toRingHom
      commutes' := fun c => by
        show (1 : Ω) ⊗ₜ[k] (s (algebraMap k Fk c)) = algebraMap k (Ω ⊗[k] Fk) (d c)
        rw [hs, Algebra.TensorProduct.algebraMap_apply'] }
  (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).toRingHom

theorem twHom_tmul (d : k ≃+* k) (σ : Ω ≃+* Ω) (s : Fk ≃+* Fk) (hσ : ∀ c, σ (algebraMap k Ω c) = algebraMap k Ω (d c))
    (hs : ∀ c, s (algebraMap k Fk c) = algebraMap k Fk (d c)) (a : Ω) (b : Fk) :
    twHom d σ s hσ hs (a ⊗ₜ b) = σ a ⊗ₜ s b := by
  show (σ a ⊗ₜ[k] (1 : Fk)) * ((1 : Ω) ⊗ₜ[k] s b) = σ a ⊗ₜ s b
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem inv_h {A : Type} [Field A] [Algebra k A] (d : k ≃+* k) (σ : A ≃+* A)
    (h : ∀ c, σ (algebraMap k A c) = algebraMap k A (d c)) :
    ∀ c, σ.symm (algebraMap k A c) = algebraMap k A (d.symm c) := fun c => by
  rw [RingEquiv.symm_apply_eq, h, RingEquiv.apply_symm_apply]

theorem twHom_inv (d : k ≃+* k) (σ : Ω ≃+* Ω) (s : Fk ≃+* Fk) (hσ : ∀ c, σ (algebraMap k Ω c) = algebraMap k Ω (d c))
    (hs : ∀ c, s (algebraMap k Fk c) = algebraMap k Fk (d c)) :
    (twHom d σ s hσ hs).comp (twHom d.symm σ.symm s.symm (inv_h d σ hσ) (inv_h d s hs)) =
      RingHom.id _ := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [RingHom.comp_apply, twHom_tmul, RingEquiv.apply_symm_apply, RingHom.id_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add]

def twEquiv (d : k ≃+* k) (σ : Ω ≃+* Ω) (s : Fk ≃+* Fk) (hσ : ∀ c, σ (algebraMap k Ω c) = algebraMap k Ω (d c))
    (hs : ∀ c, s (algebraMap k Fk c) = algebraMap k Fk (d c)) : Ω ⊗[k] Fk ≃+* Ω ⊗[k] Fk :=
  RingEquiv.ofRingHom (twHom d σ s hσ hs)
    (twHom d.symm σ.symm s.symm (inv_h d σ hσ) (inv_h d s hs)) (twHom_inv d σ s hσ hs) (by
      have h := twHom_inv d.symm σ.symm s.symm (inv_h d σ hσ) (inv_h d s hs)
      simpa using h)

theorem twEquiv_tmul (d : k ≃+* k) (σ : Ω ≃+* Ω) (s : Fk ≃+* Fk) (hσ : ∀ c, σ (algebraMap k Ω c) = algebraMap k Ω (d c))
    (hs : ∀ c, s (algebraMap k Fk c) = algebraMap k Fk (d c)) (a : Ω) (b : Fk) :
    twEquiv d σ s hσ hs (a ⊗ₜ b) = σ a ⊗ₜ s b := twHom_tmul d σ s hσ hs a b

end Tw

end PadicSections.G.TwistedTensorAlgebra
