import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.AdelicDeterminant
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

theorem hermitianMatrix_add₅ {N : ℕ} (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b
  simp only [hm, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
  push_cast
  ring

theorem hermitianCoords_add₄ {N : ℕ} (M M' : Matrix (Fin N) (Fin N) ℂ) : un (M + M') = un M + un M' := by
  funext a b
  simp only [un, Matrix.add_apply, Complex.add_re, Complex.add_im, Pi.add_apply]
  ring

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def congruenceActionLinearMap (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H where
  toFun := X.act g
  map_add' x y := by
    funext σ
    simp only [Setup.act, Pi.add_apply, hermitianMatrix_add₅, Matrix.mul_add, Matrix.add_mul, hermitianCoords_add₄]
  map_smul' r x := act_smul X g r x

def dlogDetLinearMap (y : X.H) : X.H →ₗ[ℝ] ℂ where
  toFun := X.dlog y
  map_add' v w := by
    simp only [Setup.dlog, Pi.add_apply, hermitianMatrix_add₅, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Setup.dlog, Pi.smul_apply, hermitianMatrix_smul₄, Matrix.mul_smul, Matrix.trace_smul, Finset.smul_sum,
      RingHom.id_apply]
    rfl

theorem update_comp_injective {α β γ : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (hf : f.Injective) (m : β → γ)
    (a : α) (z : γ) : (fun k => Function.update m (f a) z (f k)) = Function.update (fun k => m (f k)) a z :=
  Function.update_comp_eq_of_injective m hf a z

def topPairingMultilinear (ℓ : X.H →ₗ[ℝ] ℂ) (A : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (B : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    MultilinearMap ℝ (fun _ : Unit ⊕ Fin X.q' ⊕ Fin X.q => X.H) ℂ where
  toFun v := ℓ (v (.inl ())) * (A (fun i => v (.inr (.inl i))) ⬝ᵥ B (fun i => v (.inr (.inr i))))
  map_update_add' m i x y := by
    rcases i with ⟨⟩ | i | i
    ·
      have e2 : ∀ z : X.H, (fun k : Fin X.q' => Function.update m (Sum.inl ()) z (Sum.inr (Sum.inl k))) =
          fun k => m (Sum.inr (Sum.inl k)) := fun z => funext fun k => Function.update_of_ne (by simp) _ _
      have e3 : ∀ z : X.H, (fun k : Fin X.q => Function.update m (Sum.inl ()) z (Sum.inr (Sum.inr k))) =
          fun k => m (Sum.inr (Sum.inr k)) := fun z => funext fun k => Function.update_of_ne (by simp) _ _
      simp only [Function.update_self, e2, e3, map_add, add_mul]
    · have e1 := update_comp_injective (fun k : Fin X.q' => (Sum.inr (Sum.inl k) : Unit ⊕ Fin X.q' ⊕ Fin X.q))
        (fun a b h => by simpa using h) m i
      have e2 : ∀ z : X.H, (fun k : Fin X.q => Function.update m (Sum.inr (Sum.inl i)) z (Sum.inr (Sum.inr k))) =
          fun k => m (Sum.inr (Sum.inr k)) := fun z => funext fun k => Function.update_of_ne (by simp) _ _
      have e3 : ∀ z : X.H, Function.update m (Sum.inr (Sum.inl i)) z (Sum.inl ()) = m (Sum.inl ()) :=
        fun z => Function.update_of_ne (by simp) _ _
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, e1, e2, e3, A.map_update_add,
        add_dotProduct, mul_add]
    · have e1 := update_comp_injective (fun k : Fin X.q => (Sum.inr (Sum.inr k) : Unit ⊕ Fin X.q' ⊕ Fin X.q))
        (fun a b h => by simpa using h) m i
      have e2 : ∀ z : X.H, (fun k : Fin X.q' => Function.update m (Sum.inr (Sum.inr i)) z (Sum.inr (Sum.inl k))) =
          fun k => m (Sum.inr (Sum.inl k)) := fun z => funext fun k => Function.update_of_ne (by simp) _ _
      have e3 : ∀ z : X.H, Function.update m (Sum.inr (Sum.inr i)) z (Sum.inl ()) = m (Sum.inl ()) :=
        fun z => Function.update_of_ne (by simp) _ _
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, e1, e2, e3, B.map_update_add,
        dotProduct_add, mul_add]
  map_update_smul' m i r x := by
    rcases i with ⟨⟩ | i | i
    ·
      have e2 : ∀ z : X.H, (fun k : Fin X.q' => Function.update m (Sum.inl ()) z (Sum.inr (Sum.inl k))) =
          fun k => m (Sum.inr (Sum.inl k)) := fun z => funext fun k => Function.update_of_ne (by simp) _ _
      have e3 : ∀ z : X.H, (fun k : Fin X.q => Function.update m (Sum.inl ()) z (Sum.inr (Sum.inr k))) =
          fun k => m (Sum.inr (Sum.inr k)) := fun z => funext fun k => Function.update_of_ne (by simp) _ _
      simp only [Function.update_self, e2, e3, map_smul, smul_mul_assoc]
    · have e1 := update_comp_injective (fun k : Fin X.q' => (Sum.inr (Sum.inl k) : Unit ⊕ Fin X.q' ⊕ Fin X.q))
        (fun a b h => by simpa using h) m i
      have e2 : ∀ z : X.H, (fun k : Fin X.q => Function.update m (Sum.inr (Sum.inl i)) z (Sum.inr (Sum.inr k))) =
          fun k => m (Sum.inr (Sum.inr k)) := fun z => funext fun k => Function.update_of_ne (by simp) _ _
      have e3 : ∀ z : X.H, Function.update m (Sum.inr (Sum.inl i)) z (Sum.inl ()) = m (Sum.inl ()) :=
        fun z => Function.update_of_ne (by simp) _ _
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, e1, e2, e3, A.map_update_smul,
        smul_dotProduct, mul_smul_comm]
    · have e1 := update_comp_injective (fun k : Fin X.q => (Sum.inr (Sum.inr k) : Unit ⊕ Fin X.q' ⊕ Fin X.q))
        (fun a b h => by simpa using h) m i
      have e2 : ∀ z : X.H, (fun k : Fin X.q' => Function.update m (Sum.inr (Sum.inr i)) z (Sum.inr (Sum.inl k))) =
          fun k => m (Sum.inr (Sum.inl k)) := fun z => funext fun k => Function.update_of_ne (by simp) _ _
      have e3 : ∀ z : X.H, Function.update m (Sum.inr (Sum.inr i)) z (Sum.inl ()) = m (Sum.inl ()) :=
        fun z => Function.update_of_ne (by simp) _ _
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, e1, e2, e3, B.map_update_smul,
        dotProduct_smul, mul_smul_comm]

theorem topPairingMultilinear_apply (ℓ : X.H →ₗ[ℝ] ℂ) (A : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (B : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (v : Unit ⊕ Fin X.q' ⊕ Fin X.q → X.H) :
    topPairingMultilinear X ℓ A B v = ℓ (v (.inl ())) * (A (fun i => v (.inr (.inl i))) ⬝ᵥ B (fun i => v (.inr (.inr i)))) := rfl

end
end ArtinGaloisProofs.SlabStokes
