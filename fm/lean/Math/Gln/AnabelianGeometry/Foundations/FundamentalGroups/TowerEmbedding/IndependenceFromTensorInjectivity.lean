import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TensorProductDomain

noncomputable section

namespace PadicSections
namespace G

open scoped TensorProduct

theorem tensorProduct_lift_ofId_injective {k A L E Ω : Type} [Field k] [IsAlgClosed k] [Field A] [Field L]
    [Field E] [Field Ω] [Algebra k A] [Algebra k L] [Algebra L E] [Algebra k E]
    [IsScalarTower k L E] [Algebra A Ω] [Algebra k Ω] [IsScalarTower k A Ω] [Algebra E Ω]
    [IsScalarTower k E Ω] (hint : Algebra.IsIntegral L E)
    (hL : Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId A Ω)
      ((IsScalarTower.toAlgHom k E Ω).comp (IsScalarTower.toAlgHom k L E))
      (fun _ _ => Commute.all _ _))) :
    Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId A Ω)
      (IsScalarTower.toAlgHom k E Ω) (fun _ _ => Commute.all _ _)) := by
  set Φ := Algebra.TensorProduct.lift (Algebra.ofId A Ω) (IsScalarTower.toAlgHom k E Ω)
    (fun _ _ => Commute.all _ _) with hΦ
  set Ψ := Algebra.TensorProduct.lift (Algebra.ofId A Ω)
      ((IsScalarTower.toAlgHom k E Ω).comp (IsScalarTower.toAlgHom k L E))
      (fun _ _ => Commute.all _ _) with hΨ
  let m : A ⊗[k] L →ₐ[A] A ⊗[k] E :=
    Algebra.TensorProduct.map (AlgHom.id A A) (IsScalarTower.toAlgHom k L E)
  let _ : Algebra (A ⊗[k] L) (A ⊗[k] E) := m.toRingHom.toAlgebra
  have : IsDomain (A ⊗[k] E) := isDomain_tensorProduct_of_isAlgClosed₂ k A E
  have : IsDomain (A ⊗[k] L) := isDomain_tensorProduct_of_isAlgClosed₂ k A L
  have hm : ∀ x, algebraMap (A ⊗[k] L) (A ⊗[k] E) x = m x := fun _ => rfl
  have hone : ∀ e : E, IsIntegral (A ⊗[k] L) ((1 : A) ⊗ₜ[k] e) := by
    intro e
    have he : IsIntegral L e := hint.isIntegral e
    refine he.map_of_comp_eq
      (Algebra.TensorProduct.includeRight : L →ₐ[k] A ⊗[k] L).toRingHom
      (Algebra.TensorProduct.includeRight : E →ₐ[k] A ⊗[k] E).toRingHom ?_
    ext x
    simp [hm, m, Algebra.TensorProduct.map_tmul]
  have : Algebra.IsIntegral (A ⊗[k] L) (A ⊗[k] E) := by
    constructor
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact isIntegral_zero
    | tmul a e =>
      have h1 : a ⊗ₜ[k] e = algebraMap (A ⊗[k] L) (A ⊗[k] E) (a ⊗ₜ[k] 1) * ((1 : A) ⊗ₜ[k] e) := by
        rw [hm]; simp [m, Algebra.TensorProduct.map_tmul]
      rw [h1]
      exact (isIntegral_algebraMap).mul (hone e)
    | add x y hx hy => exact hx.add hy
  have hcomp : ∀ x, Φ (algebraMap (A ⊗[k] L) (A ⊗[k] E) x) = Ψ x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [hm]; simp [m, hΦ, hΨ, Algebra.TensorProduct.map_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have hker : (RingHom.ker Φ.toRingHom).comap (algebraMap (A ⊗[k] L) (A ⊗[k] E)) = ⊥ := by
    rw [RingHom.comap_ker]
    rw [← RingHom.injective_iff_ker_eq_bot]
    intro x y hxy
    apply hL
    simpa [hcomp] using hxy
  have hbot := Ideal.eq_bot_of_comap_eq_bot hker
  exact (RingHom.injective_iff_ker_eq_bot _).2 hbot

theorem linearIndependent_of_tensor_lift_injective {k A E Ω : Type} [Field k] [Field A] [Field E] [Field Ω] [Algebra k A]
    [Algebra k E] [Algebra A Ω] [Algebra k Ω] [IsScalarTower k A Ω] [Algebra E Ω]
    [IsScalarTower k E Ω]
    (hinj : Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId A Ω)
      (IsScalarTower.toAlgHom k E Ω) (fun _ _ => Commute.all _ _)))
    (J : Type) (e : J → E) (he : LinearIndependent k e) :
    LinearIndependent A (fun j => algebraMap E Ω (e j)) := by
  have h1 := Module.Flat.linearIndependent_one_tmul (S := A) he
  have h2 := h1.map' (Algebra.TensorProduct.lift (Algebra.ofId A Ω)
      (IsScalarTower.toAlgHom k E Ω) (fun _ _ => Commute.all _ _)).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  have h3 : (fun j => algebraMap E Ω (e j)) = (Algebra.TensorProduct.lift (Algebra.ofId A Ω)
      (IsScalarTower.toAlgHom k E Ω) (fun _ _ => Commute.all _ _)).toLinearMap ∘
      (fun x => (1 : A) ⊗ₜ[k] e x) := by
    funext j
    simp
  rw [h3]
  exact h2

end G
end PadicSections
