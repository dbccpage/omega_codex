import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models

noncomputable section

namespace PadicSections
namespace G

open B UltralimitFunctionField

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

def constantPreservingAutOfGalois (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) : ConstantPreservingAut₃ KK F :=
  ⟨σ.toRingEquiv, fun c => by
      have : σ (algebraMap KK F c) ∈ Set.range (fun c : KK => σ (algebraMap KK F c)) := ⟨c, rfl⟩
      rw [show Set.range (fun c : KK => σ (algebraMap KK F c)) = Set.range (algebraMap KK F)
        from hσ] at this
      obtain ⟨c', hc'⟩ := this
      exact ⟨c', hc'.symm⟩,
    fun c => exists_symm_algebraMap_eq_of_mem_gg hσ c⟩

theorem push_eq_galoisActPlace (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) (V : HPlace KK F) :
    HPlace.push (constantPreservingAutOfGalois σ hσ) V = galoisActPlace σ hσ V := rfl

theorem mapDomain_galoisActPlace_eq_push (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) (D : HDiv KK F) :
    D.mapDomain (galoisActPlace σ hσ) = HDiv.push (constantPreservingAutOfGalois σ hσ) D := rfl

theorem galoisActPlace_apply_of_over (hC1 : C1 k1 KK F1 F) (hM : IsModel k1 KK F1 F) (e : HPlace k1 F1 → HPlace KK F)
    (he : ∀ x, Over x (e x)) (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) (x : HPlace k1 F1) :
    galoisActPlace σ hσ (e x) = e x := by
  have h1 : Over x (galoisActPlace σ hσ (e x)) := by
    unfold Over
    rw [← he x]
    ext a
    simp only [ValuationSubring.mem_comap]
    show σ.symm (algebraMap F1 F a) ∈ (e x).1 ↔ _
    rw [AlgEquiv.commutes]
  exact ((hC1 hM).1 x).unique h1 (he x)

theorem placeOver_injective {e : HPlace k1 F1 → HPlace KK F} (he : ∀ x, Over x (e x)) :
    Function.Injective e := by
  intro x y h
  apply Subtype.ext
  have hx := he x
  have hy := he y
  unfold Over at hx hy
  rw [← hx, ← hy, h]

theorem divisor_push_push_inv₃ (s : ConstantPreservingAut₃ KK F) (E : HDiv KK F) :
    HDiv.push s (HDiv.push s.inv E) = E := by
  ext V
  rw [← HPlace.push_inv s V, HDiv.push_apply, HDiv.push_apply, HPlace.push_inv]

theorem divisor_push_nonneg₂ (s : ConstantPreservingAut₃ KK F) {E : HDiv KK F} (hE : ∀ V, 0 ≤ E V) (V : HPlace KK F) :
    0 ≤ HDiv.push s E V := by
  rw [← HPlace.push_inv s V, HDiv.push_apply]
  exact hE _

end G
end PadicSections
