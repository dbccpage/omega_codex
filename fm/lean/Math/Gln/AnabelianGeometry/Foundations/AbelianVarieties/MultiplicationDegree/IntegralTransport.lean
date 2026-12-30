import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GradedSubalgebra

noncomputable section

open Classical Polynomial

namespace PadicSections.G.PolynomialSubringIntegrality

open PadicSections.G.GradedPolynomialSubring

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (E1 : IntermediateField F Ω)

theorem X_mem_monomialSubalgebra {r : ℕ} (ye : Fin (r + 1) → E1) (hy0 : ye 0 = 1) : (X : E1[X]) ∈ PS E1 ye := by
  have : C (ye 0) * X ∈ PS E1 ye := Algebra.subset_adjoin ⟨0, rfl⟩
  rwa [hy0, map_one, one_mul] at this

theorem exists_C_mul_X_pow_mem_monomialSubalgebra {r : ℕ} (ye : Fin (r + 1) → E1) (hy0 : ye 0 = 1) (a : Ω)
    (ha : a ∈ Algebra.adjoin F (Set.range fun i => (ye i : Ω))) :
    ∃ (haE : a ∈ E1) (D : ℕ), C (⟨a, haE⟩ : E1) * X ^ D ∈ PS E1 ye := by
  have hX := X_mem_monomialSubalgebra E1 ye hy0
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨(ye i).2, 1, ?_⟩
    rw [pow_one]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | algebraMap c =>
    refine ⟨E1.algebraMap_mem c, 0, ?_⟩
    rw [pow_zero, mul_one]
    have : C (⟨algebraMap F Ω c, E1.algebraMap_mem c⟩ : E1) = algebraMap F E1[X] c := by
      rw [Polynomial.algebraMap_apply]; rfl
    rw [this]
    exact (PS E1 ye).algebraMap_mem c
  | add x z _ _ hx hz =>
    obtain ⟨hxE, D, hD⟩ := hx
    obtain ⟨hzE, D', hD'⟩ := hz
    refine ⟨E1.add_mem hxE hzE, D + D', ?_⟩
    have e : C (⟨x + z, E1.add_mem hxE hzE⟩ : E1) * X ^ (D + D') =
        (C (⟨x, hxE⟩ : E1) * X ^ D) * X ^ D' + (C (⟨z, hzE⟩ : E1) * X ^ D') * X ^ D := by
      have : (⟨x + z, E1.add_mem hxE hzE⟩ : E1) = ⟨x, hxE⟩ + ⟨z, hzE⟩ := rfl
      rw [this, map_add, pow_add]; ring
    rw [e]
    exact add_mem (mul_mem hD (pow_mem hX _)) (mul_mem hD' (pow_mem hX _))
  | mul x z _ _ hx hz =>
    obtain ⟨hxE, D, hD⟩ := hx
    obtain ⟨hzE, D', hD'⟩ := hz
    refine ⟨E1.mul_mem hxE hzE, D + D', ?_⟩
    have e : C (⟨x * z, E1.mul_mem hxE hzE⟩ : E1) * X ^ (D + D') =
        (C (⟨x, hxE⟩ : E1) * X ^ D) * (C (⟨z, hzE⟩ : E1) * X ^ D') := by
      have : (⟨x * z, E1.mul_mem hxE hzE⟩ : E1) = ⟨x, hxE⟩ * ⟨z, hzE⟩ := rfl
      rw [this, map_mul, pow_add]; ring
    rw [e]
    exact mul_mem hD hD'

theorem int_transport {A B : Type} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    (φ : A →ₐ[F] B) (hφ : Function.Injective φ) (R : Subalgebra F A) (x : A)
    (h : IsIntegral (R.map φ) (φ x)) : IsIntegral R x := by
  obtain ⟨q, hq, hqx⟩ := h
  let e : R ≃ₐ[F] R.map φ := Subalgebra.equivMapOfInjective R φ hφ
  refine ⟨q.map e.symm.toRingHom, hq.map _, ?_⟩
  apply hφ
  rw [map_zero, ← hqx]
  change φ.toRingHom (eval₂ _ x _) = _
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  apply RingHom.ext
  intro s
  have h1 : e (e.symm s) = s := e.apply_symm_apply s
  have h2 : ((e (e.symm s) : R.map φ) : B) = φ ((e.symm s : R) : A) := rfl
  rw [h1] at h2
  exact h2.symm

end PadicSections.G.PolynomialSubringIntegrality
