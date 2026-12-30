import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.IndependentFamilies

noncomputable section

open TensorProduct

namespace PadicSections.G.LinearRelationDescent

theorem rel_down {K Ω : Type} [Field K] [Field Ω] (φ : K →+* Ω) {m n : ℕ} (c : Fin m → Ω)
    (hc : c ≠ 0) (x : Fin m → Fin n → K) (h : ∀ j, ∑ i, c i * φ (x i j) = 0) :
    ∃ c' : Fin m → K, c' ≠ 0 ∧ ∀ j, ∑ i, c' i * x i j = 0 := by
  letI : Algebra K Ω := φ.toAlgebra
  obtain ⟨i0, hi0⟩ : ∃ i, c i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (funext hcon)
  obtain ⟨ν, hν⟩ : ∃ ν : Module.Dual K Ω, ν (c i0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hi0 ((Module.forall_dual_apply_eq_zero_iff K (c i0)).mp hcon)
  refine ⟨fun i => ν (c i), fun h0 => hν (congrFun h0 i0), fun j => ?_⟩
  have e : ∑ i, c i * φ (x i j) = ∑ i, x i j • c i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  have := congrArg ν ((e ▸ h j : ∑ i, x i j • c i = 0))
  rw [map_sum, map_zero] at this
  simpa [mul_comm] using this

variable {k R S L : Type} [Field k] [CommRing R] [CommRing S] [CommRing L] [Algebra k R]
  [Algebra k S] [Algebra k L]

theorem proj (f : R →ₐ[k] L) (g : S →ₐ[k] L)
    (hinj : Function.Injective (Algebra.TensorProduct.productMap f g)) {m : ℕ} (a : Fin m → R)
    (s : Fin m → S) (h : ∑ i, f (a i) * g (s i) = 0) (ν : R →ₗ[k] k) :
    ∑ i, ν (a i) • s i = 0 := by
  have hz : (∑ i, a i ⊗ₜ[k] s i) = 0 := by
    apply hinj
    rw [map_zero, map_sum]
    simpa [Algebra.TensorProduct.productMap_apply_tmul] using h
  have := congrArg (fun z => TensorProduct.lid k S (LinearMap.rTensor S ν z)) hz
  simpa [map_sum] using this

theorem eq_zero_of_linearIndependent_of_sum_mul_eq_zero (f : R →ₐ[k] L) (g : S →ₐ[k] L)
    (hinj : Function.Injective (Algebra.TensorProduct.productMap f g)) {m : ℕ} (a : Fin m → R)
    (ha : LinearIndependent k a) (s : Fin m → S) (h : ∑ i, f (a i) * g (s i) = 0) :
    ∀ i, s i = 0 := by
  intro i0
  obtain ⟨ν, hν⟩ := PadicSections.G.DualOfLinearIndependent.exists_dual_of_linearIndependent₂ a ha i0
  have := proj f g hinj a s h ν
  simpa [hν] using this

end PadicSections.G.LinearRelationDescent
