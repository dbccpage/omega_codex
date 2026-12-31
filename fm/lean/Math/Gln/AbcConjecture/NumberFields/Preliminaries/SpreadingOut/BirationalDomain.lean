module
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj

@[expose] public section

open TensorProduct

namespace SmoothFamily

theorem isDomain_tensorProduct_of_birational {A S R k : Type*} [CommRing A] [CommRing S]
    [CommRing R] [CommRing k] [Algebra A S] [Algebra A R] [Algebra A k] (ψ : S →ₐ[A] R)
    (hψ : Function.Injective ψ) (g : S) (hg : ∀ r : R, ∃ m : ℕ, ψ g ^ m * r ∈ ψ.range)
    [IsDomain (k ⊗[A] S)] (h0 : (1 : k) ⊗ₜ[A] g ≠ 0)
    (hreg : (1 : k) ⊗ₜ[A] ψ g ∈ nonZeroDivisors (k ⊗[A] R)) : IsDomain (k ⊗[A] R) := by
  let Rg := Localization.Away (ψ g)
  let : Algebra S Rg := ((algebraMap R Rg).comp ψ.toRingHom).toAlgebra
  have hS (s : S) : algebraMap S Rg s = algebraMap R Rg (ψ s) := rfl
  have : IsScalarTower A S Rg := IsScalarTower.of_algebraMap_eq fun a => by
    rw [hS, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have : IsLocalization.Away g Rg := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [hS, map_pow, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Rg) (ψ g)).pow n
    · intro z
      obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (ψ g)) z
      have hz' : z * algebraMap R Rg (ψ g ^ n) = algebraMap R Rg r := hz
      obtain ⟨m, s, hs⟩ := hg r
      have hs' : ψ s = ψ g ^ m * r := hs
      refine ⟨⟨s, ⟨g ^ (m + n), m + n, rfl⟩⟩, ?_⟩
      change z * algebraMap R Rg (ψ (g ^ (m + n))) = algebraMap R Rg (ψ s)
      rw [hs', map_pow, pow_add, map_mul (algebraMap R Rg), mul_left_comm, hz', map_mul]
    · intro x y h
      obtain ⟨⟨_, n, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (ψ g)) h
      refine ⟨⟨g ^ n, n, rfl⟩, hψ ?_⟩
      rw [map_mul, map_mul, map_pow]
      exact hc
  have hle : Submonoid.powers ((1 : k) ⊗ₜ[A] g) ≤ nonZeroDivisors (k ⊗[A] S) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away ((1 : k) ⊗ₜ[A] g)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  let e₁ := IsLocalization.Away.tensorProductEquivTMulRight A k g Rg
  let e₂ := IsLocalization.Away.tensorProductEquivTMulRight A k (ψ g) Rg
  have hinj : Function.Injective
      (algebraMap (k ⊗[A] R) (Localization.Away ((1 : k) ⊗ₜ[A] ψ g))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr hreg)
  exact Function.Injective.isDomain
    ((e₁.toRingHom.comp e₂.symm.toRingHom).comp
      (algebraMap (k ⊗[A] R) (Localization.Away ((1 : k) ⊗ₜ[A] ψ g))))
    (e₁.injective.comp (e₂.symm.injective.comp hinj))

end SmoothFamily
