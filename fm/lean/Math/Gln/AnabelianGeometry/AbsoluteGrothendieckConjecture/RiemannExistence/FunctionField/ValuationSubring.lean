import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.FieldStatement

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.Fd
open Polynomial

variable {R L : Type} [CommRing R] [Field L] [Algebra ℂ[X] R] [Algebra R L] [Algebra ℂ[X] L]
  [IsScalarTower ℂ[X] R L]

theorem poly_mem (V : ValuationSubring L) (c : ℂ) (hC : ∀ a : ℂ, algebraMap ℂ[X] L (C a) ∈ V)
    (hX : V.valuation (algebraMap ℂ[X] L (X - C c)) < 1) (r : ℂ[X]) : algebraMap ℂ[X] L r ∈ V := by
  have h1 : algebraMap ℂ[X] L (X - C c) ∈ V := (V.valuation_le_one_iff _).1 hX.le
  have h2 : algebraMap ℂ[X] L X ∈ V := by
    have h := V.add_mem _ _ h1 (hC c)
    rwa [← map_add, sub_add_cancel] at h
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact V.add_mem _ _ hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact V.mul_mem _ _ (hC a) (V.toSubring.pow_mem h2 n)

theorem ring_mem [Algebra.IsIntegral ℂ[X] R] (V : ValuationSubring L) (hp : ∀ r : ℂ[X], algebraMap ℂ[X] L r ∈ V)
    (f : R) : algebraMap R L f ∈ V := by
  have h : IsIntegral ℂ[X] (algebraMap R L f) := (Algebra.IsIntegral.isIntegral f).algebraMap
  obtain ⟨q, hq, hz⟩ := h
  let ψ : ℂ[X] →+* V := (algebraMap ℂ[X] L).codRestrict V hp
  have h2 : IsIntegral V (algebraMap R L f) := by
    refine ⟨q.map ψ, hq.map ψ, ?_⟩
    rw [eval₂_map]
    exact hz
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  rw [← hy]
  exact y.2

theorem lt_one_iff (V : ValuationSubring L) (σ : L ≃+* L) (hk : ∀ z : L, z ∈ V ↔ σ z ∈ V) (z : L) :
    V.valuation z < 1 ↔ V.valuation (σ z) < 1 := by
  by_cases h0 : z = 0
  · simp [h0]
  have key : ∀ w : L, w ≠ 0 → (V.valuation w < 1 ↔ w⁻¹ ∉ V) := by
    intro w hw
    rw [← V.valuation_le_one_iff, not_le, map_inv₀, one_lt_inv₀ ((Valuation.pos_iff _).2 hw)]
  rw [key z h0, key (σ z) (by simpa using h0), ← map_inv₀, ← hk]

theorem ex_prime (V : ValuationSubring L) (hR : ∀ f : R, algebraMap R L f ∈ V) :
    ∃ p : Ideal R, p.IsPrime ∧ ∀ f : R, f ∈ p ↔ V.valuation (algebraMap R L f) < 1 := by
  let ψ : R →+* V := (algebraMap R L).codRestrict V hR
  refine ⟨(IsLocalRing.maximalIdeal V).comap ψ, Ideal.comap_isPrime _ _, fun f => ?_⟩
  rw [Ideal.mem_comap, V.valuation_lt_one_iff]
  rfl

end AbsoluteGrothendieck.RiemannExistenceFunctionRing.Fd
