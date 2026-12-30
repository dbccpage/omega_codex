import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.Idempotents

noncomputable section

namespace PadicSections
namespace G
namespace TrFibB

open Polynomial PadicSections.G.TrFibA

variable {R : Type} [CommRing R] [IsLocalRing R] [Finite R] {G : R[X]}

lemma nil_of_mem {a : R} (ha : a ∈ IsLocalRing.maximalIdeal R) : IsNilpotent a := by
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hn
  refine ⟨n, ?_⟩
  have h := Ideal.pow_mem_pow ha n
  rw [hn] at h
  simpa using h

lemma unit_of_sub_mem {u v : R} (hu : IsUnit u) (h : v - u ∈ IsLocalRing.maximalIdeal R) :
    IsUnit v := by
  by_contra hv
  have hv' : v ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hv
  have h2 : u ∈ IsLocalRing.maximalIdeal R := by
    have h3 := (IsLocalRing.maximalIdeal R).sub_mem hv' h
    simpa using h3
  exact ((IsLocalRing.mem_maximalIdeal _).mp h2) hu

lemma eq_of_mem (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G)))
    (x y : AdjoinRoot G →ₐ[R] R) (h : rt y - rt x ∈ IsLocalRing.maximalIdeal R) : x = y := by
  have hG := congrArg (eval (rt y)) (factor x)
  have h0 : eval (rt y) G = 0 := isRoot_of_adjoinRoot_algHom y
  rw [h0, eval_mul, eval_sub, eval_X, eval_C] at hG
  obtain ⟨k, hk⟩ := sub_dvd_eval_sub (rt y) (rt x) (hq x)
  have hunit : IsUnit ((hq x).eval (rt y)) :=
    unit_of_sub_mem (isUnit_hq_eval_rt x hu) (by rw [hk]; exact Ideal.mul_mem_right _ _ h)
  have h1 : rt y - rt x = 0 := hunit.mul_left_eq_zero.mp hG
  exact hom_ext x y (sub_eq_zero.mp h1).symm

lemma unit_diff (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G)))
    (x y : AdjoinRoot G →ₐ[R] R) (h : x ≠ y) : IsUnit (rt y - rt x) := by
  by_contra hn
  exact h (eq_of_mem hu x y ((IsLocalRing.mem_maximalIdeal _).mpr hn))

lemma pow_card_sub_mem (Q : ℕ) (hQ : Nat.card (IsLocalRing.ResidueField R) = Q) (a : R) :
    a ^ Q - a ∈ IsLocalRing.maximalIdeal R := by
  haveI : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ (IsLocalRing.residue_surjective (R := R))
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have hq : Fintype.card (IsLocalRing.ResidueField R) = Q := by
    rw [← Nat.card_eq_fintype_card]; exact hQ
  have h := FiniteField.pow_card (IsLocalRing.residue R a)
  rw [hq, ← map_pow] at h
  exact Ideal.Quotient.eq.mp h

lemma all_fixed (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G))) (p Q : ℕ)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    (hQ : Nat.card (IsLocalRing.ResidueField R) = Q)
    (φ : AdjoinRoot G ≃ₐ[R] AdjoinRoot G) (hφ : ∀ x, ∃ c, φ x - x ^ Q = p * c)
    (x : AdjoinRoot G →ₐ[R] R) : x.comp φ.toAlgHom = x := by
  symm
  apply eq_of_mem hu
  obtain ⟨c, hc⟩ := hφ (AdjoinRoot.root G)
  have h1 := congrArg x hc
  rw [map_sub, map_pow, map_mul, map_natCast] at h1
  have h2 : x (φ (AdjoinRoot.root G)) - (rt x) ^ Q ∈ IsLocalRing.maximalIdeal R := by
    rw [hm]; unfold rt; rw [h1]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h3 := (IsLocalRing.maximalIdeal R).add_mem h2 (pow_card_sub_mem Q hQ (rt x))
  have h4 : rt (x.comp φ.toAlgHom) = x (φ (AdjoinRoot.root G)) := rfl
  rw [h4]
  simpa using h3

end TrFibB
end G
end PadicSections
