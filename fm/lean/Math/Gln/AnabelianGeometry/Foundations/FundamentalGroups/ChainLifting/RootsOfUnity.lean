import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs

noncomputable section

namespace PadicSections
namespace G
namespace RootLiftingAlongResidue

open GenusZeroSpecialisation HR

theorem memPow {F : Type} [Field F] (A : ValuationSubring F) (x : F) {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n ∈ A) : x ∈ A := by
  rw [← A.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  by_contra h'
  have h1 : 1 < A.valuation x := lt_of_not_ge h'
  have : 1 < A.valuation x ^ n := one_lt_pow₀ h1 hn
  exact absurd h (not_le.mpr this)

variable {K : Type} [Field K] (u : ValuationSubring (HE.Cl K)) {l : ℕ}

theorem natNe (hlu : (l : ClosureResidueField u) ≠ 0) : (l : HE.Cl K) ≠ 0 := by
  intro h
  apply hlu
  have h1 : ((l : u) : HE.Cl K) = 0 := by simpa using h
  have h2 : (l : u) = 0 := Subtype.ext (by simpa using h1)
  have := congrArg (IsLocalRing.residue u) h2
  simpa using this

theorem resPow (c : HE.Cl K) (h : c ∈ u) (m : ℕ) (h' : c ^ m ∈ u) :
    res u (c ^ m) h' = res u c h ^ m := by
  unfold res
  rw [← map_pow]
  rfl

theorem prim (hl : l.Prime) (hlu : (l : ClosureResidueField u) ≠ 0) :
    ∃ ω : HE.Cl K, ∃ h : ω ∈ u, IsPrimitiveRoot ω l ∧ IsPrimitiveRoot (res u ω h) l := by
  have : NeZero (l : HE.Cl K) := ⟨natNe u hlu⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl K) l
  have hmem : ω ∈ u := memPow u ω hl.ne_zero (by rw [hω.pow_eq_one]; exact u.one_mem)
  refine ⟨ω, hmem, hω, ?_⟩
  set ωu : u := ⟨ω, hmem⟩
  have hpow : ωu ^ l = 1 := Subtype.ext (by simp [ωu, hω.pow_eq_one])
  have hsum : ∑ i ∈ Finset.range l, ωu ^ i = 0 := by
    apply Subtype.ext
    simpa [ωu] using hω.geom_sum_eq_zero hl.one_lt
  have hb : res u ω hmem ^ l = 1 := by
    unfold res
    rw [← map_pow]
    show IsLocalRing.residue u (ωu ^ l) = 1
    rw [hpow, map_one]
  have hne : res u ω hmem ≠ 1 := by
    intro h1
    have := congrArg (IsLocalRing.residue u) hsum
    rw [map_sum, map_zero] at this
    have h2 : ∀ i, IsLocalRing.residue u (ωu ^ i) = 1 := by
      intro i
      rw [map_pow]
      show res u ω hmem ^ i = 1
      rw [h1, one_pow]
    simp only [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    exact hlu this
  rw [IsPrimitiveRoot.iff_orderOf]
  have hd : orderOf (res u ω hmem) ∣ l := orderOf_dvd_of_pow_eq_one hb
  rcases (Nat.dvd_prime hl).mp hd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hne
  · exact h

theorem liftRk (hl : l.Prime) (hlu : (l : ClosureResidueField u) ≠ 0) (ζ : ClosureResidueField u) (hζ : ζ ^ l = 1) :
    ∃ ξ : HE.Cl K, ∃ h : ξ ∈ u, ξ ^ l = 1 ∧ res u ξ h = ζ := by
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ω, hm, hω, hωb⟩ := prim u hl hlu
  obtain ⟨i, -, hi⟩ := hωb.eq_pow_of_pow_eq_one hζ
  refine ⟨ω ^ i, u.pow_mem hm i, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  · rw [resPow u ω hm i, hi]

theorem eqOne (hl : l.Prime) (hlu : (l : ClosureResidueField u) ≠ 0) (ξ : HE.Cl K) (h : ξ ∈ u) (hξ : ξ ^ l = 1)
    (h1 : res u ξ h = 1) : ξ = 1 := by
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ω, hm, hω, hωb⟩ := prim u hl hlu
  obtain ⟨i, hil, hi⟩ := hω.eq_pow_of_pow_eq_one hξ
  subst hi
  rw [resPow u ω hm i] at h1
  have hd : l ∣ i := (hωb.pow_eq_one_iff_dvd i).mp h1
  rw [Nat.eq_zero_of_dvd_of_lt hd hil, pow_zero]

theorem liftE (hl : l.Prime) (hlu : (l : ClosureResidueField u) ≠ 0) {E : Type} [Field E] [Algebra (ClosureResidueField u) E]
    (ζ : E) (hζ : ζ ^ l = 1) :
    ∃ ξ : HE.Cl K, ∃ h : ξ ∈ u, ξ ^ l = 1 ∧ algebraMap (ClosureResidueField u) E (res u ξ h) = ζ := by
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ω, hm, hω, hωb⟩ := prim u hl hlu
  have hE := hωb.map_of_injective (algebraMap (ClosureResidueField u) E).injective
  obtain ⟨i, -, hi⟩ := hE.eq_pow_of_pow_eq_one hζ
  refine ⟨ω ^ i, u.pow_mem hm i, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  · rw [resPow u ω hm i, map_pow, hi]

end RootLiftingAlongResidue
end G
end PadicSections
