import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs

noncomputable section

namespace PadicSections
namespace G
namespace RootsOfUnityReduction

open GenusZeroSpecialisation

variable {K : Type} [Field K]

theorem mem_of_pow (u : ValuationSubring (HE.Cl K)) {ω : HE.Cl K} {N : ℕ} (hN : N ≠ 0)
    (h : ω ^ N = 1) : ω ∈ u := by
  rw [← u.valuation_le_one_iff]
  by_contra hc
  rw [not_le] at hc
  have h2 := one_lt_pow' hc hN
  rw [← map_pow, h, map_one] at h2
  exact lt_irrefl _ h2

theorem eq_one (l : ℕ) (hl : l.Prime) (u : ValuationSubring (HE.Cl K)) (hl0 : ((l : ℕ) : ClosureResidueField u) ≠ 0)
    (m : ℕ) (ω : HE.Cl K) (hω : ω ^ (l ^ m) = 1) (hv : u.valuation (ω - 1) < 1) : ω = 1 := by
  by_contra hne
  have hωu : ω ∈ u := mem_of_pow u (pow_ne_zero _ hl.ne_zero) hω
  have hdvd : orderOf ω ∣ l ^ m := orderOf_dvd_of_pow_eq_one hω
  obtain ⟨r, -, hro⟩ := (Nat.dvd_prime_pow hl).1 hdvd
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hro
    exact hne (orderOf_eq_one_iff.1 hro)
  have h1 : IsPrimitiveRoot ω (l ^ r) := hro ▸ IsPrimitiveRoot.orderOf ω
  have hprim : IsPrimitiveRoot (ω ^ (l ^ (r - 1))) l :=
    h1.pow (pow_pos hl.pos _) (by rw [← pow_succ]; congr 1; omega)
  have hsum := hprim.geom_sum_eq_zero hl.one_lt
  let r0 : u →+* ClosureResidueField u := IsLocalRing.residue u
  have hres : r0 ⟨ω, hωu⟩ = 1 := by
    rw [← sub_eq_zero, ← map_one r0, ← map_sub]
    rw [IsLocalRing.residue_eq_zero_iff, u.valuation_lt_one_iff]
    exact hv
  have key : r0 (∑ i ∈ Finset.range l, ((⟨ω, hωu⟩ : u) ^ (l ^ (r - 1))) ^ i) = ((l : ℕ) : ClosureResidueField u) := by
    have hres' : r0 ((⟨ω, hωu⟩ : u) ^ (l ^ (r - 1))) = 1 := by rw [map_pow, hres, one_pow]
    rw [map_sum]
    simp only [map_pow, hres', one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hz : (∑ i ∈ Finset.range l, ((⟨ω, hωu⟩ : u) ^ (l ^ (r - 1))) ^ i) = 0 := by
    apply Subtype.val_injective
    have e := map_sum u.subtype (fun i => ((⟨ω, hωu⟩ : u) ^ (l ^ (r - 1))) ^ i) (Finset.range l)
    simp only [map_pow] at e
    exact e.trans hsum
  rw [hz, map_zero] at key
  exact hl0 key.symm

theorem fr_root (l p : ℕ) (hl : l.Prime) (u : ValuationSubring (HE.Cl K)) (hl0 : ((l : ℕ) : ClosureResidueField u) ≠ 0)
    (g : HE.GK K) (hF : HE.Fr p g u 1) (m : ℕ) (ζ : HE.Cl K) (hζ : ζ ^ (l ^ m) = 1) :
    g ζ = ζ ^ p := by
  have hN : l ^ m ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hζu := mem_of_pow u hN hζ
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hN] at hζ
    exact zero_ne_one hζ
  have hp0 : ζ ^ p ≠ 0 := pow_ne_zero _ hζ0
  have hpN : (ζ ^ p) ^ (l ^ m) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have hinv : (ζ ^ p)⁻¹ ∈ u := mem_of_pow u hN (by rw [inv_pow, hpN, inv_one])
  have hgN : (g ζ) ^ (l ^ m) = 1 := by rw [← map_pow, hζ, map_one]
  have hω : (g ζ * (ζ ^ p)⁻¹) ^ (l ^ m) = 1 := by
    rw [mul_pow, hgN, inv_pow, hpN, inv_one, one_mul]
  have hv : u.valuation (g ζ * (ζ ^ p)⁻¹ - 1) < 1 := by
    have e : g ζ * (ζ ^ p)⁻¹ - 1 = (g ζ - ζ ^ p) * (ζ ^ p)⁻¹ := by
      field_simp
    rw [e, map_mul]
    have h1 := hF.2.2 ζ hζu
    rw [pow_one] at h1
    exact mul_lt_one_of_lt_of_le h1 ((u.valuation_le_one_iff _).2 hinv)
  have := eq_one l hl u hl0 m _ hω hv
  rw [mul_inv_eq_one₀ hp0] at this
  exact this

end RootsOfUnityReduction
end G
end PadicSections
