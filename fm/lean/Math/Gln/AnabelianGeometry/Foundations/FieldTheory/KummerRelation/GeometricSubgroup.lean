import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01

namespace PadicSections
namespace G

theorem natCard_coprime_of_prime_cast_ne_zero (ka : Type) [Field ka] [Finite ka] {l : ℕ} (hl : l.Prime)
    (hl0 : (l : ka) ≠ 0) : Nat.Coprime (Nat.card ka) l := by
  have := Fintype.ofFinite ka
  obtain ⟨p, -, n, hp, hcard⟩ := FiniteField.card' ka
  rw [Nat.card_eq_fintype_card, hcard]
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_primes hp hl]
  rintro rfl
  apply hl0
  have h0 : ((Fintype.card ka : ℕ) : ka) = 0 := FiniteField.cast_card_eq_zero ka
  rw [hcard, Nat.cast_pow] at h0
  exact pow_eq_zero_iff (PNat.ne_zero n) |>.1 h0

theorem pow_eq_pow_mod_of_pow_eq_one₈ {R : Type} [Monoid R] {x : R} {n : ℕ} (h : x ^ n = 1) (k : ℕ) :
    x ^ k = x ^ (k % n) := by
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, h, one_pow, one_mul]

theorem rootOfUnity_mem_constSet_algebraicClosure {ka K : Type} [Field ka] [Finite ka] [Field K] {l : ℕ} (hl : l.Prime)
    (hl0 : (l : ka) ≠ 0) (a : ℕ) (x : AlgebraicClosure K) (hx : x ^ (l ^ a) = 1) :
    x ∈ constSet ka (AlgebraicClosure K) := by
  have hc : Nat.Coprime (Nat.card ka) (l ^ a) := (natCard_coprime_of_prime_cast_ne_zero ka hl hl0).pow_right a
  refine ⟨Nat.totient (l ^ a), Nat.totient_pos.2 (pow_pos hl.pos a), ?_⟩
  have hm := Nat.ModEq.pow_totient hc
  rw [pow_eq_pow_mod_of_pow_eq_one₈ hx, hm, ← pow_eq_pow_mod_of_pow_eq_one₈ hx, pow_one]

theorem geometricSubgroup_fixes_rootOfUnity {ka K : Type} [Field ka] [Finite ka] [Field K] {l : ℕ} (hl : l.Prime)
    (hl0 : (l : ka) ≠ 0) (a : ℕ) (g : Gal ka K l) (hg : g ∈ Delta ka K l) (ζ : M ka K l)
    (hζ : ζ ^ (l ^ a) = 1) : g ζ = ζ := by
  apply hg ζ
  apply rootOfUnity_mem_constSet_algebraicClosure hl hl0 a
  have := congrArg (fun t : M ka K l => (t : AlgebraicClosure K)) hζ
  simpa using this

theorem mem_geometricSubgroup_iff_actsAs_zero {ka K : Type} [Finite ka] [Field K] {l : ℕ} (g : Gal ka K l) :
    g ∈ Delta ka K l ↔ ActsAs ka K l g 0 := by
  simp only [ActsAs, pow_zero, pow_one]
  rfl

theorem mem_delta_iff_map_mem_delta {l : ℕ} {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂]
    [Finite ka₂] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (hH : ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al) (g : Gal ka₂ K₂ l) :
    g ∈ Delta ka₂ K₂ l ↔ al g ∈ Delta ka₁ K₁ l := by
  rw [mem_geometricSubgroup_iff_actsAs_zero, mem_geometricSubgroup_iff_actsAs_zero]
  exact hH.2.2.2.2.2.2 g 0 (Nat.zero_le 1)

end G
end PadicSections
