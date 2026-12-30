import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (p : ℕ) [hp : Fact p.Prime] (D : Datum K)

omit hp in
theorem pow_pow_mul_eq_of_frobenius_fixed {R : Type} [CommRing R] (c : R) (n : ℕ) (hc : c ^ (p ^ n) = c) :
    ∀ k, c ^ (p ^ (n * k)) = c
  | 0 => by simp
  | k + 1 => by
    rw [Nat.mul_succ, pow_add, pow_mul, pow_pow_mul_eq_of_frobenius_fixed c n hc k, hc]

theorem injective_pow_char_pow_for_frobenius [CharP D.Om p] (n : ℕ) : Function.Injective (fun x : D.Om => x ^ (p ^ n)) := by
  have h := (frobenius_inj D.Om p).iterate n
  intro a b hab
  apply h
  simp only at hab
  rwa [iterate_frobenius, iterate_frobenius]

theorem eval_ne_zero_of_notMem_algebraicConstants₂ [CharP D.Om p] (P : Polynomial D.Om) (hP : P ≠ 0)
    (hc : ∀ i, P.coeff i ∈ algebraicConstants p D) (t : D.Om) (ht : t ∉ algebraicConstants p D) : P.eval t ≠ 0 := by
  classical
  intro h0
  apply ht
  choose e he hce using hc
  let N := ∏ i ∈ P.support, e i
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => by
    have := he i; omega)
  have hcN : ∀ i, P.coeff i ^ (p ^ N) = P.coeff i := by
    intro i
    by_cases hi : i ∈ P.support
    · obtain ⟨k, hk⟩ : e i ∣ N := Finset.dvd_prod_of_mem _ hi
      rw [hk]; exact pow_pow_mul_eq_of_frobenius_fixed p (P.coeff i) (e i) (hce i) k
    · rw [Polynomial.notMem_support_iff.1 hi, zero_pow (pow_pos hp.out.pos N).ne']
  let φ : D.Om →+* D.Om := iterateFrobenius D.Om p N
  have hφ : ∀ x, φ x = x ^ (p ^ N) := fun x => iterateFrobenius_def (R := D.Om) (p := p) N x
  have hmap : P.map φ = P := by
    ext i; rw [Polynomial.coeff_map, hφ, hcN]
  have key : ∀ x, P.eval (x ^ (p ^ N)) = (P.eval x) ^ (p ^ N) := by
    intro x
    have h2 := Polynomial.hom_eval₂ P (RingHom.id D.Om) φ x
    rw [RingHom.comp_id] at h2
    rw [← hφ, ← hφ]
    calc P.eval (φ x) = (P.map φ).eval (φ x) := by rw [hmap]
      _ = P.eval₂ φ (φ x) := Polynomial.eval_map _ _
      _ = φ (P.eval x) := h2.symm
  let y : ℕ → D.Om := fun k => t ^ (p ^ (N * k))
  have hy : ∀ k, P.eval (y k) = 0 := by
    intro k
    induction k with
    | zero => simpa [y] using h0
    | succ k ih =>
      have : y (k + 1) = (y k) ^ (p ^ N) := by
        simp only [y]; rw [← pow_mul, ← pow_add, Nat.mul_succ, add_comm]
      rw [this, key, ih, zero_pow (pow_pos hp.out.pos N).ne']
  let f : ℕ → {x // x ∈ P.roots.toFinset} := fun k =>
    ⟨y k, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 (hy k))⟩
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hyab : y a = y b := congrArg Subtype.val hfab
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · refine ⟨N * (b - a), Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    apply injective_pow_char_pow_for_frobenius p D (N * a)
    simp only [y] at hyab
    simp only
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h.le, ← hyab]
  · refine ⟨N * (a - b), Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    apply injective_pow_char_pow_for_frobenius p D (N * b)
    simp only [y] at hyab
    simp only
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h.le, hyab]

end G
end PadicSections
