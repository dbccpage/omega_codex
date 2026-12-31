import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open PadicSections.B

theorem valuation_lt_one_iff_mem_and_inv_notMem₉ {F : Type} [Field F] (B : ValuationSubring F) (x : F) :
    B.valuation x < 1 ↔ x ∈ B ∧ (x ≠ 0 → x⁻¹ ∉ B) := by
  constructor
  · intro h
    refine ⟨(B.valuation_le_one_iff x).1 h.le, fun hx hi => ?_⟩
    have h1 : B.valuation x⁻¹ ≤ 1 := (B.valuation_le_one_iff _).2 hi
    have : B.valuation (x * x⁻¹) < 1 := by
      rw [map_mul]
      calc B.valuation x * B.valuation x⁻¹ ≤ B.valuation x * 1 := by gcongr
        _ = B.valuation x := mul_one _
        _ < 1 := h
    rw [mul_inv_cancel₀ hx, map_one] at this
    exact lt_irrefl _ this
  · rintro ⟨hm, hi⟩
    by_cases hx : x = 0
    · rw [hx, map_zero]; exact zero_lt_one
    refine lt_of_le_of_ne ((B.valuation_le_one_iff x).2 hm) fun he => hi hx ?_
    rw [← B.valuation_le_one_iff, map_inv₀, he, inv_one]

theorem comap_valuation_lt_one_iff₁₁ {F K : Type} [Field F] [Field K] (A : ValuationSubring K) (f : F →+* K)
    (x : F) : (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_notMem₉, valuation_lt_one_iff_mem_and_inv_notMem₉, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    map_inv₀, Ne, Ne, map_eq_zero]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem valuation_algebraMap_lt_one_iff₃ (P : HPlace k K) (c : k) :
    P.1.valuation (algebraMap k K c) < 1 ↔ c = 0 := by
  constructor
  · intro h
    by_contra hc
    have := ((valuation_lt_one_iff_mem_and_inv_notMem₉ P.1 _).1 h).2 (by simpa using hc)
    rw [← map_inv₀] at this
    exact this (P.2.1 _)
  · rintro rfl; rw [map_zero, map_zero]; exact zero_lt_one

theorem valuation_algebraMap_eq_one_of_ne_zero₆ (P : HPlace k K) {c : k} (hc : c ≠ 0) :
    P.1.valuation (algebraMap k K c) = 1 :=
  le_antisymm ((P.1.valuation_le_one_iff _).2 (P.2.1 c))
    (not_lt.1 fun h => hc ((valuation_algebraMap_lt_one_iff₃ P c).1 h))

theorem coeff_eq_zero_of_valuation_sum_le_pow (V : HPlace k K) {u : K} (hu : IsUnif V u) :
    ∀ (r : ℕ) (a : Fin r → k),
      V.1.valuation (∑ i, algebraMap k K (a i) * u ^ (i : ℕ)) ≤ V.1.valuation u ^ r →
      ∀ i, a i = 0 := by
  intro r
  induction r with
  | zero => intro a _ i; exact i.elim0
  | succ r ih =>
    intro a h
    rw [Fin.sum_univ_succ] at h
    set S : K := ∑ i : Fin r, algebraMap k K (a i.succ) * u ^ (i : ℕ) with hS
    have hsplit : ∑ i : Fin r, algebraMap k K (a i.succ) * u ^ ((i.succ : Fin (r+1)) : ℕ) = u * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ]; ring
    rw [hsplit] at h
    have hu1 : V.1.valuation u ≤ 1 := hu.1.le
    have hSm : S ∈ V.1 := by
      rw [hS]
      refine V.1.sum_mem fun i _ => V.1.mul_mem _ _ (V.2.1 _) (V.1.pow_mem ((V.1.valuation_le_one_iff u).1 hu1) _)
    have hSv : V.1.valuation S ≤ 1 := (V.1.valuation_le_one_iff _).2 hSm
    have huS : V.1.valuation (u * S) < 1 := by
      rw [map_mul]
      calc V.1.valuation u * V.1.valuation S ≤ V.1.valuation u * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact hu.1
    have ha0 : a 0 = 0 := by
      by_contra h0
      have hv1 := valuation_algebraMap_eq_one_of_ne_zero₆ V h0
      have heq : V.1.valuation (algebraMap k K (a 0) * u ^ ((0 : Fin (r+1)) : ℕ) + u * S) = 1 := by
        rw [Fin.val_zero, pow_zero, mul_one,
          Valuation.map_add_eq_of_lt_left _ (by rw [hv1]; exact huS), hv1]
      rw [heq] at h
      have : V.1.valuation u ^ (r + 1) < 1 := pow_lt_one₀ zero_le hu.1 (Nat.succ_ne_zero r)
      exact lt_irrefl _ (lt_of_le_of_lt h this)
    rw [ha0, map_zero, zero_mul, zero_add, map_mul, pow_succ, mul_comm (V.1.valuation u ^ r)] at h
    have hne := Voc_unif_ne_zero V hu
    have h2 : V.1.valuation S ≤ V.1.valuation u ^ r :=
      (mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 hne)).1 h
    have := ih (fun i => a i.succ) h2
    intro i
    refine Fin.cases ha0 (fun j => this j) i

theorem valuation_det_lt_one_iff_det_eq_zero (P : HPlace k K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) k) (hM : ∀ i j, M i j ∈ P.1)
    (hMA : ∀ i j, P.1.valuation (M i j - algebraMap k K (A i j)) < 1) :
    P.1.valuation M.det < 1 ↔ A.det = 0 := by
  set M' : Matrix (Fin n) (Fin n) P.1 := fun i j => ⟨M i j, hM i j⟩
  set A' : Matrix (Fin n) (Fin n) P.1 := fun i j => ⟨algebraMap k K (A i j), P.2.1 _⟩
  have eM : M.det = P.1.subtype M'.det := by
    rw [RingHom.map_det]; rfl
  have eA : algebraMap k K A.det = P.1.subtype A'.det := by
    rw [RingHom.map_det, RingHom.map_det]; rfl
  set q := Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.1)
  have hq : q.mapMatrix M' = q.mapMatrix A' := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Ideal.Quotient.eq, ValuationSubring.valuation_lt_one_iff]
    exact hMA i j
  have hdet : q M'.det = q A'.det := by
    rw [RingHom.map_det, RingHom.map_det, hq]
  rw [← valuation_algebraMap_lt_one_iff₃ P, eM, eA]
  change P.1.valuation (M'.det : K) < 1 ↔ P.1.valuation (A'.det : K) < 1
  rw [← ValuationSubring.valuation_lt_one_iff, ← ValuationSubring.valuation_lt_one_iff,
    ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  change q M'.det = 0 ↔ q A'.det = 0
  rw [hdet]

theorem isWeightedHomogeneous_det_of_rows {ι σ R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (w : σ → ℕ)
    (A : Matrix ι ι (MvPolynomial σ R)) (d : ι → ℕ)
    (h : ∀ i j, (A i j).IsWeightedHomogeneous w (d i)) :
    A.det.IsWeightedHomogeneous w (∑ i, d i) := by
  rw [Matrix.det_apply]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro τ _
  have hp : (∏ i, A (τ i) i).IsWeightedHomogeneous w (∑ i, d i) := by
    have := MvPolynomial.IsWeightedHomogeneous.prod (w := w) Finset.univ (fun i => A (τ i) i)
      (fun i => d (τ i)) (fun i _ => h _ _)
    rwa [Equiv.sum_comp τ d] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.neg

end G
end PadicSections
