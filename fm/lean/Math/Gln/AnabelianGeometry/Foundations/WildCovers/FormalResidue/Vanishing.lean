import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Statements

open PowerSeries

namespace PadicSections
namespace Y

theorem coeff_X_deriv {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX f) = (n : R) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem X_mul_sub_cancel {R : Type*} [CommRing R] (w : R) (M : ℕ) (hw : w ^ M = 0)
    (h : R⟦X⟧) (hh : (X - C w) * h = 0) : h = 0 := by
  have hg := geom_sum₂_mul (X : R⟦X⟧) (C w) M
  rw [← map_pow, hw, map_zero, sub_zero] at hg
  have h2 : X ^ M * h = 0 := by
    rw [← hg, mul_comm _ (X - C w), mul_assoc, mul_comm _ h, ← mul_assoc, hh, zero_mul]
  ext n
  have := congrArg (coeff (n + M)) h2
  rw [mul_comm, coeff_mul_X_pow] at this
  simpa using this


theorem X_sub_C_mul_geom_sum_of_nilpotent {R : Type*} [CommRing R] (w : R) (M P : ℕ) (hw : w ^ M = 0) (hMP : M ≤ P) :
    (X - C w) * (∑ n ∈ Finset.range M, C (w ^ n) * X ^ (P - n)) = X ^ (P + 1) := by
  rw [Finset.mul_sum]
  have key : ∀ n ∈ Finset.range M, (X - C w) * (C (w ^ n) * X ^ (P - n)) =
      C (w ^ n) * X ^ (P + 1 - n) - C (w ^ (n + 1)) * X ^ (P + 1 - (n + 1)) := by
    intro n hn
    have hn' : n < M := Finset.mem_range.mp hn
    rw [show P + 1 - n = P - n + 1 by omega, show P + 1 - (n + 1) = P - n by omega,
      pow_succ, pow_succ, map_mul]
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_range_sub' (fun n => C (w ^ n) * X ^ (P + 1 - n)) M]
  simp [hw]

theorem geom_sum_mul_eq_X_pow_of_nilpotent {R : Type*} [CommRing R] (K : R⟦X⟧) (N M : ℕ) (hL : (K - X ^ N) ^ M = 0) :
    (∑ j ∈ Finset.range M, (-(K - X ^ N)) ^ j * (X ^ N) ^ (M - 1 - j)) * K = X ^ (N * M) := by
  have hg := geom_sum₂_mul (-(K - X ^ N)) (X ^ N) M
  rw [neg_pow, hL, mul_zero, ← pow_mul] at hg
  linear_combination (-1 : R⟦X⟧) * hg


theorem mul_eval_sub_constantCoeff_eq_zero {R : Type*} [CommRing R] (w : R) (Th B K ep E : R⟦X⟧) (N M : ℕ)
    (hN : 1 ≤ N)
    (hB : B * (X - C w) * ep = K * ((N : R⟦X⟧) * C w * ep + X * (X - C w) * E))
    (hL : (K - X ^ N) ^ M = 0) (hw : w ^ M = 0) (hep : IsUnit ep)
    (hc : ∀ j < M, coeff ((j + 1) * N) (Th * B * (K - X ^ N) ^ j) = 0) :
    (N : R) * (∑ n ∈ Finset.range M, w ^ n * coeff n Th - constantCoeff Th) = 0 := by
  have hMP : M ≤ N * M := Nat.le_mul_of_pos_left M hN
  set P := N * M with hPdef
  set G := ∑ j ∈ Finset.range M, (-(K - X ^ N)) ^ j * (X ^ N) ^ (M - 1 - j) with hGdef
  set J := ∑ n ∈ Finset.range M, C (w ^ n) * X ^ (P - n) with hJdef
  have hG : G * K = X ^ P := geom_sum_mul_eq_X_pow_of_nilpotent K N M hL
  have hJ : (X - C w) * J = X ^ (P + 1) := X_sub_C_mul_geom_sum_of_nilpotent w M P hw hMP
  have hcancel : ep * B * G = (N : R⟦X⟧) * ep * (J - X ^ P) + X ^ (P + 1) * E := by
    rw [← sub_eq_zero]
    apply X_mul_sub_cancel w M hw
    rw [pow_succ]
    rw [pow_succ] at hJ
    linear_combination G * hB + ((N : R⟦X⟧) * C w * ep + X * (X - C w) * E) * hG
      - ((N : R⟦X⟧) * ep) * hJ
  obtain ⟨u, hu⟩ := hep
  have hinv : ((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * ep = 1 := by rw [← hu]; exact Units.inv_mul u
  have hBG : B * G = (N : R⟦X⟧) * (J - X ^ P) + X ^ (P + 1) * (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * E) := by
    linear_combination ((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * hcancel - (B * G - (N : R⟦X⟧) * (J - X ^ P)) * hinv
  have h0 : coeff P (Th * (B * G)) = 0 := by
    rw [hGdef, Finset.mul_sum, Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have harith : P - N * (M - 1 - j) = (j + 1) * N := by
      apply tsub_eq_of_eq_add
      rw [hPdef]
      have : M = (M - 1 - j) + (j + 1) := by omega
      conv_lhs => rw [this]
      ring
    have hle : N * (M - 1 - j) ≤ P := by
      rw [hPdef]; exact Nat.mul_le_mul_left N (by omega)
    rw [show Th * (B * ((-(K - X ^ N)) ^ j * (X ^ N) ^ (M - 1 - j))) =
        C ((-1 : R) ^ j) * (X ^ (N * (M - 1 - j)) * (Th * B * (K - X ^ N) ^ j)) by
      rw [neg_pow, ← pow_mul, map_pow, map_neg, map_one]; ring]
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos hle, harith, hc j hj', mul_zero]
  rw [hBG] at h0
  have hsplit : Th * ((N : R⟦X⟧) * (J - X ^ P) + X ^ (P + 1) * (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * E)) =
      C (N : R) * (J * Th - X ^ P * Th) + X ^ (P + 1) * (Th * (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * E)) := by
    rw [map_natCast]; ring
  have h1 : coeff P (X ^ (P + 1) * (Th * (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * E))) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by omega)]
  have h2 : coeff P (X ^ P * Th) = constantCoeff Th := by
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
  have h3 : coeff P (J * Th) = ∑ n ∈ Finset.range M, w ^ n * coeff n Th := by
    rw [hJdef, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n ≤ P := le_trans (Finset.mem_range.mp hn).le hMP
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (Nat.sub_le P n), Nat.sub_sub_self hn']
  rw [hsplit, map_add, coeff_C_mul, map_sub, h1, h2, h3, add_zero] at h0
  exact h0

theorem powerSeries_logDeriv_product_identity {O : Type*} [CommRing O] (w : O) (ep : O⟦X⟧) (n : ℕ) :
    (X * d⁄dX ((X - C w) ^ (n + 1) * ep) - ((n + 1 : ℕ) : O⟦X⟧) * ((X - C w) ^ (n + 1) * ep))
        * (X - C w) * ep =
      ((X - C w) ^ (n + 1) * ep) *
        (((n + 1 : ℕ) : O⟦X⟧) * C w * ep + X * (X - C w) * d⁄dX ep) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [map_sub, derivative_X, derivative_C, sub_zero, smul_eq_mul, nsmul_eq_mul,
    Nat.add_sub_cancel, mul_one]
  push_cast
  ring

theorem coeff_primitive_mul_deriv_eq_zero {O : Type*} [CommRing O] [IsDomain O] [CharZero O] (Th K : O⟦X⟧)
    (n b : ℕ)
    (h : coeff ((b + 1) * (n + 1) - 1) ((K - X ^ (n + 1)) ^ (b + 1) * d⁄dX Th) = 0) :
    coeff ((b + 1) * (n + 1))
      (Th * (X * d⁄dX K - ((n + 1 : ℕ) : O⟦X⟧) * K) * (K - X ^ (n + 1)) ^ b) = 0 := by
  set L := K - X ^ (n + 1) with hL
  set B := X * d⁄dX K - ((n + 1 : ℕ) : O⟦X⟧) * K with hBdef
  have hdL : d⁄dX L = d⁄dX K - ((n + 1 : ℕ) : O⟦X⟧) * X ^ n := by
    rw [hL, map_sub, Derivation.leibniz_pow, derivative_X]
    simp [nsmul_eq_mul]
  have key : X * d⁄dX (Th * L ^ (b + 1)) - (((b + 1) * (n + 1) : ℕ) : O⟦X⟧) * (Th * L ^ (b + 1))
      = X * (L ^ (b + 1) * d⁄dX Th) + ((b + 1 : ℕ) : O⟦X⟧) * (Th * B * L ^ b) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, hdL, hBdef]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    rw [hL]
    push_cast
    ring
  set m := b * (n + 1) + n with hm
  have hm' : (b + 1) * (n + 1) = m + 1 := by rw [hm]; ring
  rw [hm', Nat.add_sub_cancel] at h
  rw [hm']
  have hc := congrArg (coeff (m + 1)) key
  rw [map_sub, coeff_X_deriv, hm', ← map_natCast (C (R := O)), coeff_C_mul, sub_self,
    map_add, coeff_succ_X_mul, h, zero_add, ← map_natCast (C (R := O)), coeff_C_mul] at hc
  have hb : ((b + 1 : ℕ) : O) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
  exact (mul_eq_zero.mp hc.symm).resolve_left hb


theorem constantCoeff_sub_one_mem_span {O : Type*} [CommRing O] (π w : O) (K ep : O⟦X⟧) (N : ℕ)
    (hw : w ∈ Ideal.span {π}) (hK : K = (X - C w) ^ N * ep)
    (hL : ∀ i : ℕ, coeff i (K - X ^ N) ∈ Ideal.span {π}) :
    constantCoeff ep - 1 ∈ Ideal.span {π} := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h1 : map (Ideal.Quotient.mk (Ideal.span {π})) (K - X ^ N) = 0 := by
    ext i
    rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem.mpr (hL i), map_zero]
  rw [map_sub, hK, map_mul, map_pow, map_sub, map_X, map_C,
    Ideal.Quotient.eq_zero_iff_mem.mpr hw, map_zero, sub_zero, map_pow, map_X] at h1
  have h2 := congrArg (coeff N) h1
  rw [map_sub, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_X_pow_self, coeff_map,
    coeff_zero_eq_constantCoeff_apply, map_zero] at h2
  rw [map_sub, map_one]
  exact h2

end Y

theorem formalResidueVanishing_holds : PadicSections.Y.FormalResidueVanishing := by
  intro O _ _ _ π w hcomp hw Th th K ep N hth hK hLpi hres c hval
  subst hth
  rcases N with _ | n
  · simp
  refine IsHausdorff.haus hcomp.toIsHausdorff _ (fun M => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  set I : Ideal O := Ideal.span {π ^ M} with hI
  have hπM : π ^ M ∈ I := Ideal.mem_span_singleton_self _
  choose l hl using fun i => Ideal.mem_span_singleton'.mp (hLpi i)
  have hL0 : K - X ^ (n + 1) = C π * PowerSeries.mk l := by
    ext i
    rw [coeff_C_mul, coeff_mk, ← hl i, mul_comm]
  obtain ⟨w0, hw0⟩ := Ideal.mem_span_singleton'.mp hw
  have hwM : w ^ M ∈ I := by
    rw [← hw0, mul_pow]; exact Ideal.mul_mem_left _ _ hπM
  obtain ⟨e1, he1⟩ := Ideal.mem_span_singleton'.mp (Y.constantCoeff_sub_one_mem_span π w K ep (n + 1) hw hK hLpi)
  let q := Ideal.Quotient.mk I
  let φ := PowerSeries.map q
  have hX : φ X = X := map_X _
  have hKX : φ (K - X ^ (n + 1)) = φ K - X ^ (n + 1) := by rw [map_sub, map_pow, hX]
  have hco : ∀ k, coeff k (φ Th) = q (coeff k Th) := fun k => coeff_map _ _ _
  have hcore := Y.mul_eval_sub_constantCoeff_eq_zero (q w) (φ Th)
    (φ (X * d⁄dX K - ((n + 1 : ℕ) : O⟦X⟧) * K)) (φ K) (φ ep) (φ (d⁄dX ep)) (n + 1) M
    (by omega) ?_ ?_ ?_ ?_ ?_
  rotate_left
  · have h := congrArg φ (Y.powerSeries_logDeriv_product_identity w ep n)
    rw [← hK] at h
    have hX : φ X = X := map_X _
    have hCw : φ (C w) = C (q w) := map_C _ _
    have hXC : φ (X - C w) = X - C (q w) := by rw [map_sub, hX, hCw]
    simp only [map_mul, map_add, hXC, hX, hCw, map_natCast] at h
    exact h
  · rw [← hKX, ← map_pow φ, hL0, mul_pow, ← map_pow C, map_mul, map_C,
      Ideal.Quotient.eq_zero_iff_mem.mpr hπM, map_zero, zero_mul]
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hwM
  · rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, show constantCoeff ep = 1 + e1 * π by rw [he1]; ring,
      map_add, map_one]
    refine IsNilpotent.isUnit_one_add ⟨M, ?_⟩
    rw [← map_pow, mul_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ hπM
  · intro j hj
    rw [← hKX, ← map_pow, ← map_mul, ← map_mul, coeff_map, Y.coeff_primitive_mul_deriv_eq_zero Th K n j (hres (j + 1) (by omega)), map_zero]
  have hmem : ((n + 1 : ℕ) : O) * (∑ k ∈ Finset.range M, w ^ k * coeff k Th - constantCoeff Th)
      ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [← coeff_zero_eq_constantCoeff_apply] at hcore ⊢
    simp only [hco] at hcore
    simpa only [map_mul, map_sub, map_sum, map_pow, coeff_map, map_natCast] using hcore
  obtain ⟨N0, hN0⟩ := hval M
  obtain ⟨t, ht⟩ : ∃ t, max N0 M = M + t := ⟨max N0 M - M, by omega⟩
  have h1 := hN0 (max N0 M) (le_max_left _ _)
  rw [Polynomial.eval, eval₂_trunc_eq_sum_range, ht, Finset.sum_range_add] at h1
  simp only [RingHom.id_apply] at h1
  have htail : ∑ i ∈ Finset.range t, coeff (M + i) Th * w ^ (M + i) ∈ I := by
    refine Ideal.sum_mem _ (fun i _ => ?_)
    rw [pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hwM)
  have hswap : ∑ i ∈ Finset.range M, coeff i Th * w ^ i = ∑ k ∈ Finset.range M, w ^ k * coeff k Th :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hswap] at h1
  have hfin : ((n + 1 : ℕ) : O) * (c - constantCoeff Th) =
      ((n + 1 : ℕ) : O) * (c - (∑ k ∈ Finset.range M, w ^ k * coeff k Th +
        ∑ i ∈ Finset.range t, coeff (M + i) Th * w ^ (M + i)))
      + ((n + 1 : ℕ) : O) * ∑ i ∈ Finset.range t, coeff (M + i) Th * w ^ (M + i)
      + ((n + 1 : ℕ) : O) * (∑ k ∈ Finset.range M, w ^ k * coeff k Th - constantCoeff Th) := by
    ring
  rw [hfin]
  exact I.add_mem (I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ htail)) hmem

end PadicSections
