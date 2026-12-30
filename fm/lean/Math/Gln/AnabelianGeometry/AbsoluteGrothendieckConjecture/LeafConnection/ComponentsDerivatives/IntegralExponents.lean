import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ExponentialSumProjectorModule

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : Type} [NormedField E] {h : ℕ}

def translationsIsometric (p : ℕ) [Fact p.Prime] (e : ℂ_[p] →+* E) (Λ : Subring E) (b : (Fin h → ℤ_[p]) → E) (k : ℕ) : Prop :=
  ∀ (T : Finset (Fin h → ℤ)) (x : (Fin h → ℤ) → E) (y : Fin h → ℂ_[p]), (∀ a ∈ T, x a ∈ Λ) →
    (∀ l, ‖y l - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k)) →
    ‖∑ a ∈ T, e (∏ l, y l ^ a l) * x a * b fun l => (a l : ℤ_[p])‖ = ‖∑ a ∈ T, x a * b fun l => (a l : ℤ_[p])‖

variable {e : ℂ_[p] →+* E} {Λ : Subring E} {b : (Fin h → ℤ_[p]) → E} {k : ℕ}

lemma sum_image_fiber_mul {ι κ : Type} [DecidableEq κ] (s : Finset ι) (n : ι → κ) (x : ι → E) (φ : κ → E) :
    ∑ a ∈ s.image n, (∑ j ∈ s with n j = a, x j) * φ a = ∑ j ∈ s, x j * φ (n j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image n) (g := n) (fun j hj => mem_image_of_mem n hj)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]

lemma norm_sum_translate_eq (H : translationsIsometric p e Λ b k) {ι : Type} (s : Finset ι) (n : ι → Fin h → ℤ) (x : ι → E)
    (hx : ∀ j ∈ s, x j ∈ Λ) (y : Fin h → ℂ_[p]) (hy : ∀ l, ‖y l - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k)) :
    ‖∑ j ∈ s, x j * (e (∏ l, y l ^ n j l) * b fun l => (n j l : ℤ_[p]))‖ =
      ‖∑ j ∈ s, x j * b fun l => (n j l : ℤ_[p])‖ := by
  classical
  have := H (s.image n) (fun a => ∑ j ∈ s with n j = a, x j) y
    (fun a _ => Λ.sum_mem fun j hj => hx j (mem_filter.1 hj).1) hy
  rw [sum_image_fiber_mul s n x (fun a => b fun l => (a l : ℤ_[p]))] at this
  rw [← this, ← sum_image_fiber_mul s n x (fun a => e (∏ l, y l ^ a l) * b fun l => (a l : ℤ_[p]))]
  congr 1
  exact sum_congr rfl fun a _ => by ring

lemma padicComplex_norm_prime₅ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have := PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [Padic.norm_p] at this
  rw [← this]
  congr 1
  simp

lemma one_lt_prime_real₆ : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

lemma exists_norm_pow_prime_pow_eq_inv (k : ℕ) : ∃ c : ℂ_[p], c ≠ 0 ∧ ‖c‖ ^ p ^ k = (p : ℝ)⁻¹ ∧ ‖c‖ = (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hk : 0 < p ^ k := pow_pos hp k
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hk
  have h1 : ‖c‖ ^ p ^ k = (p : ℝ)⁻¹ := by rw [← norm_pow, hc, padicComplex_norm_prime₅]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨c, ?_, h1, ?_⟩
  · rintro rfl
    rw [norm_zero, zero_pow hk.ne'] at h1
    exact (inv_pos.2 hp').ne h1
  · rw [← Real.pow_rpow_inv_natCast (norm_nonneg c) hk.ne', h1, Real.inv_rpow hp'.le, ← Real.rpow_neg hp'.le]
    congr 1
    push_cast
    ring

lemma cls_int [IsUltrametricDist E] (he : ∀ x, ‖e x‖ = ‖x‖)
    (hres : ∀ S : Finset ℂ_[p], ∃ x : ℂ_[p], ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖)
    (H : translationsIsometric p e Λ b k) {ι : Type} (s : Finset ι) (n : ι → Fin h → ℤ) (x : ι → E)
    (hx : ∀ j ∈ s, x j ∈ Λ) (a : Fin h → ℤ) (s' : Finset ι)
    (hs : ∀ j, j ∈ s' ↔ j ∈ s ∧ ∀ l, ((p ^ k : ℕ) : ℤ) ∣ n j l - a l) :
    ‖∑ j ∈ s', x j * b fun l => (n j l : ℤ_[p])‖ ≤ (p : ℝ) ^ h * ‖∑ j ∈ s, x j * b fun l => (n j l : ℤ_[p])‖ := by
  classical
  letI : Algebra ℂ_[p] E := e.toAlgebra
  obtain ⟨c, hc0, hc1, hc2⟩ := exists_norm_pow_prime_pow_eq_inv (p := p) k
  have hc : ‖c‖ < 1 := by
    by_contra hh
    have := one_le_pow₀ (n := p ^ k) (not_lt.1 hh)
    rw [hc1] at this
    exact absurd (inv_lt_one_of_one_lt₀ (one_lt_prime_real₆ (p := p))) (not_lt.2 this)
  have key := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.classProjectorBoundModule_thm ℂ_[p] E (fun x => ‖x‖) (fun x => norm_nonneg x)
    (fun x y => IsUltrametricDist.norm_add_le_max x y)
    (fun c x => by rw [Algebra.smul_def, norm_mul]; exact le_of_eq (congrArg (· * ‖x‖) (he c))) hres p Fact.out
    padicComplex_norm_prime₅ k h c hc0 hc hc1.ge (s.image n)
    (fun m => (∑ j ∈ s with n j = m, x j) * b fun l => (m l : ℤ_[p]))
    ‖∑ j ∈ s, x j * b fun l => (n j l : ℤ_[p])‖ (fun Y hY => by
      rw [← norm_sum_translate_eq H s n x hx Y (fun l => hc2 ▸ hY l),
        ← sum_image_fiber_mul s n x (fun a => e (∏ l, Y l ^ a l) * b fun l => (a l : ℤ_[p]))]
      refine le_of_eq (congrArg _ (sum_congr rfl fun m _ => ?_))
      rw [Algebra.smul_def]
      change e _ * _ = _
      ring) a
  refine le_trans (le_of_eq (congrArg _ ?_)) key
  rw [← sum_image_fiber_mul s' n x (fun a => b fun l => (a l : ℤ_[p]))]
  refine sum_congr ?_ fun m hm => ?_
  · ext m
    simp only [mem_image, mem_filter, hs]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨j, h1, rfl⟩, h2⟩
    · rintro ⟨⟨j, h1, rfl⟩, h2⟩
      exact ⟨j, ⟨h1, h2⟩, rfl⟩
  · congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, hs]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨⟨h1, (mem_filter.1 hm).2⟩, rfl⟩

lemma sum_primitiveRoot_pow_mul_pow {K : Type} [Field K] {N : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ N) {i : ℕ} (hN : 2 ≤ N) (hi : i < N) :
    ∑ t ∈ range N, (ζ ^ t) ^ (N - 1) * (ζ ^ t) ^ i = if i = 1 then (N : K) else 0 := by
  have e1 : ∀ t, (ζ ^ t) ^ (N - 1) * (ζ ^ t) ^ i = (ζ ^ (N - 1 + i)) ^ t := fun t => by
    rw [← pow_add, ← pow_mul, ← pow_mul, mul_comm]
  simp only [e1]
  split_ifs with h1
  · rw [h1, Nat.sub_add_cancel (by omega), hζ.pow_eq_one]
    simp
  · have hne : ζ ^ (N - 1 + i) ≠ 1 := by
      rw [Ne, hζ.pow_eq_one_iff_dvd]
      rintro ⟨c, hc⟩
      rcases c with _ | _ | c
      · omega
      · omega
      · have : N * (c + 1 + 1) = N * c + 2 * N := by ring
        omega
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one]
    simp

lemma sum_primitiveRoot_pow_mul_add_one_pow {K : Type} [Field K] {N : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hN : 2 ≤ N) (q : K) {n : ℕ}
    (hn : n < N) : ∑ t ∈ range N, (ζ ^ t) ^ (N - 1) * (ζ ^ t * q + 1) ^ n = N * q * n := by
  simp only [add_pow, mul_sum, mul_pow, one_pow, mul_one]
  rw [sum_comm]
  have : ∀ i ∈ range (n + 1), ∑ t ∈ range N, (ζ ^ t) ^ (N - 1) * ((ζ ^ t) ^ i * q ^ i * (n.choose i : K)) =
      if i = 1 then (N : K) * q * n else 0 := fun i hi => by
    have := sum_primitiveRoot_pow_mul_pow hζ hN (i := i) (by have := mem_range.1 hi; omega)
    simp only [← mul_assoc, ← sum_mul, this]
    split_ifs with h1
    · subst h1; simp
    · simp
  rw [sum_congr rfl this, sum_ite_eq']
  split_ifs with h1
  · rfl
  · have : n = 0 := by simp at h1; omega
    simp [this]

lemma norm_sum_exponent_derivative_le [IsUltrametricDist E] (he : ∀ x, ‖e x‖ = ‖x‖) (H : translationsIsometric p e Λ b k) {ι : Type} (s : Finset ι)
    (n : ι → Fin h → ℕ) (x : ι → E) (hx : ∀ j ∈ s, x j ∈ Λ) (l0 : Fin h) :
    ‖∑ j ∈ s, x j * (n j l0 : E) * b fun l => (n j l : ℤ_[p])‖ ≤ p * ‖∑ j ∈ s, x j * b fun l => (n j l : ℤ_[p])‖ := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 := one_lt_prime_real₆ (p := p)
  set M := s.sup (fun j => n j l0) + 1 with hM
  set N := p * M + 1 with hN
  have hMN : M < N := by nlinarith
  have hN2 : 2 ≤ N := by omega
  haveI : NeZero ((N : ℕ) : ℂ_[p]) := ⟨by exact_mod_cast (by omega : N ≠ 0)⟩
  haveI : NeZero N := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] N
  have hζn : ‖ζ‖ = 1 := by
    have := congrArg norm hζ.pow_eq_one
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
  have hNn : ‖(N : ℂ_[p])‖ = 1 := by
    have h1 : ‖(p : ℂ_[p]) * M‖ < ‖(1 : ℂ_[p])‖ := by
      rw [norm_mul, padicComplex_norm_prime₅, norm_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ M))
        (inv_lt_one_of_one_lt₀ hp1)
    rw [hN]; push_cast
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne, max_eq_right h1.le, norm_one]
  set F := ‖∑ j ∈ s, x j * b fun l => (n j l : ℤ_[p])‖ with hF
  have hy : ∀ t : ℕ, ‖∑ j ∈ s, x j * (e ((ζ ^ t * p + 1) ^ n j l0) * b fun l => (n j l : ℤ_[p]))‖ = F := fun t => by
    have := norm_sum_translate_eq H s (fun j l => (n j l : ℤ)) x hx (Function.update 1 l0 (ζ ^ t * p + 1)) fun l => by
      by_cases hl : l = l0
      · subst hl
        rw [Function.update_self, add_sub_cancel_right, norm_mul, norm_pow, hζn, one_pow, one_mul, padicComplex_norm_prime₅,
          ← Real.rpow_neg_one]
        refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
        rw [le_div_iff₀ (by positivity)]
        have := one_le_pow₀ (n := k) hp1.le
        linarith
      · rw [Function.update_of_ne hl]
        simp only [Pi.one_apply, sub_self, norm_zero]
        positivity
    simp only [Int.cast_natCast, zpow_natCast] at this
    rw [hF, ← this]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [prod_eq_single l0 (fun l _ hl => by rw [Function.update_of_ne hl]; simp) (by simp), Function.update_self]
  have e1 : e (N * p) * ∑ j ∈ s, x j * (n j l0 : E) * b (fun l => (n j l : ℤ_[p])) =
      ∑ t ∈ range N, e ((ζ ^ t) ^ (N - 1)) *
        ∑ j ∈ s, x j * (e ((ζ ^ t * p + 1) ^ n j l0) * b fun l => (n j l : ℤ_[p])) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hj' : n j l0 < N := by
      have := le_sup (f := fun j => n j l0) hj
      omega
    have := congrArg e (sum_primitiveRoot_pow_mul_add_one_pow hζ hN2 (p : ℂ_[p]) hj')
    rw [map_sum, map_mul e _ (n j l0 : ℂ_[p]), map_natCast e (n j l0)] at this
    calc _ = e (N * p) * (n j l0 : E) * (x j * b fun l => (n j l : ℤ_[p])) := by ring
      _ = _ := by
        rw [← this, sum_mul]
        exact sum_congr rfl fun t _ => by rw [map_mul]; ring
  have e2 := congrArg norm e1
  rw [norm_mul, he, norm_mul, hNn, one_mul, padicComplex_norm_prime₅] at e2
  have e3 : ‖∑ t ∈ range N, e ((ζ ^ t) ^ (N - 1)) *
      ∑ j ∈ s, x j * (e ((ζ ^ t * p + 1) ^ n j l0) * b fun l => (n j l : ℤ_[p]))‖ ≤ F :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun t _ => by
      rw [norm_mul, hy, he, norm_pow, norm_pow, hζn, one_pow, one_pow, one_mul]
  rw [← e2, inv_mul_le_iff₀ (by positivity)] at e3
  exact e3

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
