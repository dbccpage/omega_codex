import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Polynomial ProPGrothendieck.CurveTowers.F

variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)

theorem sl_res : ∃ (κ : Type) (_ : Field κ) (ρ : abvIntegerSubring hv →+* κ), ∀ x, ρ x = 0 ↔ v x < 1 := by
  let M : Ideal (abvIntegerSubring hv) :=
    { carrier := {x | v x < 1}
      add_mem' := fun x y => et_alt hv x y
      zero_mem' := by simp
      smul_mem' := fun c x h => by
        have := abv_mul_lt_of_lt_of_le_one h c.2
        rw [mul_comm] at this
        exact this }
  have : M.IsPrime := ⟨(Ideal.ne_top_iff_one M).2 (by simp [M]), fun {x y} h => by
    by_contra! c
    have h' : v (x * y) < 1 := h
    rw [map_mul] at h'
    exact h'.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.1 c.1) (not_lt.1 c.2))⟩
  refine ⟨FractionRing (abvIntegerSubring hv ⧸ M), inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk M), fun x => ?_⟩
  rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  rfl

def subfieldValuationIntegers (N : Subfield F) : Subring (abvIntegerSubring hv) := N.toSubring.comap (abvIntegerSubring hv).subtype

variable {hv}
theorem sl_ind {N : Subfield F} {z : abvIntegerSubring hv} (S : Subring (abvIntegerSubring hv)) (h : subfieldValuationIntegers hv N ≤ S) (hz : z ∈ S) (g : (subfieldValuationIntegers hv N)[X]) : aeval z g ∈ S := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (h (g.coeff i).2) (pow_mem hz i)

section
variable {κ : Type} [Field κ] {ρ : abvIntegerSubring hv →+* κ} (hρ : ∀ x, ρ x = 0 ↔ v x < 1)

def slk (N : Subfield F) : Subfield κ :=
  { (subfieldValuationIntegers hv N).map ρ with
    inv_mem' := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases h : v x < 1
      · rw [(hρ x).2 h, inv_zero]; exact zero_mem ((subfieldValuationIntegers hv N).map ρ)
      have h1 : v x = 1 := le_antisymm x.2 (not_lt.1 h)
      have x0 : x.1 ≠ 0 := fun c => by simp [c] at h1
      refine ⟨⟨x.1⁻¹, show v _ ≤ 1 by simp [h1]⟩, N.inv_mem hx, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← map_mul, ← map_one ρ]
      congr 1
      exact Subtype.ext (inv_mul_cancel₀ x0) }

include hρ in
theorem sl_h {N : Subfield F} {π : subfieldValuationIntegers hv N} (hπ : ∀ a : subfieldValuationIntegers hv N, v a < 1 → π ∣ a) {z : abvIntegerSubring hv} {f : (subfieldValuationIntegers hv N)[X]} (h0 : aeval z f = 0)
    (h1 : ¬ v (aeval z (derivative f)).1 < 1) : ∃ h : (subfieldValuationIntegers hv N)[X], ¬ v (aeval z h).1 < 1 ∧ ∀ g : (subfieldValuationIntegers hv N)[X], v (aeval z g).1 < 1 → ∃ g' : (subfieldValuationIntegers hv N)[X], aeval z h * aeval z g = π * aeval z g' := by
  let σ : subfieldValuationIntegers hv N →+* slk hρ N := (ρ.comp (subfieldValuationIntegers hv N).subtype).codRestrict _ fun x => ⟨x.1, x.2, rfl⟩
  have sj : Function.Surjective σ := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have key : ∀ g : (subfieldValuationIntegers hv N)[X], aeval (ρ z) (g.map σ) = ρ (aeval z g) := fun g => by
    rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
    rfl
  obtain ⟨f2, e⟩ := minpoly.dvd (slk hρ N) (ρ z) (p := f.map σ) (by rw [key, h0, map_zero])
  obtain ⟨h, rfl⟩ := map_surjective σ sj f2
  refine ⟨h, fun c => h1 ?_, fun g hg => ?_⟩
  · rw [← hρ, ← key] at c ⊢
    rw [← derivative_map, e, derivative_mul]
    simp [c]
  obtain ⟨q, e'⟩ := minpoly.dvd (slk hρ N) (ρ z) (p := g.map σ) (by rw [key, hρ]; exact hg)
  obtain ⟨Q, rfl⟩ := map_surjective σ sj q
  have z0 : (h * g - f * Q).map σ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, e, e']
    ring
  obtain ⟨g', e2⟩ := (C_dvd_iff_dvd_coeff π (h * g - f * Q)).2 fun i => hπ _ ((hρ _).1 (by
    have := congrArg (fun P => (coeff P i).1) z0
    simp only [coeff_map] at this
    exact this))
  refine ⟨g', ?_⟩
  have := congrArg (aeval z) e2
  rw [map_sub, map_mul, map_mul, map_mul, h0, zero_mul, sub_zero, aeval_C] at this
  exact this
end

theorem sl_unif {N : Subfield F} {ϖ x : F} (h : ϖ ∈ N) (h1 : ∀ a ∈ N, a ≠ 0 → ∃ n : ℤ, v a = v ϖ ^ n) (hx : x ∈ N) (x0 : x ≠ 0) (x1 : v x < 1) :
    ∃ π : subfieldValuationIntegers hv N, v π < 1 ∧ ∀ a : subfieldValuationIntegers hv N, v a < 1 → π ∣ a := by
  obtain ⟨m, hm⟩ := h1 x hx x0
  have q0 : 0 < v ϖ := (v.nonneg _).lt_of_ne' fun c => by
    rw [c] at hm
    rcases eq_or_ne m 0 with d | d
    · rw [d, zpow_zero] at hm; exact x1.ne hm
    · rw [zero_zpow _ d] at hm; exact (v.pos x0).ne' hm
  have q1 : v ϖ ≠ 1 := fun c => by rw [c, one_zpow] at hm; exact x1.ne hm
  clear hm
  wlog l : v ϖ < 1 generalizing ϖ
  · refine this (inv_mem h) (fun a ha a0 => ?_) (by simpa using q0) (by simpa using q1) ?_
    · obtain ⟨n, e⟩ := h1 a ha a0
      exact ⟨-n, by simp [e]⟩
    · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.1 l) q1.symm)
  have w0 : ϖ ≠ 0 := fun c => by simp [c] at q0
  refine ⟨⟨⟨ϖ, l.le⟩, h⟩, l, fun a ha => ⟨⟨⟨a.1.1 / ϖ, ?_⟩, N.div_mem a.2 h⟩, Subtype.ext (Subtype.ext (mul_div_cancel₀ _ w0).symm)⟩⟩
  show v _ ≤ 1
  rw [map_div₀, div_le_one q0]
  by_cases a0 : a.1.1 = 0
  · simp [a0]
  obtain ⟨n, e⟩ := h1 a.1.1 a.2 a0
  rw [e] at ha ⊢
  have := (zpow_lt_one_iff_right_of_lt_one₀ q0 l).1 ha
  simpa using zpow_le_zpow_right_of_le_one₀ q0 l.le (show 1 ≤ n by omega)

theorem sl_dec {N : Subfield F} {π : subfieldValuationIntegers hv N} (p1 : v π < 1) (hπ : ∀ a : subfieldValuationIntegers hv N, v a < 1 → π ∣ a) {z : abvIntegerSubring hv} {f : (subfieldValuationIntegers hv N)[X]} (h0 : aeval z f = 0)
    (h1 : ¬ v (aeval z (derivative f)).1 < 1) (g : (subfieldValuationIntegers hv N)[X]) :
    ∃ c ∈ N, ∃ g1 h1 : (subfieldValuationIntegers hv N)[X], v (aeval z g1).1 = 1 ∧ v (aeval z h1).1 = 1 ∧ (aeval z g).1 = c * (aeval z g1).1 / (aeval z h1).1 := by
  by_cases g0 : (aeval z g).1 = 0
  · exact ⟨0, zero_mem _, 1, 1, by simp, by simp, by simp [g0]⟩
  obtain ⟨κ, _, ρ, hρ⟩ := sl_res hv
  obtain ⟨h, a, b⟩ := sl_h hρ hπ h0 h1
  have a1 : v (aeval z h).1 = 1 := le_antisymm (aeval z h).2 (not_lt.1 a)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (v.pos g0) p1
  clear g0
  induction n generalizing g with
  | zero => exact absurd (show v _ ≤ 1 from (aeval z g).2) (by simpa using hn)
  | succ n ih =>
    by_cases c : v (aeval z g).1 < 1
    · obtain ⟨g', e⟩ := b g c
      have e' : (aeval z h).1 * (aeval z g).1 = π.1.1 * (aeval z g').1 := congrArg Subtype.val e
      have e2 := congrArg v e'
      rw [map_mul, map_mul, a1, one_mul] at e2
      rw [e2, pow_succ'] at hn
      obtain ⟨c, cN, g1, h1, x, y, w⟩ := ih g' (lt_of_mul_lt_mul_left hn (v.nonneg _))
      refine ⟨π.1.1 * c, mul_mem π.2 cN, g1, h1 * h, x, by simp [y, a1], ?_⟩
      have : (aeval z h).1 ≠ 0 := fun c => by simp [c] at a1
      rw [map_mul, Subring.coe_mul, ← div_div, eq_div_iff this, mul_comm, e', w]
      ring
    · exact ⟨1, one_mem _, g, 1, le_antisymm (aeval z g).2 (not_lt.1 c), by simp, by simp⟩

theorem sl_bin {p : ℕ} (hp : p.Prime) {A : Type} [CommRing A] (x : A) : ∃ r, (1 + x) ^ p = 1 + x ^ p + p * x + p * x ^ 2 * r := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp (1 : ℤ[X]) X
  have c := congrArg (fun P => coeff P 1) e
  simp only [coeff_one_add_X_pow, coeff_add, one_pow, mul_one, coeff_X_pow, mul_assoc, ← C_eq_natCast, coeff_C_mul, coeff_X_mul, coeff_one] at c
  have c' : r.coeff 0 = 1 := by
    have := hp.one_lt
    simp [this.ne] at c
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linarith)
  have d := r.X_mul_divX_add
  rw [c'] at d
  rw [← d] at e
  have := congrArg (aeval x) e
  refine ⟨aeval x r.divX, ?_⟩
  simp at this
  rw [this]
  ring
end ProPGrothendieck.CurveTowers.T.K
