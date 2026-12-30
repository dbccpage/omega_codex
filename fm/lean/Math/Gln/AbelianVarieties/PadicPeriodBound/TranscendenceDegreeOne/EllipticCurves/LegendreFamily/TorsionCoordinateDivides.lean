import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.SigmaDifferentialEquation

open Complex
noncomputable section
namespace MumfordTateTateForms.LG
variable {t : ℂ} {s : Fin 4 → ℂ → ℂ} {P η : Fin 2 → ℂ}

theorem exists_coeff_two_terms {κ R : Type} [Fintype κ] [DecidableEq κ] [CommRing R] (p q : κ) (a b : R) : ∃ c : κ → R,
    ∀ (φ : R →+* ℂ) (f : κ → ℂ), ∑ r, φ (c r) * f r = φ a * f p + φ b * f q :=
  ⟨Pi.single p a + Pi.single q b, fun φ f => by
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite φ]⟩

theorem exists_sigma_addition_formula {R : Type} [CommRing R] (τ : R) (i j : Fin 4) : ∃ c : F4 → R, ∀ (φ : R →+* ℂ) {s P η}, IsSig (φ τ) s P η → ∀ z w,
    s i (z + w) * s j (z - w) = ∑ p, φ (c p) * (s p.1 z * s p.2.1 z * (s p.2.2.1 w * s p.2.2.2 w)) := by
  obtain ⟨c, hc⟩ := exists_coeff_two_terms (fiP i j) (sigmaExponentTable i j) 1 (sigmaCoefficientMatrix τ i j)
  exact ⟨c, fun φ s P η h z w => by rw [hc, h.add, map_sigmaCoefficientMatrix]; simp [fiT, sigmaMonomial]⟩

theorem exists_sigma_pow_four_eq_sum_double {R : Type} [CommRing R] (τ u f : R) (i : Fin 4) : ∃ c : Fin 4 → R, ∀ (φ : R →+* ℂ) {s P η}, IsSig (φ τ) s P η →
    φ u * (φ τ * (1 - φ τ)) = 1 → 2 * φ f = 1 → ∀ z, s i z ^ 4 = ∑ p, φ (c p) * s p (z + z) := by
  let xy : Fin 4 → R := ![0, 0, -(f * τ * u), f * τ * u]
  let yy : Fin 4 → R := ![0, f, f - f * τ * u, f * τ * u]
  let xx : Fin 4 → R := ![0, -(f * (1 - τ) * u), -(f * τ * u), f * u]
  refine ⟨fun p => ![xx p, yy p, yy p - 2 * xy p + xx p, yy p - 2 * τ * xy p + τ ^ 2 * xx p] i, fun φ s P η h hu hf z => ?_⟩
  have := h.q1 z; have := h.q2 z
  fin_cases i <;> simp [xx, xy, yy, h.dbl, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, map_ofNat] <;> grind

theorem exists_wronskian_eq_quadratic {R : Type} [CommRing R] (τ : R) (i j : Fin 4) : ∃ c : Fin 4 × Fin 4 → R, ∀ (φ : R →+* ℂ) {s P η}, IsSig (φ τ) s P η → ∀ z,
    deriv (s i) z * s j z - s i z * deriv (s j) z = ∑ p, φ (c p) * (s p.1 z * s p.2 z) := by
  obtain ⟨c, hc⟩ := exists_coeff_two_terms (if i = 0 ∨ j = 0 then (fiP i j).2.2 else (0, (sigmaExponentTable i j).2.1)) 0 (if i = j then 0 else sigmaCoefficientMatrix τ i j) 0
  exact ⟨c, fun φ s P η h z => by rw [hc, h.sigma_wronskian_eq]; split_ifs <;> simp [map_sigmaCoefficientMatrix]⟩

theorem exists_hessian_eq_quadratic {R : Type} [CommRing R] (τ : R) (i : Fin 4) : ∃ c : Fin 4 × Fin 4 → R, ∀ (φ : R →+* ℂ) {s P η}, IsSig (φ τ) s P η → ∀ z,
    s i z * deriv (deriv (s i)) z - deriv (s i) z * deriv (s i) z = ∑ p, φ (c p) * (s p.1 z * s p.2 z) := by
  obtain ⟨c, hc⟩ := exists_coeff_two_terms ((1, 1) : Fin 4 × Fin 4) (0, 0) (![-1, 0, -1, -τ] i) (![0, -τ, τ, τ] i)
  exact ⟨c, fun φ s P η h z => by rw [hc, h.hs]; fin_cases i <;> simp⟩

set_option maxHeartbeats 1000000 in
theorem IsSig.riemannTheta₂ (h : IsSig t s P η) (K : IntermediateField ℚ ℂ) (ht : t ∈ K) (i j) :
    ∃ (p q : Fin 4) (κ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K), s p 0 ≠ 0 ∧ s q 0 ≠ 0 ∧ ∀ z c a, s i (z + c) * s j (z - c) * (s p a * s q a) =
      ∑ r, ∑ r', ∑ u, ∑ u', (κ r r' u u' : ℂ) * (s r z * s r' z * (s u (a + c) * s u' (a - c))) := by
  obtain ⟨τ, e⟩ : ∃ τ : K, (τ : ℂ) = t := ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : K, 2 * (f : ℂ) = 1 := ⟨⟨2⁻¹, by simp⟩, by simp⟩
  obtain ⟨u, hu⟩ : ∃ u : K, (u : ℂ) * (1 - t) = 1 :=
    ⟨⟨(1 - t)⁻¹, inv_mem (sub_mem (one_mem _) ht)⟩, inv_mul_cancel₀ (sub_ne_zero.2 h.ne.2.symm)⟩
  let Sp := fun m n p q : Fin 4 => ∃ μ : Fin 4 → Fin 4 → K, ∀ a c, s m c * s n c * (s p a * s q a) =
    ∑ u, ∑ u', (μ u u' : ℂ) * (s u (a + c) * s u' (a - c))
  have a1 : Sp 0 1 2 3 := ⟨![![0, f, 0, 0], ![-f, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have b1 : Sp 2 3 2 3 := ⟨![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, f], ![0, 0, f, 0]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have c1 : Sp 3 2 2 3 := ⟨![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, f], ![0, 0, f, 0]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have a2 : Sp 0 2 3 1 := ⟨![![0, 0, f, 0], ![0, 0, 0, 0], ![-f, 0, 0, 0], ![0, 0, 0, 0]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have b2 : Sp 3 1 3 1 := ⟨![![0, 0, 0, 0], ![0, 0, 0, f], ![0, 0, 0, 0], ![0, f, 0, 0]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have c2 : Sp 1 3 3 1 := ⟨![![0, 0, 0, 0], ![0, 0, 0, f], ![0, 0, 0, 0], ![0, f, 0, 0]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have a3 : Sp 0 3 1 2 := ⟨![![0, 0, 0, f], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-f, 0, 0, 0]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have b3 : Sp 1 2 1 2 := ⟨![![0, 0, 0, 0], ![0, 0, f, 0], ![0, f, 0, 0], ![0, 0, 0, 0]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have c3 : Sp 2 1 1 2 := ⟨![![0, 0, 0, 0], ![0, 0, f, 0], ![0, f, 0, 0], ![0, 0, 0, 0]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have d0 : Sp 0 0 1 1 := ⟨![![-f, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -(f * u), 0], ![0, 0, 0, f * u]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have d1 : Sp 1 1 1 1 := ⟨![![0, 0, 0, 0], ![0, f, 0, 0], ![0, 0, f - f * u, 0], ![0, 0, 0, f * u]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have d2 : Sp 2 2 1 1 := ⟨![![f, 0, 0, 0], ![0, f, 0, 0], ![0, 0, f, 0], ![0, 0, 0, 0]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  have d3 : Sp 3 3 1 1 := ⟨![![f * τ, 0, 0, 0], ![0, f, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, f]], fun a c => by
    have := h.q1 a; have := h.q2 a; have := h.q1 c; have := h.q2 c
    simp [h.add, Fin.sum_univ_four, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, e]; grind⟩
  obtain ⟨p, q, hp, hq, ⟨μ, hμ⟩, ν, hν⟩ : ∃ p q, s p 0 = 1 ∧ s q 0 = 1 ∧ Sp (fiP i j).2.2.1 (fiP i j).2.2.2 p q ∧
      Sp (sigmaExponentTable i j).2.2.1 (sigmaExponentTable i j).2.2.2 p q := by
    fin_cases i <;> fin_cases j
    exacts [⟨1, 1, h.o1, h.o1, d1, d0⟩, ⟨2, 3, h.o2, h.o3, b1, a1⟩, ⟨3, 1, h.o3, h.o1, b2, a2⟩, ⟨1, 2, h.o1, h.o2, b3, a3⟩,
      ⟨2, 3, h.o2, h.o3, b1, a1⟩, ⟨1, 1, h.o1, h.o1, d1, d0⟩, ⟨1, 2, h.o1, h.o2, b3, a3⟩, ⟨3, 1, h.o3, h.o1, c2, a2⟩,
      ⟨3, 1, h.o3, h.o1, b2, a2⟩, ⟨1, 2, h.o1, h.o2, c3, a3⟩, ⟨1, 1, h.o1, h.o1, d2, d0⟩, ⟨2, 3, h.o2, h.o3, b1, a1⟩,
      ⟨1, 2, h.o1, h.o2, b3, a3⟩, ⟨3, 1, h.o3, h.o1, b2, a2⟩, ⟨2, 3, h.o2, h.o3, c1, a1⟩, ⟨1, 1, h.o1, h.o1, d3, d0⟩]
  choose κ hκ using fun u u' => exists_coeff_two_terms ((fiP i j).1, (fiP i j).2.1) ((sigmaExponentTable i j).1, (sigmaExponentTable i j).2.1) (μ u u') (sigmaCoefficientMatrix τ i j * ν u u')
  refine ⟨p, q, fun r r' u u' => κ u u' (r, r'), by simp [hp], by simp [hq], fun z c a => ?_⟩
  rw [← Fintype.sum_prod_type' (f := fun r r' => ∑ u, ∑ u', (κ u u' (r, r') : ℂ) * (s r z * s r' z * (s u (a + c) * s u' (a - c)))), Finset.sum_comm]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4 × Fin 4)))]
  have k := fun u u' => hκ u u' (algebraMap K ℂ) fun r => s r.1 z * s r.2 z * (s u (a + c) * s u' (a - c))
  simp only [map_mul, map_sigmaCoefficientMatrix] at k
  simp only [IntermediateField.algebraMap_apply, e] at k
  have m := hμ a c; have n := hν a c
  rw [h.add]
  simp only [k, fiT, sigmaMonomial, Fin.sum_univ_four] at m n ⊢
  linear_combination s (fiP i j).1 z * s (fiP i j).2.1 z * m + sigmaCoefficientMatrix t i j * s (sigmaExponentTable i j).1 z * s (sigmaExponentTable i j).2.1 z * n

theorem torsion_coordinate_dvd {A : Type} [CommRing A] (t : A) (w : ℕ → Fin 4 → A) (l : ℕ) (hl : l.Prime) (ho : Odd l)
    (add : ∀ j k i i', w (j + 2 * k) i * w j i' = fiT t (w (j + k)) (w k) i i') (w0 : w 0 = ![0, 1, 1, 1]) (per : ∀ j, w (j + l) = w j)
    (q1 : ∀ j, w j 2 ^ 2 = w j 1 ^ 2 - w j 0 ^ 2) (q2 : ∀ j, w j 3 ^ 2 = w j 1 ^ 2 - t * w j 0 ^ 2)
    (reg : ∀ j, ¬l ∣ j → IsLeftRegular (w j 0)) : w 1 0 ∣ l := by
  have perm : ∀ k j, w (j + l * k) = w j := fun k j => by
    induction k with
    | zero => rfl
    | succ k ih => rw [mul_add, mul_one, ← add_assoc, per, ih]
  have dbl : ∀ k i, w (2 * k) i = fiT t (w k) (w k) i 1 := fun k i => by simpa [w0] using add 0 k i 1
  have d0 : ∀ k, w k 0 * w k 1 ∣ w (2 * k) 0 := fun k => ⟨2 * w k 2 * w k 3, by simp [dbl, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix]; ring⟩
  have un : ∀ j, IsUnit (w j 1) := fun j => by
    by_cases c : l ∣ j
    · obtain ⟨k, rfl⟩ := c
      have := perm k 0
      rw [zero_add] at this
      simp [this, w0]
    have d : ∀ r, w j 0 * w j 1 ∣ w (2 ^ (r + 1) * j) 0 := fun r => by
      induction r with
      | zero => simpa using d0 j
      | succ r ih => rw [pow_succ', mul_assoc]; exact (ih.mul_right _).trans (d0 _)
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add Nat.one_le_two_pow).1 (Nat.ModEq.pow_totient (x := 2) (n := l) (by simpa using ho)).symm
    obtain ⟨g, hg⟩ := d (l.totient - 1)
    rw [Nat.sub_add_cancel (Nat.totient_pos.2 hl.pos), hk, add_mul, one_mul, mul_assoc, perm] at hg
    exact IsUnit.of_mul_eq_one g (reg j c (by simpa [mul_assoc] using hg.symm))
  have a0 := fun j => add j 1 0 1
  have a1 := fun j => add j 1 1 1
  simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix] at a0 a1
  have dv : ∀ j, w 1 0 ∣ w j 0 := fun j => by
    induction j using Nat.twoStepInduction with
    | zero => simp [w0]
    | one => rfl
    | more j _ ih =>
      obtain ⟨g, hg⟩ := ih
      refine (un j).dvd_mul_right.1 ⟨g * w (j + 1) 1 * (w 1 2 * w 1 3) + w (j + 1) 2 * w (j + 1) 3 * w 1 1, ?_⟩
      rw [a0, hg]; ring
  have cd : ∀ j, ∃ x y, w j 2 = w j 1 + w 1 0 ^ 2 * x ∧ w j 3 = w j 1 + w 1 0 ^ 2 * y := fun j => by
    obtain ⟨r, hr⟩ := ho
    obtain ⟨k, hk⟩ : ∃ k, w j = w (2 * k) := ⟨j * (r + 1), by rw [← perm j j, hr]; congr 1; ring⟩
    obtain ⟨g, hg⟩ := dv k
    have := q1 k; have := q2 k
    refine ⟨-2 * g ^ 2 * w k 3 ^ 2, -2 * t * g ^ 2 * w k 2 ^ 2, ?_, ?_⟩ <;> simp [hk, dbl, fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix] <;> grind
  have fo : ∀ j, w 1 0 ^ 2 ∣ w j 0 * w 1 1 - j * w 1 0 * w j 1 := fun j => by
    induction j using Nat.twoStepInduction with
    | zero => simp [w0]
    | one => simp
    | more j _ ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨x, y, hx, hy⟩ := cd 1
      obtain ⟨x', y', hx', hy'⟩ := cd (j + 1)
      refine (un j).dvd_mul_right.1 ?_
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      set φ := Ideal.Quotient.mk (Ideal.span {w 1 0 ^ 2})
      have z : φ (w 1 0) ^ 2 = 0 := by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
      have b0 := congrArg φ (a0 j); have b1 := congrArg φ (a1 j); have b2 := congrArg φ hg
      rw [hx, hy, hx', hy'] at b0
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_natCast, z, zero_mul, add_zero] at b0 b1 b2 ⊢
      push_cast at b2 ⊢
      linear_combination φ (w 1 1) * b0 - (j + 2) * φ (w 1 0) * b1 + φ (w (j + 1) 1) * φ (w 1 1) ^ 2 * b2 +
        (j + 2) * φ (w 1 0) * φ t * φ (w (j + 1) 0) ^ 2 * z
  obtain ⟨g, hg⟩ := fo l
  have := per 0
  rw [zero_add] at this
  refine ⟨-g, reg 1 hl.not_dvd_one ?_⟩
  simp [this, w0] at hg
  dsimp only
  linear_combination -hg

end MumfordTateTateForms.LG
