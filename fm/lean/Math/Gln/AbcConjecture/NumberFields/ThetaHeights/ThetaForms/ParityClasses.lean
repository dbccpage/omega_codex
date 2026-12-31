module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.LowerBounds

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def numeratorParity {M : ℕ} (a : Characteristic g M) : Characteristic g 2 :=
  (fun j => ⟨(a.1 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩, fun j => ⟨(a.2 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩)

def numeratorLift {M : ℕ} (h : 2 ≤ M) (t : Characteristic g 2) : Characteristic g M :=
  (fun j => ⟨t.1 j, (t.1 j).isLt.trans_le h⟩, fun j => ⟨t.2 j, (t.2 j).isLt.trans_le h⟩)

theorem numeratorParity_numeratorLift {M : ℕ} (h : 2 ≤ M) (t : Characteristic g 2) :
    numeratorParity (numeratorLift h t) = t :=
  Prod.ext (funext fun j => Fin.ext (Nat.mod_eq_of_lt (t.1 j).isLt))
    (funext fun j => Fin.ext (Nat.mod_eq_of_lt (t.2 j).isLt))

theorem sameParity_iff_numeratorParity_eq {M : ℕ} (a b : Characteristic g M) :
    SameParity a b ↔ numeratorParity a = numeratorParity b := by
  simp [SameParity, numeratorParity, Prod.ext_iff, funext_iff, Fin.ext_iff, forall_and]


theorem norm_levelRoot_eq_one (M : ℕ) : ‖levelRoot M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [levelRoot, h, norm_exp_ofReal_mul_I]

theorem one_div_le_abs_add_div_of_odd {M x : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (hx : x % 2 = 1) (n : ℤ) :
    1 / (M : ℝ) ≤ |(n : ℝ) + (x : ℝ) / M| := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have key : (n : ℝ) + (x : ℝ) / M = ((n * M + x : ℤ) : ℝ) / M := by
    push_cast
    field_simp
  have hne : n * M + x ≠ 0 := by
    intro hz
    obtain ⟨k, rfl⟩ := h2
    have ht : (x : ℤ) = 2 * (-(n * k)) := by
      push_cast at hz
      linear_combination hz
    obtain ⟨t, ht'⟩ : ∃ t : ℤ, (x : ℤ) = 2 * t := ⟨_, ht⟩
    omega
  have h1 : (1 : ℝ) ≤ |((n * M + x : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  rw [key, abs_div, abs_of_pos hMr]
  exact div_le_div_of_nonneg_right h1 hMr.le

theorem norm_thetaMoment_le_of_le_abs {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelSet c τ) (a b : Fin g → ℝ) (ha : ∀ (j : Fin g) (n : ℤ), d ≤ |(n : ℝ) + a j|) :
    ‖thetaMoment 0 τ a fun j => (b j : ℂ)‖ ≤ Real.exp (-(Real.pi * c * d ^ 2 / 2) * imTrace τ) *
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + a j) ^ 2) := by
  have hδ : 0 < Real.pi * c ^ 2 / 2 := by positivity
  have hG : Summable fun n : Fin g → ℤ => Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + a j) ^ 2) := by
    refine (summable_prod_abs_mul_exp (g := g) 0 hδ one_ne_zero 0 a).congr fun n => ?_
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, zero_mul, add_zero]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(Real.pi * c * d ^ 2 / 2) * imTrace τ) := ⟨_, rfl⟩
  rw [← hE]
  have hle : ∀ n : Fin g → ℤ, ‖monomialWeight 0 (fun j => (n j : ℝ) + a j) *
      thetaTerm τ (fun j => (b j : ℂ)) (fun j => (n j : ℝ) + a j)‖ ≤
        E * Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + a j) ^ 2) := by
    intro n
    have hw : monomialWeight (0 : Multiset (Fin g)) (fun j => (n j : ℝ) + a j) = 1 := by simp [monomialWeight]
    have h0 : ((fun j => (n j : ℝ) + a j) ⬝ᵥ fun j => ((b j : ℂ)).im) = 0 := by simp [dotProduct]
    rw [hw, one_mul, norm_thetaTerm, h0, mul_zero, sub_zero, hE, ← Real.exp_add, Real.exp_le_exp]
    have hY : c * ∑ j, (τ j j).im * ((n j : ℝ) + a j) ^ 2 ≤
        (fun j => (n j : ℝ) + a j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (n j : ℝ) + a j := hτ.2.1 _
    have hj : ∀ j, c * d ^ 2 / 2 * (τ j j).im + c ^ 2 / 2 * ((n j : ℝ) + a j) ^ 2 ≤
        c * ((τ j j).im * ((n j : ℝ) + a j) ^ 2) := by
      intro j
      have h1 : d ^ 2 ≤ ((n j : ℝ) + a j) ^ 2 := by
        rw [← sq_abs ((n j : ℝ) + a j)]
        exact pow_le_pow_left₀ hd.le (ha j (n j)) 2
      have h2 := hτ.2.2.1 j
      linarith [mul_nonneg (mul_nonneg hc.le (by linarith : (0 : ℝ) ≤ (τ j j).im))
        (by linarith : (0 : ℝ) ≤ ((n j : ℝ) + a j) ^ 2 - d ^ 2),
        mul_nonneg (mul_nonneg hc.le (sq_nonneg ((n j : ℝ) + a j)))
          (by linarith : (0 : ℝ) ≤ (τ j j).im - c)]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    simp only [imTrace]
    linarith [mul_le_mul_of_nonneg_left (hsum.trans hY) Real.pi_pos.le]
  have hG' : Summable fun n : Fin g → ℤ =>
      E * Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + a j) ^ 2) := hG.mul_left E
  have hsum := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hG'
  calc ‖thetaMoment 0 τ a fun j => (b j : ℂ)‖
      ≤ ∑' n : Fin g → ℤ, E * Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + a j) ^ 2) :=
        (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hle hG')
    _ = E * ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + a j) ^ 2) := tsum_mul_left

theorem exists_norm_le_norm_apply {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℂ) : ∃ i, ‖x‖ ≤ ‖x i‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  exact ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j)⟩

theorem aeval_mem_span_range_of_isHomogeneous {ι R : Type*} [CommRing R] [Algebra ℚ R] (v : ι → R) {Q : MvPolynomial ι ℚ}
    {d : ℕ} (hQ : Q.IsHomogeneous d) (hd : 0 < d) : MvPolynomial.aeval v Q ∈ Ideal.span (Set.range v) := by
  have hX : Q ∈ Ideal.span (MvPolynomial.X '' Set.univ : Set (MvPolynomial ι ℚ)) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra hne
    simp only [not_exists, not_and, ne_eq, not_not] at hne
    have hm0 : m = 0 := Finsupp.ext fun i => hne i (Set.mem_univ i)
    have h := hQ (MvPolynomial.mem_support_iff.mp hm)
    rw [hm0, map_zero] at h
    omega
  have h := Ideal.mem_map_of_mem (MvPolynomial.aeval v : MvPolynomial ι ℚ →ₐ[ℚ] R) hX
  rw [Ideal.map_span, Set.image_image, Set.image_univ] at h
  simpa using h

end AbcNumberFields.ThetaHeights
