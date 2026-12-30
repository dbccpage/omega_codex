import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
set_option autoImplicit false
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF Polynomial
noncomputable section
namespace ArtinGaloisProofs.a5_l5s
variable {y : LF}

def X0 (y : LF) (s : ℂ) : ℂ := (y.q : ℂ) ^ (-s)

theorem q_ne (y : LF) : (y.q : ℂ) ≠ 0 := by
  have : (y.q : ℝ) ≠ 0 := (lt_trans one_pos (one_lt_q y)).ne'
  exact_mod_cast this

theorem negCpow_variable_ne_zero (s : ℂ) : X0 y s ≠ 0 := (Complex.cpow_ne_zero_iff).2 (Or.inl (q_ne y))

theorem negCpow_variable_one_sub (s : ℂ) : X0 y (1 - s) = (y.q : ℂ)⁻¹ * (X0 y s)⁻¹ := by
  rw [X0, X0, show -(1 - s) = -1 + -(-s) by ring, Complex.cpow_add _ _ (q_ne y), Complex.cpow_neg_one,
    Complex.cpow_neg _ (-s)]

theorem evq_eq_eval (P : ℂ[X]) (s : ℂ) : AutomorphicRepresentationsGL.evq y.v P s = P.eval (X0 y s) := rfl

def IsLaurentPolynomialInNegCpow (y : LF) (e : ℂ → ℂ) : Prop := ∃ (a : ℂ[X]) (d : ℕ), ∀ s, e s * X0 y s ^ d = a.eval (X0 y s)

theorem rev_eval (p : ℂ[X]) {w : ℂ} (hw : w ≠ 0) : p.eval w⁻¹ * w ^ p.natDegree = p.reverse.eval w := by
  let _ := invertibleOfNonzero (inv_ne_zero hw)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) w⁻¹ p
  simp only [invOf_eq_inv, inv_inv, eval₂_id] at h
  rw [← h, mul_assoc, ← mul_pow, inv_mul_cancel₀ hw, one_pow, mul_one]

theorem eval_sub (p : ℂ[X]) : ∃ (b : ℂ[X]) (d : ℕ), (p ≠ 0 → b ≠ 0) ∧
    ∀ s, p.eval (X0 y (1 - s)) * X0 y s ^ d = b.eval (X0 y s) := by
  refine ⟨(p.comp (C (y.q : ℂ)⁻¹ * X)).reverse, (p.comp (C (y.q : ℂ)⁻¹ * X)).natDegree, fun hp => ?_, fun s => ?_⟩
  · rw [Ne, reverse_eq_zero, comp_eq_zero_iff]
    rintro (h | ⟨-, h⟩)
    · exact hp h
    · have := congrArg (fun f : ℂ[X] => f.coeff 1) h
      simp [q_ne y] at this
  · rw [← rev_eval _ (negCpow_variable_ne_zero s), eval_comp, eval_mul, eval_C, eval_X, negCpow_variable_one_sub]

theorem laurent_of_quot {P Ψ e : ℂ → ℂ} (h : Quot y P Ψ e) : IsLaurentPolynomialInNegCpow y e := by
  obtain ⟨⟨p, N, hp⟩, -⟩ := h
  refine ⟨p.reverse * X ^ N, p.natDegree, fun s => ?_⟩
  have hs : (y.q : ℂ) ^ s = (X0 y s)⁻¹ := by rw [X0, Complex.cpow_neg, inv_inv]
  have h1 := hp s
  rw [hs] at h1
  rw [eval_mul, eval_pow, eval_X, ← rev_eval p (negCpow_variable_ne_zero s), ← h1, inv_pow]
  have := pow_ne_zero N (negCpow_variable_ne_zero (y := y) s)
  field_simp

theorem isLaurentPolynomialInNegCpow_zero : IsLaurentPolynomialInNegCpow y 0 := ⟨0, 0, fun s => by simp⟩

theorem isLaurentPolynomialInNegCpow_add {e f : ℂ → ℂ} (he : IsLaurentPolynomialInNegCpow y e) (hf : IsLaurentPolynomialInNegCpow y f) : IsLaurentPolynomialInNegCpow y (e + f) := by
  obtain ⟨a, d, ha⟩ := he
  obtain ⟨b, d', hb⟩ := hf
  refine ⟨a * X ^ d' + b * X ^ d, d + d', fun s => ?_⟩
  simp only [Pi.add_apply, eval_add, eval_mul, eval_pow, eval_X, ← ha, ← hb]
  ring

theorem isLaurentPolynomialInNegCpow_smul {e : ℂ → ℂ} (k : ℂ) (he : IsLaurentPolynomialInNegCpow y e) : IsLaurentPolynomialInNegCpow y (k • e) := by
  obtain ⟨a, d, ha⟩ := he
  refine ⟨C k * a, d, fun s => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, eval_mul, eval_C, ← ha]
  ring

theorem laurent_eq_one_of_right_halfPlane {e : ℂ → ℂ} (he : IsLaurentPolynomialInNegCpow y e) {c : ℝ} (h : ∀ s : ℂ, c < s.re → e s = 1) : ∀ s, e s = 1 := by
  obtain ⟨a, d, ha⟩ := he
  have q1 := one_lt_q y
  obtain ⟨N, hN⟩ := exists_nat_gt c
  have hX : ∀ n : ℕ, X0 y (n : ℂ) = ((((y.q : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := fun n => by
    rw [X0, Complex.cpow_neg, Complex.cpow_natCast]; push_cast; rfl
  have e1 : a = X ^ d := by
    refine eq_of_infinite_eval_eq a (X ^ d) (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => X0 y ((n + N : ℕ) : ℂ)) (fun m n hmn => ?_) fun n => ?_)
    · simp only [hX] at hmn
      exact Nat.add_right_cancel ((pow_right_strictMono₀ q1).injective (inv_inj.1 (Complex.ofReal_inj.1 hmn)))
    · show a.eval _ = (X ^ d : ℂ[X]).eval _
      rw [← ha, h _ ?_, one_mul, eval_pow, eval_X]
      rw [Complex.natCast_re]
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  intro s
  refine mul_right_cancel₀ (pow_ne_zero d (negCpow_variable_ne_zero (y := y) s)) ?_
  rw [ha, e1, one_mul, eval_pow, eval_X]

theorem laurent_epsilon_of_functionalEquation {I : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd ε : ℂ → ℂ} (h : LocalCorrespondence.HasLocalFactors y I P Pd ε) : IsLaurentPolynomialInNegCpow y ε := by
  obtain ⟨⟨Ψ, hΨ, hq⟩, -, hall⟩ := h
  have key : ∃ e e' : ℂ → ℂ, (∃ c : ℝ, ∀ s : ℂ, c < s.re → e s = Ψ s * P s) ∧ IsLaurentPolynomialInNegCpow y e ∧ IsLaurentPolynomialInNegCpow y e' ∧
      ∀ s, e' (1 - s) = ε s * e s := by
    clear hq
    induction hΨ using Submodule.span_induction with
    | mem Φ hΦ =>
      obtain ⟨p, hp, rfl⟩ := hΦ
      obtain ⟨e, e', h1, h2, h3⟩ := hall p hp
      exact ⟨e, e', h1.2, laurent_of_quot h1, laurent_of_quot h2, h3⟩
    | zero => exact ⟨0, 0, ⟨0, fun s _ => by simp⟩, isLaurentPolynomialInNegCpow_zero, isLaurentPolynomialInNegCpow_zero, fun s => by simp⟩
    | add Φ Φ' _ _ i j =>
      obtain ⟨e, e', ⟨c, h1⟩, h2, h3, h4⟩ := i
      obtain ⟨f, f', ⟨c', k1⟩, k2, k3, k4⟩ := j
      exact ⟨e + f, e' + f', ⟨max c c', fun s hs => by
          simp [h1 s (lt_of_le_of_lt (le_max_left _ _) hs), k1 s (lt_of_le_of_lt (le_max_right _ _) hs), add_mul]⟩,
        isLaurentPolynomialInNegCpow_add h2 k2, isLaurentPolynomialInNegCpow_add h3 k3, fun s => by simp [h4 s, k4 s, mul_add]⟩
    | smul k Φ _ i =>
      obtain ⟨e, e', ⟨c, h1⟩, h2, h3, h4⟩ := i
      exact ⟨k • e, k • e', ⟨c, fun s hs => by simp [h1 s hs, mul_assoc]⟩, isLaurentPolynomialInNegCpow_smul k h2, isLaurentPolynomialInNegCpow_smul k h3,
        fun s => by simp [h4 s, mul_left_comm]⟩
  obtain ⟨e, e', ⟨c, h1⟩, h2, ⟨a, d, ha⟩, h4⟩ := key
  obtain ⟨-, c', h5⟩ := hq
  have e1 := laurent_eq_one_of_right_halfPlane h2 (c := max c c') fun s hs => by
    rw [h1 s (lt_of_le_of_lt (le_max_left _ _) hs), ← h5 s (lt_of_le_of_lt (le_max_right _ _) hs)]; rfl
  obtain ⟨b, d', -, hb⟩ := eval_sub (y := y) a
  refine ⟨C ((y.q : ℂ) ^ d) * X ^ d * b, d', fun s => ?_⟩
  have h6 := ha (1 - s)
  rw [h4, e1, mul_one] at h6
  rw [eval_mul, eval_mul, eval_C, eval_pow, eval_X, ← hb, ← h6, negCpow_variable_one_sub, mul_pow, inv_pow, inv_pow]
  have := pow_ne_zero d (negCpow_variable_ne_zero (y := y) s)
  have := pow_ne_zero d (q_ne y)
  field_simp

theorem ratio {I : Set ((ℂ → ℂ) × (ℂ → ℂ))} {Pp Qp : ℂ[X]} {ε : ℂ → ℂ}
    (h : LocalCorrespondence.HasLocalFactors y I (AutomorphicRepresentationsGL.evq y.v Pp) (AutomorphicRepresentationsGL.evq y.v Qp) ε) (hP : Pp ≠ 0) (hQ : Qp ≠ 0)
    {C1 C2 : ℂ} (h1 : C1 ≠ 0) (h2 : C2 ≠ 0) (j : ℤ) :
    ∃ pa pb : ℂ[X], pb ≠ 0 ∧ ∀ Ψ Ψd F Fd : ℂ → ℂ, (Ψ, Ψd) ∈ I →
      (∀ z, Ψ z = C1 * X0 y z ^ j * F z) → (∀ z, Ψd z = C2 * X0 y z ^ j * Fd z) →
      ∃ ra rb rda rdb : ℂ[X], rb ≠ 0 ∧ rdb ≠ 0 ∧
        (∃ c : ℝ, ∀ z : ℂ, c < z.re → F z * rb.eval (X0 y z) = ra.eval (X0 y z)) ∧
        (∃ c : ℝ, ∀ z : ℂ, c < z.re → Fd z * rdb.eval (X0 y z) = rda.eval (X0 y z)) ∧
        ∀ z, rda.eval (X0 y (1 - z)) * rb.eval (X0 y z) * pb.eval (X0 y z) =
          pa.eval (X0 y z) * ra.eval (X0 y z) * rdb.eval (X0 y (1 - z)) := by
  obtain ⟨aε, dε, hε⟩ := laurent_epsilon_of_functionalEquation h
  obtain ⟨rev, d, hrev, hd⟩ := eval_sub (y := y) Qp
  obtain ⟨m, n, rfl⟩ : ∃ m n : ℕ, j = (m : ℤ) - n := ⟨j.toNat, (-j).toNat, by omega⟩
  refine ⟨C (C1 * ((y.q : ℂ) ^ n)⁻¹) * X ^ m * Pp * aε * X ^ m * X ^ d,
    C (C2 * ((y.q : ℂ) ^ m)⁻¹) * X ^ n * X ^ dε * rev * X ^ n, ?_, fun Ψ Ψd F Fd hI hF hFd => ?_⟩
  · have : C (C2 * ((y.q : ℂ) ^ m)⁻¹) ≠ 0 := C_ne_zero.2 (mul_ne_zero h2 (inv_ne_zero (pow_ne_zero m (q_ne y))))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero this (pow_ne_zero _ X_ne_zero))
      (pow_ne_zero _ X_ne_zero)) (hrev hQ)) (pow_ne_zero _ X_ne_zero)
  obtain ⟨e, e', q1, q2, hr⟩ := h.2.2 _ hI
  obtain ⟨a, b, ha⟩ := laurent_of_quot q1
  obtain ⟨a', b', ha'⟩ := laurent_of_quot q2
  obtain ⟨-, c, hc⟩ := q1
  obtain ⟨-, c', hc'⟩ := q2
  have hz : ∀ z, X0 y z ^ ((m : ℤ) - n) * X0 y z ^ n = X0 y z ^ m := fun z => by
    rw [zpow_sub₀ (negCpow_variable_ne_zero z), zpow_natCast, zpow_natCast]
    exact div_mul_cancel₀ _ (pow_ne_zero n (negCpow_variable_ne_zero z))
  refine ⟨a * X ^ n, C C1 * X ^ m * Pp * X ^ b, a' * X ^ n, C C2 * X ^ m * Qp * X ^ b',
    mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 h1) (pow_ne_zero _ X_ne_zero)) hP) (pow_ne_zero _ X_ne_zero),
    mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 h2) (pow_ne_zero _ X_ne_zero)) hQ) (pow_ne_zero _ X_ne_zero),
    ⟨c, fun z hzc => ?_⟩, ⟨c', fun z hzc => ?_⟩, fun z => ?_⟩
  · simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [← ha, hc z hzc, show (Ψ, Ψd).1 z = Ψ z from rfl, hF, evq_eq_eval, ← hz]
    ring
  · simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [← ha', hc' z hzc, show (Ψ, Ψd).2 z = Ψd z from rfl, hFd, evq_eq_eval, ← hz]
    ring
  · simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [← ha, ← ha', hr, ← hε, ← hd, negCpow_variable_one_sub, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow]
    have := negCpow_variable_ne_zero (y := y) z
    have := q_ne y
    field_simp
    simp only [one_div, inv_pow]
    field_simp

end ArtinGaloisProofs.a5_l5s
