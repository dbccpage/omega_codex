import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

noncomputable section
namespace MumfordTateTateForms.LG

theorem addMonoidHom_iterate_sub {M : Type} [AddCommGroup M] (N : M →+ M) (a : ℕ) (v v' : M) :
    N^[a] (v - v') = N^[a] v - N^[a] v' := by
  induction a generalizing v v' with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_sub]

theorem addMonoidHom_iterate_zero {M : Type} [AddCommGroup M] (N : M →+ M) (a : ℕ) : N^[a] 0 = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem iterate_succ_smul_leibniz {A M : Type} [CommRing A] [Algebra ℚ A] [AddCommGroup M] [Module A M]
    (δ : Derivation ℚ A A) (N : M →+ M) (w : A) (hw : δ w = 1)
    (hN : ∀ a m, N (a • m) = δ a • m + a • N m) (v : M) (a : ℕ) :
    N^[a + 1] (w • v) = w • N^[a + 1] v + ((a + 1 : ℕ) : A) • N^[a] v := by
  induction a with
  | zero => simp [hN, hw, add_comm]
  | succ a ih =>
    rw [Function.iterate_succ_apply' _ (a + 1), ih, map_add, hN, hN, hw, Derivation.map_natCast,
      Function.iterate_succ_apply' _ (a + 1), ← Function.iterate_succ_apply' (⇑N) a]
    push_cast
    module

theorem sum_inv_factorial_iterate_smul_telescope {A M : Type} [CommRing A] [Algebra ℚ A] [AddCommGroup M] [Module A M]
    (δ : Derivation ℚ A A) (N : M →+ M) (w : A) (hw : δ w = 1)
    (hN : ∀ a m, N (a • m) = δ a • m + a • N m) (u : M) (k : ℕ) :
    ∑ a ∈ Finset.range (k + 1), (algebraMap ℚ A ((a.factorial : ℚ)⁻¹) * (-w) ^ a) • N^[a] (w • u) =
      w ^ (k + 1) • (algebraMap ℚ A ((k.factorial : ℚ)⁻¹) * (-1) ^ k) • N^[k] u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, iterate_succ_smul_leibniz δ N w hw hN u k]
    have hc : algebraMap ℚ A ((k.factorial : ℚ)⁻¹) =
        ((k + 1 : ℕ) : A) * algebraMap ℚ A (((k + 1).factorial : ℚ)⁻¹) := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [hc]
    module

theorem eulerProductNewtonIdentity_holds : EulerProductNewtonIdentity := by
  intro j V P
  let ψ : MvPolynomial V ℤ →+* MvPolynomial (V ⊕ Bool) ℤ := (MvPolynomial.rename Sum.inl).toRingHom
  let step : MvPolynomial (V ⊕ Bool) ℤ → MvPolynomial (V ⊕ Bool) ℤ :=
    fun g => g - MvPolynomial.X (Sum.inr false) * P.eval₂ ψ g
  refine ⟨step^[j] (MvPolynomial.X (Sum.inr true)), ?_⟩
  intro A _ 𝔪 w a o o' hPa hoa ho'
  let φ : MvPolynomial (V ⊕ Bool) ℤ →+* A := (MvPolynomial.aeval (Sum.elim w fun c => cond c o o')).toRingHom
  let R : Polynomial A := P.map (MvPolynomial.aeval w).toRingHom
  let g : A → A := fun y => y - o' * R.eval y
  have hφψ : φ.comp ψ = (MvPolynomial.aeval w).toRingHom := by
    refine RingHom.ext fun p => ?_
    simp [φ, ψ, MvPolynomial.aeval_rename]
  have hstep : ∀ h, φ (step h) = g (φ h) := by
    intro h
    have h1 : φ (P.eval₂ ψ h) = R.eval (φ h) := by
      rw [Polynomial.hom_eval₂, hφψ, Polynomial.eval_map]
    have h2 : φ (MvPolynomial.X (Sum.inr false)) = o' := by simp [φ]
    show φ (h - MvPolynomial.X (Sum.inr false) * P.eval₂ ψ h) = _
    rw [map_sub, map_mul, h1, h2]
  have key : ∀ k, φ (step^[k] (MvPolynomial.X (Sum.inr true))) = g^[k] o := by
    intro k
    induction k with
    | zero => simp [φ]
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  have hRa : R.eval a ∈ 𝔪 ^ j := by rw [Polynomial.eval_map]; exact hPa
  have hR' : 1 - o' * R.derivative.eval a ∈ 𝔪 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← neg_sub]
    exact 𝔪.neg_mem ho'
  have bound : ∀ k, g^[k] o - a ∈ 𝔪 ^ (min (k + 1) j) := by
    intro k
    induction k with
    | zero =>
      refine Ideal.pow_le_pow_right (min_le_left _ _) ?_
      simpa using hoa
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set b := g^[k] o
      obtain ⟨c, hc⟩ := Polynomial.binomExpansion R a (b - a)
      have hb : R.eval b = R.eval a + R.derivative.eval a * (b - a) + c * (b - a) ^ 2 := by
        rw [← hc]; congr 1; ring
      have he : g b - a = (1 - o' * R.derivative.eval a) * (b - a) - o' * R.eval a
          - o' * c * ((b - a) * (b - a)) := by
        show b - o' * R.eval b - a = _
        rw [hb]; ring
      rw [he]
      refine Ideal.sub_mem _ (Ideal.sub_mem _ ?_ ?_) ?_
      · refine Ideal.pow_le_pow_right (n := min (k + 1) j + 1) (by omega) ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul hR' ih
      · exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (min_le_right _ _) hRa)
      · refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (n := min (k + 1) j + min (k + 1) j)
          (by omega) ?_)
        rw [pow_add]
        exact Ideal.mul_mem_mul ih ih
  have hj := bound j
  rw [show min (j + 1) j = j by omega] at hj
  change φ (step^[j] (MvPolynomial.X (Sum.inr true))) - a ∈ 𝔪 ^ j
  rw [key]
  exact hj

theorem cutProperty_holds : DerivationCutProperty := by
  intro A M _ _ _ _ δ N t x j s f ht hx hN hf hu
  obtain ⟨u, hu⟩ := hu
  have hsum : (∑ m ∈ Finset.range j, x ^ m • ∑ a ∈ Finset.Ico m j,
      (algebraMap ℚ A (a.choose m / a.factorial) * (-t) ^ (a - m)) • N^[a] s) =
      ∑ a ∈ Finset.range j, (algebraMap ℚ A ((a.factorial : ℚ)⁻¹) * (-(t - x)) ^ a) • N^[a] s := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm' (t' := Finset.range j) (s' := fun a => Finset.range (a + 1))]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_smul, show -(t - x) = x + -t by ring, add_pow, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [div_eq_mul_inv, map_mul, map_natCast]
      ring
    · intro m a
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega
  rw [hsum]
  rcases j with _ | k
  · exact ⟨f, by simp⟩
  have hw : δ (t - x) = 1 := by rw [map_sub, ht, hx, sub_zero]
  have hs : s = f - (t - x) • u := by rw [← hu]; abel
  have hf0 : ∀ a, N^[a + 1] f = 0 := fun a => by
    rw [Function.iterate_succ_apply, hf, addMonoidHom_iterate_zero]
  have hTf : ∑ a ∈ Finset.range (k + 1), (algebraMap ℚ A ((a.factorial : ℚ)⁻¹) * (-(t - x)) ^ a) • N^[a] f = f := by
    rw [Finset.sum_range_succ']
    simp [hf0]
  refine ⟨(algebraMap ℚ A ((k.factorial : ℚ)⁻¹) * (-1) ^ k) • N^[k] u, ?_⟩
  simp_rw [hs, addMonoidHom_iterate_sub, smul_sub]
  rw [Finset.sum_sub_distrib, hTf, sum_inv_factorial_iterate_smul_telescope δ N (t - x) hw hN u k]
  abel

end MumfordTateTateForms.LG
