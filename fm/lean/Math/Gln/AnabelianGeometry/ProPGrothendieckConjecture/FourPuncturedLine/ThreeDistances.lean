import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime]
theorem exists_pow_eq_one_of_prime_divisible {M : Type} [Field M] [NumberField M] {a : M} (o : a ≠ 0) (h : ∀ n, ∃ d, d ^ p ^ n = a) : ∃ m ≠ 0, a ^ m = 1 := by
  choose d e using h
  have P : ∀ n, p ^ n ≠ 0 := fun n => NeZero.ne _
  obtain ⟨N, n0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
  obtain ⟨i, j, l, q⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n => (N : M) * d n) (t := {x | IsIntegral ℤ x ∧ ∀ φ : M →+* ℂ, ‖φ x‖ ≤ ‖(N : ℂ)‖ * ∑ φ : M →+* ℂ, max 1 ‖φ a‖}) (fun n => ⟨.of_pow (P n).bot_lt (by
      obtain ⟨k, s⟩ := Nat.exists_eq_succ_of_ne_zero (P n)
      rw [mul_pow, e, s, pow_succ, mul_assoc, ← zsmul_eq_mul]
      exact ((isIntegral_algebraMap (x := N)).pow k).mul i), fun φ => by
      rw [map_mul, norm_mul, map_intCast]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (Finset.single_le_sum (f := fun φ : M →+* ℂ => max 1 ‖φ a‖) (fun _ _ => by positivity) (Finset.mem_univ φ))) (norm_nonneg _)
      refine le_max_iff.2 ((le_total _ _).imp_right fun u => ?_)
      rw [← e n, map_pow, norm_pow]
      exact le_self_pow₀ u (P n)⟩) (NumberField.Embeddings.finite_of_norm_le M ℂ _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  have q := mul_left_cancel₀ (Int.cast_ne_zero.2 n0) q
  have := e (i + k + 1)
  rw [← q, add_assoc, pow_add, pow_mul, e] at this
  obtain ⟨m, s⟩ := Nat.exists_eq_add_of_lt (Nat.one_lt_pow (k.succ_ne_zero) (Fact.out : p.Prime).one_lt)
  exact ⟨1 + m, by omega, mul_right_cancel₀ o (by rw [← pow_succ, ← s, this, one_mul])⟩
theorem kummer_exists_pow_eq_one_of_roots_fixed_cyclotomic {K : Type} [Field K] [CharZero K] [IsAlgClosure ℚ K] {T : Set K} (f : T.Finite) {a : K} (o : a ≠ 0) (m : a ∈ T)
    (h : ∀ n, ∃ b, b ^ p ^ n = a ∧ ∀ h : K ≃ₐ[ℚ] K, (∀ z ∈ T, h z = z) → cy p ℚ K h = 1 → h b = b) : ∃ m ≠ 0, a ^ m = 1 := by
  have := IsAlgClosure.isAlgClosed ℚ (K := K)
  have := f.to_subtype
  have := finiteDimensional_adjoin (K := ℚ) (S := T) fun z _ => Algebra.IsIntegral.isIntegral z
  have : NumberField (adjoin ℚ T) := {}
  have P : ∀ n, p ^ n ≠ 0 := fun n => NeZero.ne _
  obtain ⟨r, k⟩ : ∃ r, ∀ n, ∃ d, d ^ p ^ n = a ^ p ^ r ∧ ∀ h : K ≃ₐ[ℚ] K, (∀ z ∈ T, h z = z) → h d = d := by
    by_cases c : ∀ h : K ≃ₐ[ℚ] K, (∀ z ∈ T, h z = z) → cy p ℚ K h = 1
    · exact ⟨0, fun n => (h n).imp fun b u => ⟨by simpa using u.1, fun g s => u.2 g s (c g s)⟩⟩
    push Not at c
    obtain ⟨g, g1, g2⟩ := c
    have c : (cy p ℚ K g : ℤ_[p]) - 1 ≠ 0 := fun u => g2 (Units.ext (sub_eq_zero.1 u))
    have s0 := PadicInt.unitCoeff_spec c
    generalize PadicInt.unitCoeff c = u, PadicInt.valuation (p := p) _ = r at s0
    refine ⟨r, fun n => ?_⟩
    obtain ⟨b, b1, b2⟩ := h n
    have b0 : b ≠ 0 := fun z => o (by rw [← b1, z, zero_pow (P n)])
    have z : ∀ h : K ≃ₐ[ℚ] K, (∀ z ∈ T, h z = z) → (h b / b) ^ p ^ n = 1 := fun h s => by rw [div_pow, ← map_pow, b1, s a m, div_self o]
    let w := (PadicInt.toZModPow n u⁻¹.1).val
    refine ⟨b ^ p ^ r / (g b / b) ^ w, by rw [div_pow, pow_right_comm, b1, pow_right_comm, z g g1, one_pow, div_one], fun h s => ?_⟩
    have e : g (h b) = h (g b) := by
      have := b2 ((h * g)⁻¹ * (g * h)) (fun z y => by simp [s z y, g1 z y, AlgEquiv.symm_apply_eq]) (by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (cy p ℚ K h), inv_mul_cancel])
      rwa [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at this
    have y : g (h b / b) = (h b / b) ^ (PadicInt.toZModPow n (cy p ℚ K g).1).val := cyclotomicCharacter.spec p g.toRingEquiv _ (z h s)
    have v : (PadicInt.toZModPow n (cy p ℚ K g).1).val * w ≡ p ^ r + w [MOD p ^ n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp only [w, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val]
      rw [← map_mul, sub_eq_iff_eq_add.1 s0, add_mul, mul_right_comm, u.mul_inv]
      simp
    have y := congrArg (· ^ w) y
    simp only [← pow_mul] at y
    rw [pow_eq_pow_of_modEq v (z h s), map_div₀, e] at y
    have : h b ≠ 0 := by simpa
    have : g b ≠ 0 := by simpa
    have : h (g b) ≠ 0 := by simpa
    simp only [map_div₀, map_pow, div_pow, pow_add] at y ⊢
    field_simp at y ⊢
    linear_combination -y
  obtain ⟨m, m0, e⟩ := exists_pow_eq_one_of_prime_divisible (p := p) (M := adjoin ℚ T) (a := ⟨a, subset_adjoin _ _ m⟩ ^ p ^ r) (pow_ne_zero _ fun u => o (congrArg Subtype.val u)) fun n => by
    obtain ⟨d, d1, d2⟩ := k n
    exact ⟨⟨d, (InfiniteGalois.fixedField_fixingSubgroup _).le fun g => d2 g fun z y => g.2 ⟨z, subset_adjoin _ _ y⟩⟩, Subtype.ext d1⟩
  exact ⟨p ^ r * m, mul_ne_zero (P r) m0, by rw [pow_mul]; exact congrArg Subtype.val e⟩
open Complex in
theorem eq_of_three_normSq_eq {A B η : ℂ} (o : p ≠ 2) (h : η ^ p = 1) (n : η ≠ 1) (a : normSq A = normSq B) (b : normSq (1 - A) = normSq (1 - B)) (c : normSq (1 - η * A) = normSq (1 - η * B)) : A = B := by
  have i : η.im ≠ 0 := fun i => by
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, η = r := ⟨η.re, Complex.ext rfl (by simpa)⟩
    exact n (by rw [((Fact.out : p.Prime).odd_of_ne_two o).pow_inj.1 (show r ^ p = 1 ^ p by rw [one_pow]; exact_mod_cast h)]; rfl)
  simp only [normSq_sub, normSq_mul, a, one_mul, conj_re, mul_re] at b c
  have r : A.re = B.re := by linarith
  exact Complex.ext r (mul_left_cancel₀ i (by rw [r] at c; linarith))
end ProPGrothendieck.FourPuncturedLine
