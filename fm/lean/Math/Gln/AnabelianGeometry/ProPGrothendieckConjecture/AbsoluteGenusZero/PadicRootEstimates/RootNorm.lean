import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.Defs

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
open Polynomial

private lemma padic_norm_primitiveRoot_eq_one (p : ℕ) [Fact p.Prime] (n : ℕ) (η : PadicAlgCl p)
    (h : IsPrimitiveRoot η n) (hn : 0 < n) : ‖η‖ = 1 := by
  have h1 : ‖η‖ ^ n = 1 := by rw [← norm_pow, h.pow_eq_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h1

private lemma norm_pow_sub_one_le_of_norm_eq_one₂ (p : ℕ) [Fact p.Prime] (η : PadicAlgCl p) (hη : ‖η‖ = 1) (i : ℕ) :
    ‖η ^ i - 1‖ ≤ ‖η - 1‖ := by
  have hs : ‖∑ j ∈ Finset.range i, η ^ j‖ ≤ 1 := by
    induction i with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
      rw [norm_pow, hη, one_pow]
  rw [← geom_sum_mul, norm_mul]
  calc ‖∑ j ∈ Finset.range i, η ^ j‖ * ‖η - 1‖ ≤ 1 * ‖η - 1‖ :=
        mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = ‖η - 1‖ := one_mul _

private lemma norm_primitiveRoot_sub_one_eq (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (η μ : PadicAlgCl p)
    (hη : IsPrimitiveRoot η n) (hμ : IsPrimitiveRoot μ n) : ‖μ - 1‖ = ‖η - 1‖ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := hη.eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hη.pow_eq_one
  apply le_antisymm
  · rw [← hi]; exact norm_pow_sub_one_le_of_norm_eq_one₂ p η (padic_norm_primitiveRoot_eq_one p n η hη hn) i
  · rw [← hj]; exact norm_pow_sub_one_le_of_norm_eq_one₂ p μ (padic_norm_primitiveRoot_eq_one p n μ hμ hn) j

private lemma norm_primitiveRoot_sub_one_pow_totient (p : ℕ) [Fact p.Prime] (m : ℕ) (η : PadicAlgCl p)
    (hη : IsPrimitiveRoot η (p ^ (m + 1))) :
    ‖η - 1‖ ^ Nat.totient (p ^ (m + 1)) = (p : ℝ)⁻¹ := by
  have hpos : 0 < p ^ (m + 1) := pow_pos (Fact.out : p.Prime).pos _
  have hc := congrArg (Polynomial.eval (1 : PadicAlgCl p)) (cyclotomic_eq_prod_X_sub_primitiveRoots hη)
  rw [eval_one_cyclotomic_prime_pow, Polynomial.eval_prod] at hc
  simp only [eval_sub, eval_X, eval_C] at hc
  have hn := congrArg norm hc
  rw [norm_prod] at hn
  have hall : ∀ μ ∈ primitiveRoots (p ^ (m + 1)) (PadicAlgCl p), ‖1 - μ‖ = ‖η - 1‖ := by
    intro μ hμ
    rw [norm_sub_rev]
    exact norm_primitiveRoot_sub_one_eq p _ hpos η μ hη ((mem_primitiveRoots hpos).1 hμ)
  rw [Finset.prod_congr rfl hall, Finset.prod_const, hη.card_primitiveRoots] at hn
  rw [← hn, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
  exact (PadicAlgCl.norm_extends p _).trans Padic.norm_p

private lemma coprime_pow_factorial_add_sub_one (p f n : ℕ) (hp : p.Prime) (hf : f ≠ 0) :
    (p ^ ((n + 3) * f.factorial) + p - 1).Coprime (p * f) := by
  have hk1 : 0 < (n + 3) * f.factorial := Nat.mul_pos (by omega) (Nat.factorial_pos f)
  have hpk : 1 ≤ p ^ ((n + 3) * f.factorial) := Nat.one_le_pow _ _ hp.pos
  have hnotp : ¬ p ∣ p ^ ((n + 3) * f.factorial) + p - 1 := by
    intro h
    have h2 : p ∣ p ^ ((n + 3) * f.factorial) + p :=
      dvd_add (dvd_pow_self p hk1.ne') dvd_rfl
    have h3 : p ^ ((n + 3) * f.factorial) + p = (p ^ ((n + 3) * f.factorial) + p - 1) + 1 := by
      omega
    rw [h3] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 h2))
  apply Nat.Coprime.mul_right
  · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact hnotp
  · apply Nat.coprime_of_dvd
    intro l hl hlN hlf
    have hlp : l ≠ p := by
      rintro rfl
      exact hnotp hlN
    have hlnp : ¬ l ∣ p := fun h => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).1 h)
    have hle : l ≤ f := Nat.le_of_dvd (Nat.pos_of_ne_zero hf) hlf
    have hl1 : l - 1 ∣ (n + 3) * f.factorial :=
      Dvd.dvd.mul_left (Nat.dvd_factorial (by have := hl.two_le; omega) (by omega)) _
    obtain ⟨m, hm⟩ := hl1
    have := Fact.mk hl
    have hp0 : ((p : ℕ) : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hlnp
    have hferm : ((p : ℕ) : ZMod l) ^ ((n + 3) * f.factorial) = 1 := by
      rw [hm, pow_mul, ZMod.pow_card_sub_one_eq_one hp0, one_pow]
    have hN : ((p ^ ((n + 3) * f.factorial) + p - 1 : ℕ) : ZMod l) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hlN
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, hferm, Nat.cast_one,
      add_sub_cancel_left] at hN
    exact hp0 hN

theorem rootOfUnityExponentChoice_holds : ProPGrothendieck.AbsoluteGenusZero.RootOfUnityExponentChoice := by
  intro p _ f δ hp2 hf hδ
  have hp : p.Prime := Fact.out
  have hd0 : 0 ≤ max δ 0 := le_max_right _ _
  have hd1 : max δ 0 < 1 := max_lt hδ one_pos
  have hpinv0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.pos)
  have ha : (0 : ℝ) < ((p : ℝ)⁻¹) ^ (2 * (p - 2)) := pow_pos hpinv0 _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha hd1
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (n + 1))
  have hq : ‖η - 1‖ ^ Nat.totient (p ^ (n + 1)) = (p : ℝ)⁻¹ := norm_primitiveRoot_sub_one_pow_totient p n η hη
  have hqc : n + 1 ≤ Nat.totient (p ^ (n + 1)) := by
    rw [Nat.totient_prime_pow_succ hp]
    have h1 : n < p ^ n := Nat.lt_pow_self hp.one_lt
    have h2 : 1 ≤ p - 1 := by have := hp.two_le; omega
    calc n + 1 ≤ p ^ n := h1
      _ = p ^ n * 1 := (mul_one _).symm
      _ ≤ p ^ n * (p - 1) := Nat.mul_le_mul_left _ h2
  have hr0 : 0 ≤ ‖η - 1‖ := norm_nonneg _
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hr1 : ‖η - 1‖ < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ h (n := Nat.totient (p ^ (n + 1)))
    linarith
  have hδ' : δ ≤ ‖η - 1‖ ^ (2 * (p - 2)) := by
    refine (le_max_left δ 0).trans ?_
    have hq0 : Nat.totient (p ^ (n + 1)) ≠ 0 := by omega
    rw [← pow_le_pow_iff_left₀ hd0 (pow_nonneg hr0 _) hq0]
    calc (max δ 0) ^ Nat.totient (p ^ (n + 1)) ≤ (max δ 0) ^ n :=
          pow_le_pow_of_le_one hd0 hd1.le (by omega)
      _ ≤ ((p : ℝ)⁻¹) ^ (2 * (p - 2)) := hn.le
      _ = (‖η - 1‖ ^ (2 * (p - 2))) ^ Nat.totient (p ^ (n + 1)) := by
          rw [← hq, ← pow_mul, ← pow_mul, mul_comm]
  have hfac : 1 ≤ f.factorial := Nat.factorial_pos f
  refine ⟨(n + 3) * f.factorial, n + 1, Nat.totient (p ^ (n + 1)), η, by omega, ?_, ?_, hη,
    hr1, hq, hδ', norm_pow_sub_one_le_of_norm_eq_one₂ p η (padic_norm_primitiveRoot_eq_one p _ η hη (pow_pos hp.pos _)), coprime_pow_factorial_add_sub_one p f n hp hf⟩
  · calc n + 1 ≤ n + 3 := by omega
      _ = (n + 3) * 1 := (mul_one _).symm
      _ ≤ (n + 3) * f.factorial := Nat.mul_le_mul_left _ hfac
  · calc 2 ≤ n + 3 := by omega
      _ = (n + 3) * 1 := (mul_one _).symm
      _ ≤ (n + 3) * f.factorial := Nat.mul_le_mul_left _ hfac

end ProPGrothendieck.AbsoluteGenusZero
