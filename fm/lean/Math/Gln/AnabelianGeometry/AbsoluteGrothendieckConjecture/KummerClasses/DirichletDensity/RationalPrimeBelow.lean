import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.DirichletDensity.Basic
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.DirichletDensity₂
open NumberField IsDedekindDomain Ideal
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def th_p (v : HeightOneSpectrum (𝓞 K)) : ℕ := absNorm (under ℤ v.asIdeal)

theorem th_p_prime (v : HeightOneSpectrum (𝓞 K)) : (th_p v).Prime := by
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  exact Nat.absNorm_under_prime v.asIdeal

theorem th_lies (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.LiesOver (span {((th_p v : ℕ) : ℤ)}) :=
  Int.liesOver_span_absNorm v.asIdeal

theorem th_norm_pow (v : HeightOneSpectrum (𝓞 K)) :
    ∃ f : ℕ, absNorm v.asIdeal = th_p v ^ f := by
  have := th_lies v
  exact ⟨_, absNorm_eq_pow_inertiaDeg' v.asIdeal (th_p_prime v)⟩

theorem th_norm_ne_one (v : HeightOneSpectrum (𝓞 K)) : absNorm v.asIdeal ≠ 1 := by
  rw [Ne, absNorm_eq_one_iff]
  exact v.isPrime.ne_top

theorem th_norm_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < absNorm v.asIdeal := by
  rw [Nat.pos_iff_ne_zero, Ne, absNorm_eq_zero_iff]
  exact v.ne_bot

theorem th_norm_prime (v : HeightOneSpectrum (𝓞 K)) (h : (absNorm v.asIdeal).Prime) :
    absNorm v.asIdeal = th_p v := by
  obtain ⟨f, hf⟩ := th_norm_pow v
  rw [hf] at h ⊢
  have := (h.pow_eq_iff (a := th_p v) (k := f)).mp rfl
  rw [this.2, pow_one]

theorem th_two_le (v : HeightOneSpectrum (𝓞 K)) (h : ¬ (absNorm v.asIdeal).Prime) :
    th_p v ^ 2 ≤ absNorm v.asIdeal := by
  obtain ⟨f, hf⟩ := th_norm_pow v
  have h0 : f ≠ 0 := by
    rintro rfl
    exact th_norm_ne_one v (by rw [hf, pow_zero])
  have h1 : f ≠ 1 := by
    rintro rfl
    exact h (by rw [hf, pow_one]; exact th_p_prime v)
  rw [hf]
  exact Nat.pow_le_pow_right (th_p_prime v).pos (by omega)

theorem th_nonprime_le (v : HeightOneSpectrum (𝓞 K)) (h : ¬ (absNorm v.asIdeal).Prime)
    {s : ℝ} (hs : 1 ≤ s) :
    (absNorm v.asIdeal : ℝ) ^ (-s) ≤ ((th_p v : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
  have hN : (1 : ℝ) ≤ absNorm v.asIdeal := by exact_mod_cast th_norm_pos v
  have hle : ((th_p v : ℕ) : ℝ) ^ 2 ≤ absNorm v.asIdeal := by exact_mod_cast th_two_le v h
  have hp : (0 : ℝ) < (th_p v : ℕ) := by exact_mod_cast (th_p_prime v).pos
  calc (absNorm v.asIdeal : ℝ) ^ (-s) ≤ (absNorm v.asIdeal : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    _ = ((absNorm v.asIdeal : ℝ))⁻¹ := Real.rpow_neg_one _
    _ ≤ (((th_p v : ℕ) : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hle
    _ = ((th_p v : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hp.le, Real.rpow_two]

theorem th_fib (p : ℕ) (u : Finset (HeightOneSpectrum (𝓞 K))) :
    (u.filter (fun v => th_p v = p)).card ≤ Module.finrank ℚ K := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have hp0 : span {((p : ℕ) : ℤ)} ≠ ⊥ := by
      rw [Ne, span_singleton_eq_bot]
      exact_mod_cast hp.ne_zero
    refine le_trans (Finset.card_le_card_of_injOn (fun v => v.asIdeal) ?_ ?_)
      (Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K hp0)
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      have hl := th_lies v
      rw [hv'] at hl
      exact (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)).mpr ⟨v.isPrime, hl⟩
    · intro a _ b _ hab
      exact HeightOneSpectrum.ext hab
  · have : u.filter (fun v => th_p v = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hv
      exact hp (hv ▸ th_p_prime v)
    rw [this, Finset.card_empty]
    exact Nat.zero_le _
