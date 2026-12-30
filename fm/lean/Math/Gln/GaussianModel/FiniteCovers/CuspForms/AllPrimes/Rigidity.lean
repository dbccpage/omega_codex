import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.EulerProducts
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.Separation

noncomputable section
namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open NumberField IsDedekindDomain Complex Filter GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement
open scoped Real

variable {F : Type} [Field F] [NumberField F] {a : Power F → ℂ} {v w : HeightOneSpectrum (𝓞 F)} (ψ φ : Hecke F)

def values (x : Power F) : ℂ := ψ.χ x.1.asIdeal ^ (x.2 : ℕ)

theorem values_mul : values (ψ * φ) = values ψ * values φ := funext fun _ => mul_pow ..
theorem norm_values (x) : ‖values ψ x‖ ≤ 1 := (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) (ψ.norm_le _))

variable (v) in
def known : Submodule ℂ (Power F → ℂ) where
  carrier := {a | (fun k => a (v, k)) ∈ waves ∧ ∃ b, (∀ η : Hecke F, η.𝔪 = ⊤ → b * values η ∈ regular F) ∧
    ∀ᶠ w in pure v ⊔ cofinite, ∀ k, b (w, k) = a (w, k)}
  zero_mem' := ⟨zero_mem _, 0, by simp, by simp⟩
  add_mem' := fun ⟨m, b, r, e⟩ ⟨m', b', r', e'⟩ => ⟨add_mem m m', b + b', fun η u => add_mul b b' _ ▸ add_mem (r η u) (r' η u),
    (e.and e').mono (by simp +contextual)⟩
  smul_mem' z _ := fun ⟨m, b, r, e⟩ => ⟨waves.smul_mem m z, z • b, fun η u => smul_mul_assoc z b _ ▸ Submodule.smul_mem _ z (r η u),
    e.mono (by simp +contextual)⟩

theorem exists_apart (n : w ≠ v) (k : ℕ+) : ∃ θ : Hecke F, θ.𝔪 = ⊤ ∧ θ.χ w.asIdeal = 1 ∧ values θ (v, k) ≠ 1 := by
  by_contra! h
  have p (v : HeightOneSpectrum (𝓞 F)) : 0 < Real.log v.asIdeal.absNorm := Real.log_pos (mod_cast (isPrimePow_absNorm v).one_lt)
  have z (v : HeightOneSpectrum (𝓞 F)) : (v.asIdeal.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (isPrimePow_absNorm v).ne_zero
  replace h (η : Hecke F) (u : η.𝔪 = ⊤) (t : ℝ) := h (η.twist t) (by simpa)
  simp only [values, Hecke.twist_χ] at h
  obtain ⟨j, e⟩ : ∃ j : ℕ, v.asIdeal.absNorm ^ (k : ℕ) = w.asIdeal.absNorm ^ j := by
    have := h 1 rfl (2 * π / Real.log w.asIdeal.absNorm)
    simp only [Hecke.one_χ (HeightOneSpectrum.ne_bot _), one_mul, cpow_def_of_ne_zero (z _), ← exp_nat_mul, exp_eq_one_iff, ← natCast_log, ← mul_assoc,
      mul_left_inj' I_ne_zero] at this
    obtain ⟨j, e⟩ := this ⟨1, by rw [← ofReal_mul, mul_div_cancel₀ _ (p w).ne']; simp⟩
    replace e : (k : ℕ) * Real.log v.asIdeal.absNorm = j * Real.log w.asIdeal.absNorm := by
      have := p w
      generalize Real.log v.asIdeal.absNorm = x, Real.log w.asIdeal.absNorm = y at *
      have e : (k : ℕ) * x * (2 * π / y) = j * 2 * π := mod_cast e
      field_simp at e; linarith
    lift j to ℕ using Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left (e ▸ mul_nonneg k.1.cast_nonneg (p v).le) (p w))
    have (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) : (0 : ℝ) < (v.asIdeal.absNorm ^ j : ℕ) := Nat.cast_pos.2 (pow_pos (isPrimePow_absNorm v).pos _)
    exact ⟨j, Nat.cast_injective (Real.log_injOn_pos (this v k) (this w j) (by simpa))⟩
  obtain ⟨η, u, sep⟩ := Automorphic.Local.exists_separate F
  refine n (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd (v.prime.dvd_of_dvd_pow (n := j) ?_))))
  refine (dvd_pow_self _ k.ne_zero).trans (sep _ (pow_ne_zero _ v.ne_bot) _ (pow_ne_zero _ w.ne_bot) (by simpa) fun i => ?_).dvd
  obtain ⟨t, one⟩ := (frequently_cpow ((η i).norm_eq _ w.ne_bot (u i ▸ Hecke.coprime_top _)) w).exists
  rw [← neg_mul, ← ofReal_neg] at one
  have := (h _ (u i) _ one).trans (congr($one ^ j).trans (one_pow j)).symm
  simp only [mul_pow, ← cpow_nat_mul, natCast_cpow_natCast_mul, ← Nat.cast_pow, e] at this
  simpa using mul_right_cancel₀ (cpow_ne_zero_iff.2 (.inl (Nat.cast_pow (α := ℂ) .. ▸ pow_ne_zero _ (z w)))) this

theorem rigid (h : a ∈ known v) (z : ∀ᶠ w in cofinite, ∀ k, a (w, k) = 0) (k) : a (v, k) = 0 := by
  classical
  obtain ⟨m, b, r, e, l⟩ := h
  obtain ⟨S, o⟩ : ∃ S : Finset _, ∀ w ≠ v, w ∉ S → ∀ k, b (w, k) = 0 :=
    ⟨(eventually_cofinite.1 (z.and l)).toFinset, fun w _ n k => by_contra fun e => n ((Set.Finite.mem_toFinset _).2 fun h => e ((h.2 k).trans (h.1 k)))⟩
  replace e : ∀ k, b (v, k) = a (v, k) := e
  simp only [← e] at m ⊢
  clear e l z
  induction S using Finset.induction generalizing b with
  | empty => exact eq_zero_of_single (by convert r 1 rfl; ext x; simp [values, Hecke.one_χ x.1.ne_bot]) (by simpa using o) m k
  | insert w S _ ih =>
    obtain rfl | n := eq_or_ne w v
    · exact ih b r (fun w n k => o w n (by simp [n, k])) m
    obtain ⟨θ, u, one, ne⟩ := exists_apart n k
    refine eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.2 ne) (ih (b * (values θ - 1)) (fun η t => ?_) (fun x n k j => ?_)
      (mul_mem m (sub_mem (mem_waves (θ.norm_eq _ v.ne_bot (u ▸ Hecke.coprime_top _))) (one_mem _))))
    · convert sub_mem (r (θ * η) (by simp [u, t])) (r η t) using 1; rw [values_mul]; ring
    obtain rfl | e := eq_or_ne x w
    · simp [values, one]
    · simp [o x n (by simp [e, k])]

end FiniteCoverTheory.Forms.AllPrimesCuspForms
