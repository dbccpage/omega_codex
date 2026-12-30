import Gln.AutomorphicForms.GeneralLinear.SeparatingHeckeCharacters.ConjugatePlaces

open NumberField NumberField.InfinitePlace Complex
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter

variable {K : Type} [Field K] [NumberField K]

lemma ac_mul (m : (K →+* ℂ) → ℤ) (t : (K →+* ℂ) → ℝ) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    GeneralLinearForms.Hk.ac m t (x * y) = GeneralLinearForms.Hk.ac m t x * GeneralLinearForms.Hk.ac m t y := by
  unfold GeneralLinearForms.Hk.ac
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ι _ => ?_
  have hx' : ι x ≠ 0 := (map_ne_zero ι).2 hx
  have hy' : ι y ≠ 0 := (map_ne_zero ι).2 hy
  have key : Complex.exp ((t ι * Real.log ‖ι (x * y)‖ : ℝ) * I) =
      Complex.exp ((t ι * Real.log ‖ι x‖ : ℝ) * I) * Complex.exp ((t ι * Real.log ‖ι y‖ : ℝ) * I) := by
    rw [← Complex.exp_add, map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hx') (norm_ne_zero_iff.2 hy')]
    congr 1
    push_cast
    ring
  rw [key, map_mul, map_mul, mul_div_mul_comm, mul_zpow]
  ring

lemma ac_one (m : (K →+* ℂ) → ℤ) (t : (K →+* ℂ) → ℝ) : GeneralLinearForms.Hk.ac m t (1 : K) = 1 := by
  simp [GeneralLinearForms.Hk.ac]

def acH (m : (K →+* ℂ) → ℤ) (t : (K →+* ℂ) → ℝ) : Kˣ →* ℂ where
  toFun x := GeneralLinearForms.Hk.ac m t (x : K)
  map_one' := by simpa using ac_one m t
  map_mul' x y := by
    simp only [Units.val_mul]
    exact ac_mul m t x.ne_zero y.ne_zero

lemma archimedeanCharacterHom_apply (m : (K →+* ℂ) → ℤ) (t : (K →+* ℂ) → ℝ) (x : Kˣ) : acH m t x = GeneralLinearForms.Hk.ac m t (x : K) := rfl

lemma sum_fib (a : InfinitePlace K → ℝ) (x : K) :
    ∑ ι : K →+* ℂ, a (mk ι) * Real.log ‖ι x‖ = ∑ w : InfinitePlace K, a w * (mult w : ℝ) * Real.log (w x) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun ι : K →+* ℂ => mk ι)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => a w * Real.log (w x)), Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]
  · ring
  · intro ι hι
    rw [Finset.mem_filter] at hι
    rw [← hι.2]
    rfl

lemma character_eq_prod_mul_exp (m : (K →+* ℂ) → ℤ) (a : InfinitePlace K → ℝ) (x : K) :
    GeneralLinearForms.Hk.ac m (fun ι => a (mk ι)) x = (∏ ι : K →+* ℂ, (ι x / conj (ι x)) ^ m ι) *
      Complex.exp ((∑ w : InfinitePlace K, a w * (mult w : ℝ) * Real.log (w x) : ℝ) * I) := by
  unfold GeneralLinearForms.Hk.ac
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← sum_fib]
  congr 2
  push_cast
  rw [Finset.sum_mul]

lemma ac0 (a : InfinitePlace K → ℝ) (x : K) :
    GeneralLinearForms.Hk.ac 0 (fun ι => a (mk ι)) x =
      Complex.exp ((∑ w : InfinitePlace K, a w * (mult w : ℝ) * Real.log (w x) : ℝ) * I) := by
  rw [character_eq_prod_mul_exp]
  simp

lemma not_fin (θ : ℝ) (h : ∀ (k : ℕ) (n : ℤ), 0 < k → (k : ℝ) * θ ≠ n * (2 * Real.pi)) :
    ¬ IsOfFinOrder (Complex.exp (θ * I)) := by
  intro hfo
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfo
  rw [← Complex.exp_nat_mul] at hpow
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hpow
  apply h k n hk
  have h2 : (((k : ℝ) * θ : ℝ) : ℂ) * I = ((n * (2 * Real.pi) : ℝ) : ℂ) * I := by
    push_cast
    linear_combination hn
  exact_mod_cast mul_right_cancel₀ I_ne_zero h2

lemma not_fin_one : ¬ IsOfFinOrder (Complex.exp (((1 : ℝ) : ℂ) * I)) := by
  refine not_fin 1 fun k n hk h => ?_
  have hn : (n : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_one] at h
    exact (Nat.cast_pos.2 hk).ne' h
  apply irrational_pi
  refine ⟨(k : ℚ) / (2 * n), ?_⟩
  push_cast
  field_simp
  linarith

lemma not_fin_irr (c : ℝ) (hc : Irrational c) : ¬ IsOfFinOrder (Complex.exp (((2 * Real.pi * c : ℝ) : ℂ) * I)) := by
  refine not_fin _ fun k n hk h => ?_
  apply hc
  refine ⟨(n : ℚ) / k, ?_⟩
  have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp
  have : (k : ℝ) * c * (2 * Real.pi) = n * (2 * Real.pi) := by linarith
  have := mul_right_cancel₀ (mul_ne_zero two_ne_zero hpi) this
  linarith

lemma ratio (z : ℂ) (hz : z ≠ 0) : z / conj z = Complex.exp ((2 * arg z : ℝ) * I) := by
  have h1 := norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have h2 : conj z = ‖z‖ * Complex.exp (-(arg z * I)) := by
    conv_lhs => rw [← h1]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have h3 : z / conj z = (‖z‖ * Complex.exp (arg z * I)) / (‖z‖ * Complex.exp (-(arg z * I))) := by
    rw [h1, ← h2]
  rw [h3, mul_div_mul_left _ _ hn, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

end GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter
