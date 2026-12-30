import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.Main
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Hk GeneralLinearForms.Proofs₂.HeckeCharacterExistence

theorem s_fam : St_fam := by
  intro fg K _ _
  obtain ⟨r, m, t, hu, sep⟩ := fg K
  have h0 := classNumber_pos K
  have ex : ∀ v : Pl K, ∃ π : 𝓞 K, v.asIdeal ^ classNumber K = Ideal.span {π} := fun v => by
    have hv : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
    have : ClassGroup.mk0 ((⟨_, hv⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ classNumber K) = 1 := by
      rw [map_pow]; exact pow_card_eq_one
    exact ((ClassGroup.mk0_eq_one_iff (pow_mem hv _)).1 this).1
  choose π hπ using ex
  have π0 : ∀ v, π v ≠ 0 := fun v h => pow_ne_zero _ v.ne_bot ((hπ v).trans (by simp [h]))
  have c0 : ∀ v, (π v : K) ≠ 0 := fun v => RingOfIntegers.coe_ne_zero_iff.2 (π0 v)
  have nm : ∀ v, |Algebra.norm ℚ (π v : K)| = (Ideal.absNorm v.asIdeal ^ classNumber K : ℕ) := fun v => by
    rw [← map_pow, hπ, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs, Int.cast_abs]
  refine ⟨r, fun i v => ac (m i) (t i) (π v), fun i => conj_char Main.Top.exists_form_of_unramified_character π π0 hπ _ _ (hu i), fun v w ne e => ?_⟩
  have e' : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := Nat.cast_injective (R := ℝ) e
  obtain ⟨i, hi⟩ := sep ((π v : K) / π w) (by
      have a := congrArg (fun x => |Algebra.norm ℚ x|) (div_mul_cancel₀ (π v : K) (c0 w))
      simp only [map_mul, abs_mul] at a
      rw [nm v, e', ← nm w] at a
      exact (mul_eq_right₀ (abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 (c0 w)))).1 a) fun n hn u e => ne (by
    rw [div_pow, div_eq_iff (pow_ne_zero _ (c0 _))] at e
    have e1 : π v ^ n = u * π w ^ n := by exact_mod_cast e
    have i2 : π w ∈ w.asIdeal := Ideal.pow_le_self h0.ne' (hπ _ ▸ Ideal.mem_span_singleton_self _)
    have i1 := w.isPrime.mem_of_pow_mem n (e1 ▸ Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ i2 n hn))
    rw [← Ideal.span_singleton_le_iff_mem, ← hπ] at i1
    have := w.isPrime
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le this.ne_top (Ideal.IsPrime.le_of_pow_le i1)))
  refine ⟨i, ?_⟩
  have := ac_mul (m i) (t i) (div_ne_zero (c0 v) (c0 w)) (c0 w)
  rw [div_mul_cancel₀ _ (c0 w)] at this
  simp only
  rwa [this, mul_div_cancel_right₀ _ (norm_ne_zero_iff.1 (by rw [ac_norm _ _ (c0 w)]; exact one_ne_zero))]

end GeneralLinearForms.LanglandsGroupStatements
