import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Complex Filter Topology
open scoped ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements

theorem lim_of_fast {g : ℝ → ℂ} {c : ℂ} (h : ∀ j : ℕ, Tendsto (fun x : ℝ => (x : ℂ) ^ j * (g x - c)) atTop (𝓝 0)) : Tendsto g atTop (𝓝 c) := by
  simpa using (h 0).add_const c

theorem Fast.mul {g h : ℝ → ℂ} : Fast g → Fast h → Fast fun x => g x * h x := by
  rintro ⟨c, hc, hg⟩ ⟨d, hd, hh⟩
  refine ⟨c * d, mul_ne_zero hc hd, fun j => ?_⟩
  have := ((hg j).mul (lim_of_fast hh)).add ((hh j).const_mul c)
  rw [zero_mul, mul_zero, add_zero] at this
  exact this.congr fun x => by ring

theorem Fast.inv {h : ℝ → ℂ} : Fast h → Fast fun x => (h x)⁻¹ := by
  rintro ⟨d, hd, hh⟩
  refine ⟨d⁻¹, inv_ne_zero hd, fun j => ?_⟩
  have l := lim_of_fast hh
  have := ((hh j).mul (l.inv₀ hd)).mul_const (-d⁻¹)
  rw [zero_mul, zero_mul] at this
  refine this.congr' ((l.eventually_ne hd).mono fun x hx => ?_)
  field_simp
  ring

theorem Fast.div {g h : ℝ → ℂ} (hg : Fast g) (hh : Fast h) : Fast fun x => g x / h x := by
  simpa only [div_eq_mul_inv] using hg.mul hh.inv

theorem fast_one : Fast fun _ => 1 := ⟨1, one_ne_zero, fun j => by simp⟩

theorem fast_prod {ι : Type} (m : Multiset ι) (f : ι → ℝ → ℂ) (hf : ∀ i, Fast (f i)) : Fast fun x => (m.map fun i => f i x).prod := by
  induction m using Multiset.induction_on with
  | empty => simpa using fast_one
  | cons a m ih => simpa using (hf a).mul ih

theorem fast_cpow (p : Nat.Primes) {c : ℂ} (hc : c ≠ 0) (a : ℂ) : Fast fun x => c + a * ((p : ℕ) : ℂ) ^ (-(x : ℂ)) := by
  refine ⟨c, hc, fun j => ?_⟩
  have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero j _ (Real.log_pos hp)
  have h2 := (continuous_ofReal.tendsto 0 |>.comp h).const_mul a
  rw [ofReal_zero, mul_zero] at h2
  refine h2.congr fun x => ?_
  have e : ((p : ℕ) : ℂ) ^ (-(x : ℂ)) = (Real.exp (-Real.log (p : ℕ) * x) : ℝ) := by
    rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by linarith), Real.rpow_def_of_pos (by linarith)]
    congr 2
    ring
  beta_reduce
  rw [e, Function.comp, Real.rpow_natCast, ofReal_mul, ofReal_pow]
  ring

theorem st_fac (e : Multiset (Nat.Primes × ℂ)) (s : ℂ) : st (fac e) s = (e.map fun x => 1 - conj x.2 * ((x.1 : ℕ) : ℂ) ^ (-s)).prod := by
  simp only [st, fac, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  have : conj (((x.1 : ℕ) : ℂ) ^ (-conj s)) = ((x.1 : ℕ) : ℂ) ^ (-s) := by
    rw [← map_neg, cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_pos.ne), conj_conj, conj_natCast]
  simp [this]

theorem s_fast : St_fast := by
  refine ⟨fun g h hg hh => ⟨hg.mul hh, hg.div hh⟩, fun e => ⟨fast_prod e _ fun y => ?_, fast_prod e _ fun y => ?_, ?_⟩⟩
  · simpa only [neg_mul, ← sub_eq_add_neg] using fast_cpow y.1 one_ne_zero (-y.2)
  · have hp : ((y.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 y.1.2.ne_zero
    convert fast_cpow y.1 one_ne_zero (-y.2 * ((y.1 : ℕ) : ℂ) ^ (2 : ℂ)) using 2 with x
    rw [neg_sub, sub_eq_add_neg 2, cpow_add _ _ hp]
    ring
  · simp only [st_fac, ← Multiset.prod_map_div]
    refine fast_prod e _ fun y => ?_
    have hp : ((y.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 y.1.2.ne_zero
    by_cases h0 : conj y.2 = 0
    · simpa [h0] using fast_one
    have hc : ∀ k : ℂ, -(conj y.2 * ((y.1 : ℕ) : ℂ) ^ (-k)) ≠ 0 := fun k => neg_ne_zero.2 (mul_ne_zero h0 (cpow_ne_zero_iff.2 (Or.inl hp)))
    have e : ∀ k x : ℂ, -(conj y.2 * ((y.1 : ℕ) : ℂ) ^ (-k)) + 1 * ((y.1 : ℕ) : ℂ) ^ (-x) = (1 - conj y.2 * ((y.1 : ℕ) : ℂ) ^ (-(k - x))) * ((y.1 : ℕ) : ℂ) ^ (-x) := fun k x => by
      rw [sub_mul, mul_assoc, ← cpow_add _ _ hp, show -(k - x) + -x = -k by ring]
      ring
    convert (fast_cpow y.1 (hc 1) 1).div (fast_cpow y.1 (hc 3) 1) using 2 with x
    rw [e, e, mul_div_mul_right _ _ (cpow_ne_zero_iff.2 (Or.inl hp))]

end GeneralLinearForms.LanglandsGroupStatements
