import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.FunctionalEquationUniqueness
import Gln.GaussianModel.Foundations.Hecke.LFunctions.FunctionalEquation

open NumberField Complex RamanujanSelberg GaussianFoundations GaussianFoundations.Statement Filter MeasureTheory
open scoped Classical ComplexConjugate ComplexOrder nonZeroDivisors

namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground eqn Hecke
open GeneralLinearForms.SelbergMembership (ig)
variable (K : Type) [Field K] [NumberField K]

theorem Zeta.law : ∃ (W : ℝ) (c : ℂ), 0 ≤ W ∧ ∀ y : ℝ, c + (1 : Hecke K).smooth y = W / Real.exp y * conj (c + (1 : Hecke K).smooth (-y - Real.log (1 : Hecke K).level)) := by
  obtain ⟨W, hW⟩ := theta_law 1 (primitive_of_top (1 : Hecke K) one_𝔪)
  obtain ⟨D, c, T, -, h⟩ := exists_classes (1 : Hecke K) (by simp [one_t])
  have l : Ideal.absNorm (HeckeCharacters₂.diff K) = (1 : Hecke K).level := by simp [level, one_𝔪, HeckeCharacters₂.diff, absNorm_differentIdeal K]
  let d : (Ideal (𝓞 K))⁰ := ⟨HeckeCharacters₂.diff K, mem_nonZeroDivisors_of_ne_zero fun e => (level_pos (1 : Hecke K)).ne' (by simp [← l, e])⟩
  choose r hr using ClassGroup.mk0_surjective (R := 𝓞 K)
  choose δ δ0 hδ using fun i => ClassGroup.mk0_eq_mk0_inv_iff.1 (show ClassGroup.mk0 (d * r i) = (ClassGroup.mk0 (r (ClassGroup.mk0 d * i)⁻¹))⁻¹ by simp [hr])
  have co (I : Ideal (𝓞 K)) : IsCoprime I (1 : Hecke K).𝔪 := coprime_top I
  have n (i) : (r i).1 ≠ ⊥ := nonZeroDivisors.coe_ne_zero _
  have N (i) : (0 : ℝ) < Ideal.absNorm (r i).1 := by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors _
  have S (i) := hW (δ0 i) (by rw [← hδ i, one_𝔪, Ideal.top_mul, ← mul_assoc]; rfl) (co (r i)) (co (r (ClassGroup.mk0 d * i)⁻¹))
  simp only [one_χ (n _), mul_one] at S
  have p (x) (a : 𝓞 K) : 0 < (1 : Hecke K).fin a * (1 : Hecke K).bell x a := by
    rw [fin_congr (b := 1) _ (by simp [one_𝔪]), fin_one]
    simp only [bell, HeckeCharacters₂.Harmonic.bell, Hecke.harmonic, order, one_t, one_n, Pi.zero_apply, Int.natAbs_zero, Nat.zero_mod, ite_self, pow_zero, ofReal_zero, zero_mul, neg_zero, exp_zero,
      Finset.prod_const_one, one_mul, ← ofReal_prod]
    exact_mod_cast Finset.prod_pos fun _ _ => Real.exp_pos _
  obtain ⟨W, W0, rfl⟩ : ∃ w : ℝ, 0 ≤ w ∧ W = w := by
    have a := (p 0 0).trans_le (le_hasSum (S 1 0) 0 fun _ _ => (p _ _).le)
    have b : 0 ≤ (1 : Hecke K).theta (r (ClassGroup.mk0 d * 1)⁻¹) (-0 - lg (δ 1 : K)) := tsum_nonneg fun _ => (p _ _).le
    rw [conj_eq_iff_im.2 (nonneg_iff.1 b).2.symm, div_pos_iff_of_pos_right (by exact_mod_cast mul_pos (N 1) (Real.exp_pos _))] at a
    have := (pos_of_mul_pos_left a b).le
    exact ⟨W.re, (nonneg_iff.1 this).1, (eq_re_of_ofReal_le this)⟩
  refine ⟨W, c, W0, fun y => mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := Units.torsion K)).ne') ?_⟩
  rw [← h r (fun _ => co _) (by rw [show _ ∘ r = id from funext hr]; exact Function.bijective_id), mul_left_comm, ← conj_natCast, ← map_mul, ← h (fun i => r (ClassGroup.mk0 d * i)⁻¹) (fun _ => co _)
    (by simpa [Function.comp_def, hr] using ((Equiv.mulLeft (ClassGroup.mk0 d)).trans (Equiv.inv _)).bijective), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [one_χ (n _), map_one, one_mul]
  conv_rhs => rw [← integral_reflect T (theta_periodic _ _ _) (-res (lg (δ i : K))), ← integral_conj, ← integral_const_mul]
  refine congrArg _ (funext fun x => (S i _).tsum_eq.trans ?_)
  rw [sum_join, Real.exp_sub, Real.exp_log (N i), ← neg_add', join_add (δ0 i), ← join_res (-_), map_neg, res_join, ← hδ i]
  have := N i
  have e : (Ideal.absNorm (r i).1 : ℂ) ≠ 0 := by exact_mod_cast this.ne'
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, sum_join, Submonoid.coe_mul, map_mul, d, l, Nat.cast_mul]
  rw [Real.log_mul (by have := level_pos (1 : Hecke K); positivity) (N _).ne', Real.log_mul (by have := level_pos (1 : Hecke K); positivity) this.ne', neg_add' x, neg_sub_comm x]
  push_cast; field_simp; ring_nf

theorem dedekindZetaRootNumberOne_holds : DedekindZetaRootNumberOne := fun K _ _ => by
  obtain ⟨W, c, W0, h⟩ := Zeta.law K
  have l : ((1 : Hecke K).level : ℝ) = |(discr K : ℝ)| := by simp [level, one_𝔪, Nat.cast_natAbs]
  have N0 : 0 < |(discr K : ℝ)| := l ▸ Nat.cast_pos.2 (level_pos 1)
  set L := Real.log (1 : Hecke K).level with hL
  let f (y : ℝ) := (1 : Hecke K).smooth (y + -(L / 2))
  have dc (σ) (hσ : σ > 1) : HeckeCharacters₂.Decays f σ := ((decays_kernel 1 (one_pos.trans hσ)).tsum (summable_abs 1 hσ)).add _
  have lp {s : ℂ} (t : 1 < s.re) : HeckeCharacters₂.lap f s * 2 ^ Fintype.card (InfinitePlace K) = factor (1 : Hecke K) s * series (1 : Hecke K) s := by
    have k := lap_kernel (1 : Hecke K) (one_pos.trans t)
    rw [HeckeCharacters₂.lap_add, show HeckeCharacters₂.lap (smooth (1 : Hecke K)) s = _ from HeckeCharacters₂.hasSum_lap (.of_integral_ne_zero (k.trans_ne (div_ne_zero (gamma_ne_zero _ (one_pos.trans t)) (by simp)))) (summable_exp 1 t), k, factor, series]
    simp only [term_eq, ← hL]; push_cast; field_simp
  have g (y : ℝ) : c + f (-y) = (W * Real.exp (L / 2) : ℝ) * exp y * conj (c + f y) := by
    rw [h, show -(-y + -(L / 2)) - L = y + -(L / 2) by ring, div_eq_mul_inv, ← ofReal_inv, ← Real.exp_neg, neg_add, neg_neg, neg_neg, Real.exp_add]; push_cast; ring
  generalize W * Real.exp (L / 2) = ε, (mul_nonneg W0 (Real.exp_pos (L / 2)).le) = ε0 at g
  obtain rfl : ε = 1 := by_contra fun e => by
    have z (y : ℝ) : f y = -c := by
      have a := g (-y)
      rw [g y, neg_neg, map_mul, map_mul, conj_conj, conj_ofReal, ← exp_conj, conj_ofReal, ofReal_neg, exp_neg] at a
      have : ((ε ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sub_ne_zero.2 fun x => e ((pow_eq_one_iff_of_nonneg ε0 two_ne_zero).1 x))
      refine mul_left_cancel₀ this ?_
      field_simp at a; push_cast; linear_combination -a
    obtain ⟨C, hC⟩ := (dc 2 one_lt_two).2
    have c0 : ‖c‖ ≤ C * 0 := ge_of_tendsto' ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show -2 < (0 : ℝ) by simp))).const_mul C) fun y => by simpa [z] using hC y
    have t : 1 < re 2 := by simp
    exact mul_ne_zero (factor_ne_zero _ (one_pos.trans t)) (series_ne_zero _ t) (by rw [← lp t]; simp [HeckeCharacters₂.lap, z, show c = 0 by simpa using c0])
  obtain ⟨M, dM, -, e⟩ := HeckeCharacters₂.riemann dc g
  have dM' : Differentiable ℂ fun s => conj (M (1 - conj s)) := Proofs₂.SelbergMembership_one.st_diff dM
  refine ⟨(1 : Hecke K).shifts, ⟨⟨1, by simp [ch]⟩, fun x hx => ?_, N0, norm_one, {0},
    fun s => (s * (s - 1) * (M s + conj (M (1 - conj s))) + conj c * s - c * (s - 1)) * 2 ^ Fintype.card (InfinitePlace K), by fun_prop, fun s => by simp [map_ofNat]; ring, fun s hs => ?_⟩, ?_⟩
  · simp only [shifts, Multiset.mem_sum, Multiset.mem_map] at hx
    obtain ⟨v, -, i, -, rfl⟩ := hx
    exact add_nonneg (shift_re 1 v) i.cast_nonneg
  · have t := one_lt_two.trans hs
    have g : ig (1 : Hecke K).shifts s = ((1 : Hecke K).gamma s)⁻¹ := by
      rw [ig, Multiset.prod_map_inv, shifts, Finset.sum, ← Multiset.join, ← Multiset.bind, Multiset.map_bind, Multiset.prod_bind]
      simp only [Multiset.map_map]; rfl
    convert (1 : Hecke K).hasProd t using 1
    · funext v
      simp [eulerFactorPolynomial, ch, q, term_apply, one_χ v.ne_bot, cpow_neg]
    · have := (1 : Hecke K).gamma_ne_zero (one_pos.trans t)
      have s0 : s ≠ 0 := fun x => by simp [x] at t; linarith
      have s1 : s - 1 ≠ 0 := fun x => by simp [sub_eq_zero.1 x] at t
      have a := lp t
      rw [e s t, factor, l, div_mul_eq_mul_div (_ : ℂ) 2, mul_div_assoc _ s, ← ofReal_cpow_eq N0] at a
      have := Link.G.pow_ne N0 (s / 2)
      simp only [g, Multiset.map_singleton, Multiset.prod_singleton, ofReal_zero, zero_mul, sub_zero, ofReal_one, one_mul] at a ⊢
      field_simp at a ⊢
      linear_combination a
  · rw [shifts, Multiset.sum_sum, re_sum, InfinitePlace.nrComplexPlaces, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases r : v.IsReal <;> simp [shift, order, one_t, one_n, InfinitePlace.mult, r, ← InfinitePlace.not_isReal_iff_isComplex, Multiset.range_succ]

end GeneralLinearForms.EpsilonFactors₂
