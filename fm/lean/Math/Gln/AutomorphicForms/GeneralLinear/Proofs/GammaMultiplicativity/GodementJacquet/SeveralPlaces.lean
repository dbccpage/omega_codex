import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GodementJacquetSeveralPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.Shift

open NumberField IsDedekindDomain RamanujanSelberg Complex Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.DeepCharacters GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.GodementJacquetShift (q_pos rootMultiplicity_prod_eq_sum prod_ne eul_sum eul_map multiset_map_finset_sum₁₈ rpow_neg_mul_residueCard_cpow_neg)

namespace GeneralLinearForms.Proofs₂.GodementJacquetSeveralPlaces

theorem residueCard_cpow_neg_eq_prime_cpow_pow {k : Type} [Field k] [NumberField k] (u : Pl k) (p f : ℕ) (hp : 0 < p) (h : Ideal.absNorm u.asIdeal = p ^ f) (s : ℂ) : qs u s = ((p : ℂ) ^ (-s)) ^ f := by
  have hq : (q u : ℂ) = (((p : ℝ) ^ f : ℝ) : ℂ) := by
    unfold q; rw [h]; push_cast; rfl
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold qs
  rw [hq, Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hp0 f).ne'), ← Complex.ofReal_log (pow_pos hp0 f).le, Real.log_pow, Complex.cpow_def_of_ne_zero hpc, ← Complex.exp_nat_mul,
    ← Complex.natCast_log]
  congr 1; push_cast; ring

theorem dirichletCharacter_place_eq_pow {k : Type} [Field k] [NumberField k] (u : Pl k) (p f m : ℕ) (h : Ideal.absNorm u.asIdeal = p ^ f) (χ : DirichletCharacter ℂ m) : DeepCharacters.dc χ u = (χ p) ^ f := by
  unfold DeepCharacters.dc; rw [h]; push_cast; rw [map_pow]

theorem main : NumberFieldPlaces.St_q1 → GodementJacquetDirichletTwist → RootMultiplicityCompMonomial → WhittakerExponentBound.GodementJacquetFunctionalEquationAtP := by
  intro _ hgjd hrmX k _ _ _ _ p M V T fd Y a' o hOv hEx hcop hY hGs
  have hp0 : 0 < p := hOv.1.pos
  let β : Fin Y.r → Sys k := fun i u => if h : u ∉ V ∪ T then (hY u h).choose i else 0
  have hβ : ∀ u (h : u ∉ V ∪ T), (∀ i, Sat u (Y.f i).φ (β i u)) ∧ a' u = ∑ i, (β i u).map fun w : ℂ => w * (q u ^ (-Y.x i) : ℝ) := by
    intro u h
    have := (hY u h).choose_spec
    simp only [β, dif_pos h]
    exact this
  choose P Q A B j₀ hPQ hT using fun i => hgjd k p M V T fd (Y.f i) (β i) (o i) hOv hEx hcop (fun u hu => (hβ u hu).1 i) (hGs i)
  have hl : ∀ (i : Fin Y.r) (u : Pl k), (((q u) ^ (-Y.x i) : ℝ) : ℂ) ≠ 0 := fun i u => by
    have : (0 : ℝ) < (q u) ^ (-Y.x i) := Real.rpow_pos_of_pos (q_pos u) _
    exact_mod_cast this.ne'
  have cP := fun (i : Fin Y.r) (u : Pl k) (hu : u ∈ V) (y : ℂ) (hy : y ≠ 0) => hrmX (P i u) _ y (fd u) (hPQ i u hu).1 (hl i u) hy (hOv.2.2 u hu).1
  have cQ := fun (i : Fin Y.r) (u : Pl k) (hu : u ∈ V) (y : ℂ) (hy : y ≠ 0) => hrmX (Q i u) _ y (fd u) (hPQ i u hu).2.1 (hl i u) hy (hOv.2.2 u hu).1
  have nP : ∀ i ∈ (Finset.univ : Finset (Fin Y.r)), ∏ u ∈ V, (P i u).comp (C (((q u) ^ (-Y.x i) : ℝ) : ℂ) * X ^ fd u) ≠ 0 := fun i _ => Finset.prod_ne_zero_iff.mpr fun u hu => (cP i u hu 1 one_ne_zero).1
  have nQ : ∀ i ∈ (Finset.univ : Finset (Fin Y.r)), ∏ u ∈ V, (Q i u).comp (C (((q u) ^ (-Y.x i) : ℝ) : ℂ) * X ^ fd u) ≠ 0 := fun i _ => Finset.prod_ne_zero_iff.mpr fun u hu => (cQ i u hu 1 one_ne_zero).1
  refine ⟨∏ i, ∏ u ∈ V, (P i u).comp (C (((q u) ^ (-Y.x i) : ℝ) : ℂ) * X ^ fd u), ∏ i, ∏ u ∈ V, (Q i u).comp (C (((q u) ^ (-Y.x i) : ℝ) : ℂ) * X ^ fd u),
    fun s => ∏ i, A i (s + Y.x i), fun s => ∏ i, B i (s - Y.x i), ∑ i, j₀ i, Finset.prod_ne_zero_iff.mpr nP, Finset.prod_ne_zero_iff.mpr nQ, fun z hz => ?_, ?_⟩
  · have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
    rw [rootMultiplicity_prod_eq_sum _ _ nP, rootMultiplicity_prod_eq_sum _ _ nQ]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rootMultiplicity_prod_eq_sum _ _ (fun u hu => (cP i u hu 1 one_ne_zero).1), rootMultiplicity_prod_eq_sum _ _ (fun u hu => (cQ i u hu 1 one_ne_zero).1)]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hqu := q_pos u
    have hx : (((q u) ^ Y.x i : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < (q u) ^ Y.x i := Real.rpow_pos_of_pos hqu _
      exact_mod_cast this.ne'
    have e : (((q u) ^ (-Y.x i) : ℝ) : ℂ) * z⁻¹ ^ fd u = (z ^ fd u * (((q u) ^ Y.x i : ℝ) : ℂ))⁻¹ := by
      rw [Real.rpow_neg hqu.le, Complex.ofReal_inv, mul_inv, inv_pow, mul_comm]
    rw [(cP i u hu _ hzi).2, (cQ i u hu _ hzi).2, e]
    exact (hPQ i u hu).2.2 _ (mul_ne_zero (pow_ne_zero _ hz) hx)
  · intro j hj χ hD
    have hji : ∀ i, j₀ i ≤ j := fun i => le_trans (Finset.single_le_sum (f := j₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hj
    choose Z c b σ dZ nZ hc0 hZ using fun i => hT i j (hji i) χ hD
    have hZZ := prod_ne Finset.univ (fun i s => Z i (s + Y.x i)) (fun i => (dZ i).comp (differentiable_id.add_const _)) (fun i h => nZ i (by
      funext s
      have := congrFun h (s - Y.x i)
      simpa using this))
    refine ⟨fun s => ∏ i, Z i (s + Y.x i), ∏ i, c i * exp (-(b i * Y.x i)), ∑ i, b i, ∑ i, (|σ i| + |Y.x i|), hZZ.1, hZZ.2,
      Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hc0 i) (exp_ne_zero _), fun s hs => ?_⟩
    have hle : ∀ i, |σ i| + |Y.x i| ≤ ∑ i, (|σ i| + |Y.x i|) := fun i =>
      Finset.single_le_sum (f := fun i => |σ i| + |Y.x i|) (fun _ _ => by positivity) (Finset.mem_univ i)
    have h1 : ∀ i, σ i < (s + Y.x i).re := fun i => by
      have := hle i
      have a1 := le_abs_self (σ i)
      have a2 := neg_abs_le (Y.x i)
      simp only [add_re, ofReal_re]; linarith
    have h2 : ∀ i, σ i < (s - Y.x i).re := fun i => by
      have := hle i
      have a1 := le_abs_self (σ i)
      have a2 := le_abs_self (Y.x i)
      simp only [sub_re, ofReal_re]; linarith
    choose L L0 hL hL0 g1 g10 using fun i => hZ i _ (h1 i)
    choose M0 M1 hM0 hM g20 g2 using fun i => hZ i _ (h2 i)
    have ev : ∀ (R : Fin Y.r → Pl k → ℂ[X]), (∏ i, ∏ u ∈ V, (R i u).comp (C (((q u) ^ (-Y.x i) : ℝ) : ℂ) * X ^ fd u)).eval (χ p * (p : ℂ) ^ (-s)) = ∏ i, ∏ u ∈ V, (R i u).eval (DeepCharacters.dc χ u * qs u (s + Y.x i)) := by
      intro R
      rw [eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [eval_prod]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [eval_comp, eval_mul, eval_C, eval_pow, eval_X, ← rpow_neg_mul_residueCard_cpow_neg, dirichletCharacter_place_eq_pow u p (fd u) _ (hOv.2.2 u hu).2, residueCard_cpow_neg_eq_prime_cpow_pow u p (fd u) hp0 (hOv.2.2 u hu).2, mul_pow]
      congr 1; ring
    refine ⟨∏ i, L i, ∏ i, M1 i, ?_, ?_, ?_, ?_⟩
    · have := hasProd_prod (s := Finset.univ) fun i _ => hL i
      unfold LR
      convert this using 2 with u
      have hu : u.1 ∉ V ∪ T := u.2
      rw [(hβ u.1 hu).2, eul_sum, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [eul_map, ← rpow_neg_mul_residueCard_cpow_neg]
      congr 2; ring
    · have := hasProd_prod (s := Finset.univ) fun i _ => hM i
      unfold LR
      convert this using 2 with u
      have hu : u.1 ∉ V ∪ T := u.2
      have hqu := q_pos u.1
      unfold iv
      rw [(hβ u.1 hu).2, multiset_map_finset_sum₁₈, eul_sum, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have e1 : ((β i u.1).map fun w : ℂ => w * (q u.1 ^ (-Y.x i) : ℝ)).map (·⁻¹) = ((β i u.1).map (·⁻¹)).map fun w : ℂ => w * (q u.1 ^ (-(-Y.x i)) : ℝ) := by
        simp only [Multiset.map_map, Function.comp]
        congr 1; funext w
        rw [mul_inv, neg_neg, Real.rpow_neg hqu.le, Complex.ofReal_inv, inv_inv]
      rw [e1, eul_map]
      have e2 : (((q u.1) ^ (-(-Y.x i)) : ℝ) : ℂ) * ((DeepCharacters.dc χ u.1)⁻¹ * qs u.1 s) = (DeepCharacters.dc χ u.1)⁻¹ * qs u.1 (s - Y.x i) := by
        have := rpow_neg_mul_residueCard_cpow_neg u.1 (-Y.x i) s
        rw [mul_left_comm, this]; congr 2; push_cast; ring
      rw [e2]
    · rw [ev, ev]
      show (∏ i, _) * (∏ i, Z i (s + Y.x i)) = (∏ i, _) * (∏ i, A i (s + Y.x i)) * ∏ i, L i
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => g1 i
    · have e4 : ∀ i, Z i (1 - s + Y.x i) = c i * exp (b i * (s - Y.x i)) * B i (s - Y.x i) * M1 i := fun i => by
        rw [← g2 i]; congr 1; ring
      simp only [e4]
      rw [Finset.sum_mul, exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : exp (b i * (s - Y.x i)) = exp (-(b i * Y.x i)) * exp (b i * s) := by
        rw [← exp_add]; congr 1; ring
      rw [this]; ring

end GeneralLinearForms.Proofs₂.GodementJacquetSeveralPlaces
