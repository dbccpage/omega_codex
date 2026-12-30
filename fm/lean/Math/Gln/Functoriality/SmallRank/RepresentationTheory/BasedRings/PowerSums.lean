import Gln.Functoriality.SmallRank.NumberFields.RootsOfUnity.MannTheorem
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.FourierCoefficients
section
open Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace PowerSumSeparation

theorem sum_eval_mul_pow_eq_sum_coeff_mul_powerSum {n : ℕ} (z : Fin n → ℂ) (Q : ℂ[X]) (j : ℕ) :
    ∑ k, Q.eval (z k) * z k ^ j =
      ∑ d ∈ Finset.range (Q.natDegree + 1), Q.coeff d * ∑ k, z k ^ (j + d) := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem exists_polynomial_separating_powerSum {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    ∃ (Q : ℂ[X]) (m : ℕ), 1 ≤ m ∧ Q.eval (z i) ≠ 0 ∧
      ∀ j : ℕ, ∑ k, Q.eval (z k) * z k ^ j = (m : ℂ) * Q.eval (z i) * z i ^ j := by
  refine ⟨∏ v ∈ (Finset.univ.image z).erase (z i), (X - Polynomial.C v),
    (Finset.univ.filter fun k => z k = z i).card, ?_, ?_, ?_⟩
  · exact Finset.card_pos.mpr ⟨i, by simp⟩
  · rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro v hv
    have := (Finset.mem_erase.mp hv).1
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (Ne.symm this)
  · intro j
    set Q : ℂ[X] := ∏ v ∈ (Finset.univ.image z).erase (z i), (X - Polynomial.C v) with hQ
    have h0 : ∀ k, z k ≠ z i → Q.eval (z k) = 0 := by
      intro k hk
      rw [hQ, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (i := z k) (Finset.mem_erase.mpr ⟨hk, by simp⟩) (by simp)
    have h1 : ∀ k, Q.eval (z k) * z k ^ j =
        if z k = z i then Q.eval (z i) * z i ^ j else 0 := by
      intro k
      split_ifs with h
      · rw [h]
      · rw [h0 k h, zero_mul]
    rw [Finset.sum_congr rfl (fun k _ => h1 k)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring

theorem pB' : PowerSumsBoundRoots := by
  intro n z c r hr h i
  by_contra hlt
  push Not at hlt
  obtain ⟨Q, m, hm, hQ, hj⟩ := exists_polynomial_separating_powerSum z i
  set y := z i
  set A : ℝ := ‖(m : ℂ) * Q.eval y‖ with hA
  have hApos : 0 < A := by
    rw [hA, norm_pos_iff]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hQ
  set K : ℝ := ∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d‖ * (c * r ^ d) with hK
  have hb : ∀ j : ℕ, A * ‖y‖ ^ j ≤ K * r ^ j := by
    intro j
    have e := sum_eval_mul_pow_eq_sum_coeff_mul_powerSum z Q j
    rw [hj j] at e
    calc A * ‖y‖ ^ j = ‖(m : ℂ) * Q.eval y * y ^ j‖ := by rw [norm_mul, norm_pow]
      _ = ‖∑ d ∈ Finset.range (Q.natDegree + 1), Q.coeff d * ∑ k, z k ^ (j + d)‖ := by rw [e]
      _ ≤ ∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d * ∑ k, z k ^ (j + d)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d‖ * (c * r ^ d) * r ^ j := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [norm_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have := h (j + d)
          rw [pow_add] at this
          calc _ ≤ _ := this
            _ = _ := by ring
      _ = K * r ^ j := by rw [hK, Finset.sum_mul]
  have hq : 1 < ‖y‖ / r := (one_lt_div hr).mpr hlt
  obtain ⟨j, hj2⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (K / A)).exists
  have h3 := hb j
  rw [div_pow, div_lt_div_iff₀ hApos (pow_pos hr j)] at hj2
  nlinarith

theorem exists_fin_map_eq_of_card (s : Multiset ℂ) (N : ℕ) (h : s.card = N) :
    ∃ x : Fin N → ℂ, (Finset.univ.val.map x) = s := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  obtain rfl : l.length = N := h
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

theorem aeval_esymm_eq_of_powerSum_eq {N : ℕ} (x y : Fin N → ℂ)
    (h : ∀ j, 1 ≤ j → j ≤ N → ∑ i, x i ^ j = ∑ i, y i ^ j) (k : ℕ) :
    k ≤ N → MvPolynomial.aeval x (MvPolynomial.esymm (Fin N) ℂ k) =
      MvPolynomial.aeval y (MvPolynomial.esymm (Fin N) ℂ k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    have ex := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin N) ℂ k)
    have ey := congrArg (MvPolynomial.aeval y) (MvPolynomial.mul_esymm_eq_sum (Fin N) ℂ k)
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at ex ey
    apply mul_left_cancel₀ hk0
    rw [ex, ey]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    have h1' := Finset.HasAntidiagonal.mem_antidiagonal.mp h1
    rw [ih a.1 h2 (by omega)]
    congr 1
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    exact h a.2 (by omega) (by omega)

theorem ps_aux {N : ℕ} (x y : Fin N → ℂ)
    (h : ∀ j, 1 ≤ j → j ≤ N → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  have hE : ∀ k, k ≤ N → (Finset.univ.val.map x).esymm k = (Finset.univ.val.map y).esymm k := by
    intro k hk
    have := aeval_esymm_eq_of_powerSum_eq x y h k hk
    rwa [MvPolynomial.aeval_esymm_eq_multiset_esymm,
      MvPolynomial.aeval_esymm_eq_multiset_esymm] at this
  have hP : ((Finset.univ.val.map x).map fun t => X - Polynomial.C t).prod =
      ((Finset.univ.val.map y).map fun t => X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hE j (by have := Finset.mem_range.mp hj; omega)]
  have := congrArg Polynomial.roots hP
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

theorem pS' : PS := by
  intro s u hc h
  obtain ⟨N, hN⟩ : ∃ N, s.card = N := ⟨_, rfl⟩
  obtain ⟨x, rfl⟩ := exists_fin_map_eq_of_card s N hN
  obtain ⟨y, rfl⟩ := exists_fin_map_eq_of_card u N (hc ▸ hN)
  refine ps_aux x y fun j h1 h2 => ?_
  have := h j h1 (by omega)
  simp only [Multiset.map_map, Function.comp_def] at this
  exact this

end PowerSumSeparation
end SchurFunctorLifts
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace PowerSumSeparation

theorem key {n : ℕ} (y : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, |(f (y i) : ℝ) - y i| < ε := by
  have hli : LinearIndepOn ℚ id ({1} : Set ℝ) := by
    simp
  let B := Module.Basis.extend hli
  have h1mem : (1 : ℝ) ∈ hli.extend (Set.subset_univ _) :=
    hli.subset_extend _ (by simp)
  let i0 : hli.extend (Set.subset_univ _) := ⟨1, h1mem⟩
  have hB : B i0 = 1 := Module.Basis.extend_apply_self hli i0
  set M : ℝ := 1 + ∑ j, ∑ b ∈ (B.repr (y j)).support, |((B.repr (y j) b : ℚ) : ℝ)| with hMdef
  have hS0 : ∀ j, 0 ≤ ∑ b ∈ (B.repr (y j)).support, |((B.repr (y j) b : ℚ) : ℝ)| :=
    fun j => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 < M := by
    have : 0 ≤ ∑ j, ∑ b ∈ (B.repr (y j)).support, |((B.repr (y j) b : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun j _ => hS0 j
    linarith
  set η := ε / M with hη
  have hηpos : 0 < η := div_pos hε hM
  have hq : ∀ b, ∃ q : ℚ, |(q : ℝ) - B b| < η ∧ (b = i0 → q = 1) := by
    intro b
    by_cases hb : b = i0
    · refine ⟨1, ?_, fun _ => rfl⟩
      rw [hb, hB]
      simpa using hηpos
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show B b - η < B b + η by linarith)
      refine ⟨q, ?_, fun h => absurd h hb⟩
      rw [abs_lt]
      constructor <;> linarith
  choose g hg hg0 using hq
  let f : ℝ →ₗ[ℚ] ℚ := B.constr ℚ g
  have hval : ∀ x : ℝ, (f x : ℝ) - x =
      ∑ b ∈ (B.repr x).support, ((B.repr x b : ℚ) : ℝ) * ((g b : ℝ) - B b) := by
    intro x
    have e1 : (f x : ℝ) = ∑ b ∈ (B.repr x).support, ((B.repr x b : ℚ) : ℝ) * (g b : ℝ) := by
      have : f x = ∑ b ∈ (B.repr x).support, B.repr x b * g b := by
        simp [f, Module.Basis.constr_apply, Finsupp.sum]
      rw [this]
      push_cast
      rfl
    have e2 : ∑ b ∈ (B.repr x).support, ((B.repr x b : ℚ) : ℝ) * B b = x := by
      conv_rhs => rw [← B.linearCombination_repr x]
      simp [Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [e1, e2]
  refine ⟨f, ?_, fun j => ?_⟩
  · rw [← hB]
    simp only [f, Module.Basis.constr_basis]
    exact hg0 i0 rfl
  · rw [hval]
    set Sj := ∑ b ∈ (B.repr (y j)).support, |((B.repr (y j) b : ℚ) : ℝ)| with hSj
    have hle : Sj ≤ M - 1 := by
      rw [hMdef]
      have := Finset.single_le_sum (f := fun j =>
        ∑ b ∈ (B.repr (y j)).support, |((B.repr (y j) b : ℚ) : ℝ)|)
        (fun j _ => hS0 j) (Finset.mem_univ j)
      simpa using this
    calc _ ≤ ∑ b ∈ (B.repr (y j)).support, |((B.repr (y j) b : ℚ) : ℝ) * ((g b : ℝ) - B b)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ (B.repr (y j)).support, |((B.repr (y j) b : ℚ) : ℝ)| * η := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hg b).le (abs_nonneg _)
      _ = Sj * η := by rw [hSj, Finset.sum_mul]
      _ ≤ (M - 1) * η := mul_le_mul_of_nonneg_right hle hηpos.le
      _ < M * η := by nlinarith
      _ = ε := by rw [hη]; field_simp

variable {n : ℕ}

def q (x : Fin n → ℝ) : T n := fun i => (x i : UnitAddCircle)
def dot (w : W n) (x : Fin n → ℝ) : ℝ := ∑ i, (w i : ℝ) * x i

theorem q_cont : Continuous (q : (Fin n → ℝ) → T n) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

theorem ev_q (x : Fin n → ℝ) (w : W n) :
    ev (q x) (laurentMonomial₃ w) = Complex.exp (2 * Real.pi * Complex.I * (dot w x : ℝ)) := by
  rw [evalTorus_monomial, dot, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  change (∏ i, fourier (w i) (q x i)) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  change fourier (w i) ((x i : ℝ) : UnitAddCircle) = _
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem complexEval_monomial_eq_exp (α : Fin n → ℂˣ) (a : Fin n → ℝ)
    (h : ∀ i, (α i : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (a i : ℝ))) (w : W n) :
    evC α (laurentMonomial₃ w) = Complex.exp (2 * Real.pi * Complex.I * (dot w a : ℝ)) := by
  rw [evalUnits_monomial, dot, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, h, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem exp_one_iff (y : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (y : ℝ)) = 1 ↔ ∃ m : ℤ, y = m := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h2 := Complex.two_pi_I_ne_zero
    have : (y : ℂ) = m := by
      apply mul_left_cancel₀ h2
      rw [hm]; ring
    exact_mod_cast this
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩

theorem fin_order (r : ℚ) :
    IsOfFinOrder (Complex.exp (2 * Real.pi * Complex.I * ((r : ℝ) : ℝ))) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨r.den, r.den_pos, ?_⟩
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨r.num, ?_⟩
  have : (r : ℂ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  push_cast
  linear_combination (2 * Real.pi * Complex.I) * this

theorem tors (r : Fin n → ℚ) : IsOfFinAddOrder (q fun i => (r i : ℝ)) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨∏ i, (r i).den, Finset.prod_pos fun i _ => (r i).den_pos, ?_⟩
  funext i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (r i).den) (Finset.mem_univ i)
  have h : (r i).den • (((r i : ℚ) : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨(r i).num, ?_⟩
    have := Rat.mul_den_eq_num (r i)
    have h2 : ((r i : ℚ) : ℝ) * (r i).den = (r i).num := by exact_mod_cast this
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    linarith
  show (∏ i, (r i).den) • (((r i : ℚ) : ℝ) : UnitAddCircle) = 0
  rw [hc, mul_comm, mul_smul, h, smul_zero]

theorem dot_comp (f : ℝ →ₗ[ℚ] ℚ) (w : W n) (s : Fin n → ℝ) :
    dot w (fun i => (f (s i) : ℝ)) = (f (dot w s) : ℝ) := by
  rw [dot, dot, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (w i : ℝ) * s i = w i • s i := (zsmul_eq_mul _ _).symm
  rw [h, map_zsmul]
  simp

theorem f_int (f : ℝ →ₗ[ℚ] ℚ) (h1 : f 1 = 1) (m : ℤ) : f (m : ℝ) = m := by
  have : (m : ℝ) = m • (1 : ℝ) := by simp
  rw [this, map_zsmul, h1]
  simp

theorem step2 (α : Fin n → ℂˣ) (s : Fin n → ℝ) (hs : q s ∈ Ch α) :
    q s ∈ closure {t | t ∈ Ch α ∧ IsOfFinAddOrder t} := by
  have hcl : s ∈ closure {x : Fin n → ℝ | ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ x = fun i => (f (s i) : ℝ)} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f, h1, h2⟩ := key s ε hε
    refine ⟨_, ⟨f, h1, rfl⟩, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq, abs_sub_comm]
    exact h2 i
  refine map_mem_closure q_cont hcl ?_
  rintro x ⟨f, h1, rfl⟩
  refine ⟨fun w hw => ?_, tors fun i => f (s i)⟩
  have h := hs w hw
  rw [ev_q, exp_one_iff] at h ⊢
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [dot_comp, hm, f_int f h1]; simp⟩

theorem dot_add (w : W n) (s u : Fin n → ℝ) (δ : ℝ) :
    dot w (fun i => s i + δ * u i) = dot w s + δ * dot w u := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_sub (w : W n) (s u : Fin n → ℝ) :
    dot w (fun i => s i - u i) = dot w s - dot w u := by
  simp only [dot, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem step1 (α : Fin n → ℂˣ) (a : Fin n → ℝ)
    (ha : ∀ i, (α i : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (a i : ℝ)))
    (S : Finset (W n)) (hS : ∀ w ∈ S, ¬ IsOfFinOrder (evC α (laurentMonomial₃ w)))
    (s : Fin n → ℝ) (hs : q s ∈ Ch α) :
    q s ∈ closure {t | t ∈ Ch α ∧ ∀ w ∈ S, ev t (laurentMonomial₃ w) ≠ 1} := by
  obtain ⟨f0, h01, -⟩ := key (fun _ : Fin 0 => (0 : ℝ)) 1 one_pos
  set u : Fin n → ℝ := fun i => a i - (f0 (a i) : ℝ) with hu
  have hdu : ∀ w, dot w u = dot w a - (f0 (dot w a) : ℝ) := by
    intro w
    rw [hu, dot_sub, dot_comp]
  let Bd : Set ℝ := ⋃ w ∈ (S : Set (W n)), ⋃ m : ℤ, {((m : ℝ) - dot w s) / dot w u}
  have hBc : Bd.Countable :=
    Set.Countable.biUnion (Finset.countable_toSet S) fun w _ =>
      Set.countable_iUnion fun m => Set.countable_singleton _
  have h0 : (0 : ℝ) ∈ closure Bdᶜ := (hBc.dense_compl ℝ) 0
  have hc : Continuous fun δ : ℝ => q (fun i => s i + δ * u i) :=
    q_cont.comp (continuous_pi fun i => by fun_prop)
  have key2 := map_mem_closure (t := {t | t ∈ Ch α ∧ ∀ w ∈ S, ev t (laurentMonomial₃ w) ≠ 1}) hc h0 ?_
  · simpa using key2
  intro δ hδ
  refine ⟨fun w hw => ?_, fun w hw h => ?_⟩
  · rw [complexEval_monomial_eq_exp α a ha, exp_one_iff] at hw
    obtain ⟨m, hm⟩ := hw
    have hz : dot w u = 0 := by rw [hdu, hm, f_int f0 h01]; simp
    have h := hs w (by rw [complexEval_monomial_eq_exp α a ha, exp_one_iff]; exact ⟨m, hm⟩)
    rw [ev_q] at h ⊢
    rw [dot_add, hz, mul_zero, add_zero]
    exact h
  · have hz : dot w u ≠ 0 := by
      intro hz
      rw [hdu, sub_eq_zero] at hz
      apply hS w hw
      rw [complexEval_monomial_eq_exp α a ha, hz]
      exact fin_order _
    rw [ev_q, exp_one_iff, dot_add] at h
    obtain ⟨m, hm⟩ := h
    apply hδ
    simp only [Bd, Set.mem_iUnion]
    refine ⟨w, hw, m, ?_⟩
    rw [Set.mem_singleton_iff, ← hm]
    field_simp
    ring

end PowerSumSeparation

theorem dT' : TorsionCharactersDense := by
  intro n α hα S hS t ht
  have hexa : ∀ i, ∃ a : ℝ, (α i : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (a : ℝ)) := by
    intro i
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp (hα i)
    refine ⟨θ / (2 * Real.pi), ?_⟩
    rw [← hθ]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  choose a ha using hexa
  have hlift : ∀ t : T n, ∃ s : Fin n → ℝ, PowerSumSeparation.q s = t := by
    intro t
    choose s hs using fun i => QuotientAddGroup.mk_surjective (t i)
    exact ⟨s, funext hs⟩
  have hU : IsOpen {t : T n | ∀ w ∈ S, ev t (laurentMonomial₃ w) ≠ 1} := by
    have : {t : T n | ∀ w ∈ S, ev t (laurentMonomial₃ w) ≠ 1} =
        ⋂ w ∈ S, {t : T n | UnitAddTorus.mFourier w t ≠ 1} := by
      ext t
      simp [evalTorus_monomial]
    rw [this]
    exact isOpen_biInter_finset fun w _ =>
      isOpen_ne_fun (UnitAddTorus.mFourier w).continuous continuous_const
  obtain ⟨s, rfl⟩ := hlift t
  have h1 := PowerSumSeparation.step1 α a ha S hS s ht
  refine closure_minimal ?_ isClosed_closure h1
  rintro t' ⟨hC, hV⟩
  obtain ⟨s', rfl⟩ := hlift t'
  have h2 := PowerSumSeparation.step2 α s' hC
  have h3 := hU.inter_closure ⟨hV, h2⟩
  refine closure_mono ?_ h3
  rintro x ⟨hx1, hx2, hx3⟩
  exact ⟨hx2, hx3, hx1⟩

end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts
theorem dT : TorsionCharactersDense := dT'
theorem pS : PS := PowerSumSeparation.pS'
theorem pB : PowerSumsBoundRoots := PowerSumSeparation.pB'
end SchurFunctorLifts
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace SchurDominantMass
variable {n : ℕ}

def dm0 (n : ℕ) : OneBlockDominantWeight n := ⟨0, fun _ _ _ _ => le_rfl⟩

theorem dom_e (r : ℕ) : Dom (fun _ : Fin n => (0 : ℕ)) (fun i => if i.val < r then (1 : ℤ) else 0) := by
  intro i j hij _
  have : i.val ≤ j.val := hij
  by_cases h : j.val < r
  · simp [h, show i.val < r by omega]
  · simp only [h, if_false]
    split_ifs <;> norm_num

theorem eq_of_alternant_add_dd_eq (hA : AlternantBasicProperties) {l l' : OneBlockDominantWeight n} (h : aa (l.1 + dd n) = aa (l'.1 + dd n)) : l = l' := by
  have h1 := (hA n).2.2.2.2.2.1 l l'
  have h2 := (hA n).2.2.2.2.2.1 l' l'
  rw [h] at h1
  by_contra hne
  rw [if_neg hne] at h1
  rw [if_pos rfl] at h2
  rw [h1] at h2
  exact zero_ne_one h2

theorem cancel (hA : AlternantBasicProperties) {f g : IntLaurentPolynomialRing n} (h : f * aa (dd n) = g * aa (dd n)) : f = g :=
  mul_right_cancel₀ (hA n).1 h

section
variable {R B : Type} [CommRing R] {D : Dat R B} {k : R →+* IntLaurentPolynomialRing n} {lam : B ≃ OneBlockDominantWeight n}

theorem kb (hs : IsSch D k (fun _ => 0) lam) (ρ : B) :
    k (D.b ρ) * aa (dd n) = aa ((lam ρ).1 + dd n) := hs.2.2.2 ρ

theorem symm_b (hA : AlternantBasicProperties) (hs : IsSch D k (fun _ => 0) lam) (ρ : B) : Symm (k (D.b ρ)) := by
  intro s
  have e := congrArg (act s) (kb hs ρ)
  rw [map_mul, ((hA n).2.2.1 s (dd n)).1, ((hA n).2.2.1 s ((lam ρ).1 + dd n)).1, ← kb hs ρ] at e
  apply cancel hA
  rcases Int.units_eq_one_or s.sign with h | h
  · simpa [h] using e
  · simpa [h] using e

theorem symm_k (hA : AlternantBasicProperties) (hs : IsSch D k (fun _ => 0) lam) (y : R) : Symm (k y) := by
  have := D.b.mem_span y
  induction this using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ρ, rfl⟩ := hx
    exact symm_b hA hs ρ
  | zero => intro s; simp
  | add x y _ _ hx hy => intro s; simp [hx s, hy s]
  | smul a x _ hx => intro s; simp [hx s]

theorem surj (hA : AlternantBasicProperties) (hs : IsSch D k (fun _ => 0) lam) {f : IntLaurentPolynomialRing n} (hf : Symm f) : ∃ y, k y = f := by
  let g : R →+ IntLaurentPolynomialRing n := (AddMonoidHom.mulRight (aa (dd n))).comp k.toAddMonoidHom
  have hl : ∀ l : OneBlockDominantWeight n, aa (l.1 + dd n) ∈ g.range := fun l => ⟨D.b (lam.symm l), by
    show k _ * _ = _
    rw [kb hs]
    simp⟩
  have hμ : ∀ μ : W n, aa μ ∈ g.range := by
    intro μ
    rcases (hA n).2.2.2.2.1 μ with h | ⟨l, _, h | h⟩
    · rw [h]; exact zero_mem _
    · rw [h]; exact hl l
    · rw [h]; exact neg_mem (hl l)
  have h4 := (hA n).2.2.2.1 f (dd n) hf
  have : f * aa (dd n) ∈ g.range := by
    rw [h4, Finsupp.sum]
    exact sum_mem fun w _ => zsmul_mem (hμ _) _
  obtain ⟨y, hy⟩ := this
  exact ⟨y, cancel hA hy⟩

theorem lam_o (hA : AlternantBasicProperties) (hs : IsSch D k (fun _ => 0) lam) : (lam D.o).1 = 0 := by
  have h := kb hs D.o
  rw [D.bo, map_one, one_mul] at h
  have : lam D.o = dm0 n := eq_of_alternant_add_dd_eq hA (by rw [← h]; simp [dm0])
  rw [this]; rfl

theorem e_r (hA : AlternantBasicProperties) (hs : IsSch D k (fun _ => 0) lam) (r : ℕ) (hr : r ≤ n) :
    ∃ ρ, k (D.b ρ) = es n r ∧ (lam ρ).1 = fun i => if i.val < r then 1 else 0 := by
  refine ⟨lam.symm ⟨_, dom_e r⟩, cancel hA ?_, by simp⟩
  rw [kb hs, (hA n).2.2.2.2.2.2.2.2.2 r hr]
  simp

theorem esymm_top_eq_monomial : es n n = laurentMonomial₃ (∑ i, er i) := by
  have : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  simp [es, this]

theorem bar_esymm_top_mul_self : bar (es n n) * es n n = 1 := by
  rw [esymm_top_eq_monomial, bar_laurentMonomial, laurentMonomial_neg_mul]

theorem bar_case (hA : AlternantBasicProperties) (hs : IsSch D k (fun _ => 0) lam) : ∃ ρ, k (D.b ρ) = bar (es n n) := by
  obtain ⟨u, hu⟩ : ∃ u : W n, u = -∑ i, er i := ⟨_, rfl⟩
  have hc : ∀ i, u i = -1 := by
    intro i
    simp [hu, er, Finset.sum_apply, Pi.single_apply]
  have hdom : Dom (fun _ : Fin n => (0 : ℕ)) u := fun i j _ _ => by rw [hc, hc]
  have hsym : Symm (laurentMonomial₃ u) := fun s => by
    rw [act_laurentMonomial]
    congr 1
    funext i
    show u (s.symm i) = u i
    rw [hc, hc]
  refine ⟨lam.symm ⟨u, hdom⟩, cancel hA ?_⟩
  rw [kb hs, esymm_top_eq_monomial, bar_laurentMonomial, ← hu]
  have h4 := (hA n).2.2.2.1 (laurentMonomial₃ u) (dd n) hsym
  have hco : (laurentMonomial₃ u).coeff = Finsupp.single u 1 := by
    ext v
    simp [coeff_laurentMonomial, Finsupp.single_apply]
  rw [h4, hco, Finsupp.sum_single_index (by simp), one_smul, add_comm]
  simp

theorem closure_elementarySymmetric_eq_top (hA : AlternantBasicProperties) (hG : SymmetricLaurentGeneratedByEsymm) (hs : IsSch D k (fun _ => 0) lam) :
    Subring.closure ({y | ∃ r, r ≤ n ∧ k y = es n r} ∪ {y | k y = bar (es n n)}) = ⊤ := by
  have hle : Subring.closure ({g | ∃ r, r ≤ n ∧ g = es n r} ∪ {bar (es n n)}) ≤
      (Subring.closure ({y | ∃ r, r ≤ n ∧ k y = es n r} ∪ {y | k y = bar (es n n)})).map k := by
    rw [Subring.closure_le]
    rintro g (⟨r, hr, rfl⟩ | h)
    · obtain ⟨ρ, h, _⟩ := e_r hA hs r hr
      exact ⟨D.b ρ, Subring.subset_closure (Or.inl ⟨r, hr, h⟩), h⟩
    · rw [Set.mem_singleton_iff] at h
      subst h
      obtain ⟨ρ, h⟩ := bar_case hA hs
      exact ⟨D.b ρ, Subring.subset_closure (Or.inr h), h⟩
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨y', hy', h⟩ := hle (hG n (k y) (symm_k hA hs y))
  rwa [← hs.1 h]

theorem chi (hA : AlternantBasicProperties) (hG : SymmetricLaurentGeneratedByEsymm) (hs : IsSch D k (fun _ => 0) lam) (χ χ' : R →+* ℂ)
    (h : ∀ y r, r ≤ n → k y = es n r → χ y = χ' y) : χ = χ' := by
  have hle : Subring.closure ({y | ∃ r, r ≤ n ∧ k y = es n r} ∪ {y | k y = bar (es n n)}) ≤
      χ.eqLocus χ' := by
    rw [Subring.closure_le]
    rintro y (⟨r, hr, hy⟩ | hy)
    · exact h y r hr hy
    · obtain ⟨ρ, h0, _⟩ := e_r hA hs n le_rfl
      have h1 : y * D.b ρ = 1 := hs.1 (by rw [map_mul, map_one, h0, show k y = _ from hy, bar_esymm_top_mul_self])
      have h2 : χ y * χ (D.b ρ) = 1 := by rw [← map_mul, h1, map_one]
      have h3 : χ' y * χ' (D.b ρ) = 1 := by rw [← map_mul, h1, map_one]
      have h4 := h _ n le_rfl h0
      rw [← h4] at h3
      have h5 : χ (D.b ρ) ≠ 0 := right_ne_zero_of_mul_eq_one h2
      exact mul_right_cancel₀ h5 (h2.trans h3.symm)
  rw [closure_elementarySymmetric_eq_top hA hG hs] at hle
  ext1 y
  exact hle (Subring.mem_top y)
end

def IsHomogeneousLaurent (d : ℤ) (f : IntLaurentPolynomialRing n) : Prop := ∀ w, f.coeff w ≠ 0 → ∑ i, w i = d

theorem cz (c : ℤ) (w v : W n) : (c • laurentMonomial₃ w).coeff v = c * (if w = v then 1 else 0) := by
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_laurentMonomial]
  rfl

theorem isHomogeneousLaurent_alternant (μ : W n) : IsHomogeneousLaurent (∑ i, μ i) (aa μ) := by
  refine Finset.sum_induction _ (IsHomogeneousLaurent (∑ i, μ i)) ?_ ?_ ?_
  · intro a b ha hb w hw
    by_cases h : a.coeff w = 0
    · refine hb w fun h' => hw ?_
      simp [h, h']
    · exact ha w h
  · intro w hw
    simp at hw
  · intro s _ w hw
    rw [cz] at hw
    split_ifs at hw with h
    · rw [← h]
      exact Equiv.sum_comp s.symm μ
    · simp at hw

theorem hom_part {A : IntLaurentPolynomialRing n} {a : ℤ} (hAa : IsHomogeneousLaurent a A) (f : IntLaurentPolynomialRing n) (e : ℤ) :
    ∃ g : IntLaurentPolynomialRing n, (∀ v, g.coeff v = if ∑ i, v i = e then f.coeff v else 0) ∧
      ∀ v, (g * A).coeff v = if ∑ i, v i = e + a then (f * A).coeff v else 0 := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => exact ⟨0, by simp, by simp⟩
  | hadd f g hf hg =>
    obtain ⟨p, hp, hp'⟩ := hf
    obtain ⟨q, hq, hq'⟩ := hg
    refine ⟨p + q, fun v => ?_, fun v => ?_⟩
    · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
      split_ifs <;> simp
    · rw [add_mul, add_mul]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp', hq']
      split_ifs <;> simp
  | hm w c =>
    have key : ∀ v, (c • laurentMonomial₃ w * A).coeff v = c * A.coeff (v - w) := by
      intro v
      rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_laurentMonomial_mul]
      rfl
    have hz : ∀ v : W n, ∑ i, v i ≠ ∑ i, w i + a → A.coeff (v - w) = 0 := by
      intro v hv
      by_contra h
      apply hv
      have := hAa _ h
      simp only [Pi.sub_apply, Finset.sum_sub_distrib] at this
      omega
    by_cases he : ∑ i, w i = e
    · refine ⟨c • laurentMonomial₃ w, fun v => ?_, fun v => ?_⟩
      · split_ifs with h
        · rfl
        · have : w ≠ v := fun h' => h (by rw [← h', he])
          rw [cz, if_neg this, mul_zero]
      · split_ifs with h
        · rfl
        · rw [key, hz v (by rw [he]; exact h)]
          simp
    · refine ⟨0, fun v => ?_, fun v => ?_⟩
      · split_ifs with h
        · have : w ≠ v := fun h' => he (by rw [h', h])
          rw [cz, if_neg this, mul_zero]
          simp
        · simp
      · split_ifs with h
        · rw [key, hz v (fun h' => he (by omega))]
          simp
        · simp

section
variable {R B : Type} [CommRing R] {D : Dat R B} {k : R →+* IntLaurentPolynomialRing n} {lam : B ≃ OneBlockDominantWeight n}

theorem deg (hA : AlternantBasicProperties) (hs : IsSch D k (fun _ => 0) lam) (ρ : B) (w : W n)
    (hw : (k (D.b ρ)).coeff w ≠ 0) : ∑ i, w i = ∑ i, (lam ρ).1 i := by
  obtain ⟨g, hg, hg'⟩ := hom_part (isHomogeneousLaurent_alternant (dd n)) (k (D.b ρ)) (∑ i, w i)
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hg w
    simp at this
    exact hw this.symm
  obtain ⟨v, hv⟩ := exists_coeff_ne (mul_ne_zero hg0 (hA n).1)
  rw [hg' v] at hv
  split_ifs at hv with h
  · rw [kb hs] at hv
    have := isHomogeneousLaurent_alternant _ v hv
    simp only [Pi.add_apply, Finset.sum_add_distrib] at this
    omega
  · exact absurd rfl hv

theorem eq_monomial_of_mass_lt_two {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) (h0 : f ≠ 0) (hm : mass f < 2) : ∃ w, f = laurentMonomial₃ w := by
  obtain ⟨w, hw⟩ := exists_coeff_ne h0
  have h1 := h w
  have h2 := coeff_le_mass h w
  have h3 : f.coeff w = 1 := by omega
  refine ⟨w, ?_⟩
  by_contra hne
  have hN : HasNonnegCoeffs (f - laurentMonomial₃ w) := fun v => by
    by_cases hv : w = v
    · subst hv
      simp [h3]
    · simpa [coeff_laurentMonomial, hv] using h v
  have h4 := mass_pos hN (sub_ne_zero.2 hne)
  have h5 : mass (f - laurentMonomial₃ w) + mass (laurentMonomial₃ w) = mass f := by rw [← mass_add, sub_add_cancel]
  rw [mass_monomial₂] at h5
  omega

theorem two_le_mass_of_ne_zero (hA : AlternantBasicProperties) (hs : IsSch D k (fun _ => 0) lam) (ρ : B) (h1 : (lam ρ).1 ≠ 0)
    (h2 : ∑ i, (lam ρ).1 i = 0) : 2 ≤ mass (k (D.b ρ)) := by
  by_contra hlt
  obtain ⟨hN, h0⟩ := hs.2.1.1 ρ
  obtain ⟨w, hw⟩ := eq_monomial_of_mass_lt_two hN h0 (by omega)
  have hc : ∀ i j, w i = w j := by
    intro i j
    have h3 := symm_k hA hs (D.b ρ) (swap i j)
    rw [hw, act_laurentMonomial] at h3
    have h4 : w ((swap i j).symm j) = w j := congrFun (laurentMonomial_injective h3) j
    simpa using h4
  have hs0 : ∑ i, w i = 0 := by
    rw [deg hA hs ρ w (by rw [hw]; simp), h2]
  have w0 : w = 0 := by
    funext i
    have h3 : ∑ j, w j = n * w i := by
      rw [Finset.sum_congr rfl fun j _ => hc j i]
      simp
    have hn : (n : ℤ) ≠ 0 := by
      have := i.pos
      omega
    rw [hs0] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_left hn
  have h3 := kb hs ρ
  have hz1 : laurentMonomial₃ (0 : W n) = 1 := by simp
  rw [hw, w0, hz1, one_mul] at h3
  have h4 : lam ρ = dm0 n := eq_of_alternant_add_dd_eq hA (by rw [← h3]; simp [dm0])
  exact h1 (by rw [h4]; rfl)

theorem integ (hA : AlternantBasicProperties) (hs : IsSch D k (fun _ => 0) lam) (ρ : B) :
    ∫ t, ev t (k (D.b ρ)) * (‖ev t (aa (dd n))‖ ^ 2 : ℝ) ∂dz n =
      if (lam ρ).1 = 0 then (n.factorial : ℂ) else 0 := by
  have h1 : ∀ t : T n, ev t (k (D.b ρ)) * ((‖ev t (aa (dd n))‖ ^ 2 : ℝ) : ℂ) =
      ev t (aa ((lam ρ).1 + dd n) * bar (aa ((dm0 n).1 + dd n))) := by
    intro t
    have : (dm0 n).1 + dd n = dd n := zero_add _
    rw [this, ← kb hs, map_mul, map_mul, ev_bar, mul_assoc, Complex.mul_conj']
    push_cast
    rfl
  simp_rw [h1]
  rw [integral_ev, (hA n).2.2.2.2.2.2.1 (lam ρ) (dm0 n)]
  by_cases h : (lam ρ).1 = 0
  · have : lam ρ = dm0 n := Subtype.ext h
    simp [this, dm0]
  · have : lam ρ ≠ dm0 n := fun h' => h (by rw [h']; rfl)
    simp [this, h]
end
end SchurDominantMass
end SchurFunctorLifts
end
end
section
open Equiv
noncomputable section
namespace SchurFunctorLifts

theorem schFof : SchurPropertiesReduction := by
  intro hA hG n R B _ D _ k lam hs
  exact ⟨SchurDominantMass.symm_k hA hs, fun _ hf => SchurDominantMass.surj hA hs hf, SchurDominantMass.lam_o hA hs,
    SchurDominantMass.e_r hA hs, SchurDominantMass.bar_case hA hs, SchurDominantMass.closure_elementarySymmetric_eq_top hA hG hs, SchurDominantMass.chi hA hG hs,
    SchurDominantMass.deg hA hs, SchurDominantMass.two_le_mass_of_ne_zero hA hs, SchurDominantMass.integ hA hs⟩

end SchurFunctorLifts
end
end
