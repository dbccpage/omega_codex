import Mathlib

/-!
# Level claims that need Mathlib

AuthorityEffect: None.

Proved here, for the claims in `../levels`: CODA-05 (attained weighted l1 quotient values
and the three grades), CODA-06 (a matching dual bound certifies an optimum), the three
rows of the Level 04 table, CODA-09 (finitely many point samples do not determine the
integral of a continuous function), CODA-10 (left and right sums for `x` on `[0,10]`,
the trapezoid rule on affine functions) and the integral `1/84` used in Level 07.

Terms: real coefficients, finitely many coordinates, strictly positive weights for the
quotient values. Attainment at a rational point for rational data is not proved here.
No general optimizer is given.
-/

set_option autoImplicit false

namespace AnomalonV000.LevelClaimsMathlib

open Finset intervalIntegral

variable {ι : Type*} [Fintype ι]

def wnorm (w v : ι → ℝ) : ℝ := ∑ i, w i * |v i|

/-- The quotient value: infimum of the weighted norm over the affine set `x + M`. -/
noncomputable def qval (w : ι → ℝ) (M : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  sInf ((fun m => wnorm w (x + m)) '' (M : Set (ι → ℝ)))

lemma wnorm_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) : 0 ≤ wnorm w v :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)

theorem exists_minimizer {w : ι → ℝ} (hw : ∀ i, 0 < w i) (M : Submodule ℝ (ι → ℝ))
    (x : ι → ℝ) : ∃ m ∈ M, ∀ m' ∈ M, wnorm w (x + m) ≤ wnorm w (x + m') := by
  have hcont : Continuous fun m : ι → ℝ => wnorm w (x + m) := by
    unfold wnorm
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (continuous_const.add (continuous_apply i)).abs
  set S : Set (ι → ℝ) := (M : Set (ι → ℝ)) ∩ {m | wnorm w (x + m) ≤ wnorm w x} with hS
  have hclosed : IsClosed S :=
    (Submodule.closed_of_finiteDimensional M).inter (isClosed_le hcont continuous_const)
  have hbox : S ⊆ Set.pi Set.univ fun i =>
      Set.Icc (-(|x i| + wnorm w x / w i)) (|x i| + wnorm w x / w i) := by
    intro m hm i _
    have hone : w i * |x i + m i| ≤ wnorm w (x + m) :=
      single_le_sum (f := fun j => w j * |(x + m) j|)
        (fun j _ => mul_nonneg (hw j).le (abs_nonneg _)) (mem_univ i)
    have h1 : |x i + m i| ≤ wnorm w x / w i := by
      rw [le_div_iff₀ (hw i), mul_comm]
      exact hone.trans hm.2
    have h2 : |m i| ≤ |x i| + wnorm w x / w i := by
      have := abs_sub (x i + m i) (x i)
      rw [add_sub_cancel_left] at this
      linarith
    exact abs_le.mp h2
  have hcompact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hbox
  have hne : S.Nonempty := ⟨0, M.zero_mem, by simp⟩
  obtain ⟨m, hm, hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  refine ⟨m, hm.1, fun m' hm' => ?_⟩
  by_cases h : wnorm w (x + m') ≤ wnorm w x
  · exact hmin ⟨hm', h⟩
  · exact hm.2.trans (le_of_not_ge h)

lemma qval_eq_of_minimizer {w : ι → ℝ} {M : Submodule ℝ (ι → ℝ)} {x m : ι → ℝ}
    (hm : m ∈ M) (hmin : ∀ m' ∈ M, wnorm w (x + m) ≤ wnorm w (x + m')) :
    qval w M x = wnorm w (x + m) := by
  refine IsLeast.csInf_eq ⟨⟨m, hm, rfl⟩, ?_⟩
  rintro _ ⟨m', hm', rfl⟩
  exact hmin m' hm'

theorem qval_attained {w : ι → ℝ} (hw : ∀ i, 0 < w i) (M : Submodule ℝ (ι → ℝ))
    (x : ι → ℝ) : ∃ m ∈ M, wnorm w (x + m) = qval w M x := by
  obtain ⟨m, hm, hmin⟩ := exists_minimizer hw M x
  exact ⟨m, hm, (qval_eq_of_minimizer hm hmin).symm⟩

theorem qval_nonneg {w : ι → ℝ} (hw : ∀ i, 0 < w i) (M : Submodule ℝ (ι → ℝ))
    (x : ι → ℝ) : 0 ≤ qval w M x := by
  obtain ⟨m, _, h⟩ := qval_attained hw M x
  exact h ▸ wnorm_nonneg (fun i => (hw i).le) _

theorem qval_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) (M : Submodule ℝ (ι → ℝ))
    (x : ι → ℝ) : qval w M x = 0 ↔ x ∈ M := by
  constructor
  · intro h
    obtain ⟨m, hm, h'⟩ := qval_attained hw M x
    rw [h] at h'
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hw i).le (abs_nonneg ((x + m) i)))).mp h'
    have hxm : x + m = 0 := by
      funext i
      have := hz i (mem_univ i)
      rcases mul_eq_zero.mp this with k | k
      · exact absurd k (hw i).ne'
      · simpa using k
    rw [eq_neg_of_add_eq_zero_left hxm]
    exact M.neg_mem hm
  · intro h
    have hz : wnorm w (x + -x) = 0 := by simp [wnorm]
    rw [qval_eq_of_minimizer (w := w) (M.neg_mem h) (fun m' _ => by
      rw [hz]; exact wnorm_nonneg (fun i => (hw i).le) _), hz]

/-- The value depends only on the class of `x` modulo `M`. -/
theorem qval_add_mem (w : ι → ℝ) (M : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) {n : ι → ℝ}
    (hn : n ∈ M) : qval w M (x + n) = qval w M x := by
  unfold qval
  congr 1
  ext r
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨n + m, M.add_mem hn hm, by simp [add_assoc]⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m - n, M.sub_mem hm hn, by simp [add_assoc]⟩

section Packet

variable {κ0 κ1 κ2 κu : Type*} [Fintype κ1] [Fintype κ2]
variable (d0 : (κ0 → ℝ) →ₗ[ℝ] (κ1 → ℝ)) (d1 : (κ1 → ℝ) →ₗ[ℝ] (κ2 → ℝ))
  (a2 : (κu → ℝ) →ₗ[ℝ] (κ2 → ℝ)) {w1 : κ1 → ℝ} {w2 : κ2 → ℝ}

/-- CODA-05: exactly one of the three grades applies. The three conditions exclude one
another by their signs; this says one of them holds. -/
theorem trichotomy (hd : d1.comp d0 = 0) (h1 : ∀ i, 0 < w1 i) (h2 : ∀ i, 0 < w2 i)
    (x : κ1 → ℝ) :
    let Φ := qval w1 (LinearMap.range d0) x
    let Γ := qval w2 (LinearMap.range a2) (d1 x)
    (Φ = 0 ∧ Γ = 0) ∨ (0 < Φ ∧ Γ = 0) ∨ (0 < Φ ∧ 0 < Γ) := by
  intro Φ Γ
  have hΦ : 0 ≤ Φ := qval_nonneg h1 _ _
  have hΓ : 0 ≤ Γ := qval_nonneg h2 _ _
  rcases hΦ.lt_or_eq with p | p
  · rcases hΓ.lt_or_eq with g | g
    · exact Or.inr (Or.inr ⟨p, g⟩)
    · exact Or.inr (Or.inl ⟨p, g.symm⟩)
  · refine Or.inl ⟨p.symm, ?_⟩
    obtain ⟨f, hf⟩ := (qval_eq_zero_iff h1 _ x).mp p.symm
    have : d1 x = 0 := by
      rw [← hf]; exact LinearMap.congr_fun hd f
    exact (qval_eq_zero_iff h2 _ _).mpr (this ▸ Submodule.zero_mem _)

/-- Both values depend only on the class of `x` modulo the image of `d0`. -/
theorem values_class_invariant (hd : d1.comp d0 = 0) (x : κ1 → ℝ) (f : κ0 → ℝ) :
    qval w1 (LinearMap.range d0) (x + d0 f) = qval w1 (LinearMap.range d0) x ∧
      qval w2 (LinearMap.range a2) (d1 (x + d0 f)) = qval w2 (LinearMap.range a2) (d1 x) := by
  refine ⟨qval_add_mem _ _ _ ⟨f, rfl⟩, ?_⟩
  have : d1 (d0 f) = 0 := LinearMap.congr_fun hd f
  rw [map_add, this, add_zero]

/-- CODA-06: an annihilating, weight-bounded covector that attains the value of a repair
certifies that repair. -/
theorem matching_dual_bound (x : κ1 → ℝ) (f : κ0 → ℝ) (y : κ1 → ℝ)
    (ann : ∀ g, ∑ i, y i * d0 g i = 0) (bound : ∀ i, |y i| ≤ w1 i)
    (match_ : ∑ i, y i * x i = wnorm w1 (x + d0 f)) :
    (∀ g, wnorm w1 (x + d0 f) ≤ wnorm w1 (x + d0 g)) ∧
      qval w1 (LinearMap.range d0) x = wnorm w1 (x + d0 f) := by
  have low : ∀ g, wnorm w1 (x + d0 f) ≤ wnorm w1 (x + d0 g) := by
    intro g
    have e : ∑ i, y i * (x + d0 g) i = ∑ i, y i * x i := by
      simp [mul_add, sum_add_distrib, ann g]
    rw [← match_, ← e]
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bound i) (abs_nonneg _)
  refine ⟨low, qval_eq_of_minimizer ⟨f, rfl⟩ ?_⟩
  rintro _ ⟨g, rfl⟩
  exact low g

end Packet

/-! ## The Level 04 packet: `d0 t = (t,0,0)`, `d1 v = v 2`, `a2 = 0`, unit weights -/

def exD0 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun t := ![t 0, 0, 0]
  map_add' s t := by ext i; fin_cases i <;> simp
  map_smul' c t := by ext i; fin_cases i <;> simp

def exD1 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun v := ![v 2]
  map_add' s t := by ext i; fin_cases i; simp
  map_smul' c t := by ext i; fin_cases i; simp

theorem ex_complex : exD1.comp exD0 = 0 := by
  ext t i; fin_cases i; simp [exD0, exD1]

lemma abs_sign_le (r : ℝ) : |((SignType.sign r : SignType) : ℝ)| ≤ 1 := by
  rcases lt_trichotomy r 0 with h | h | h <;> simp [h]

theorem ex_values (a b c : ℝ) :
    qval (fun _ => 1) (LinearMap.range exD0) ![a, b, c] = |b| + |c| ∧
      qval (fun _ => 1) (LinearMap.range (0 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)))
        (exD1 ![a, b, c]) = |c| := by
  constructor
  · have hr : wnorm (fun _ => 1) (![a, b, c] + exD0 ![-a]) = |b| + |c| := by
      simp [wnorm, exD0, Fin.sum_univ_three]
    rw [← hr]
    refine (matching_dual_bound exD0 _ _
      ![0, ((SignType.sign b : SignType) : ℝ), ((SignType.sign c : SignType) : ℝ)]
      ?_ ?_ ?_).2
    · intro g; simp [exD0, Fin.sum_univ_three]
    · intro i; fin_cases i <;> simp [abs_sign_le]
    · rw [hr]; simp [Fin.sum_univ_three, sign_mul_self]
  · have h0 : wnorm (fun _ : Fin 1 => (1 : ℝ)) (exD1 ![a, b, c] + 0) = |c| := by
      simp [wnorm, exD1]
    rw [← h0]
    refine qval_eq_of_minimizer (Submodule.zero_mem _) ?_
    rintro _ ⟨u, rfl⟩
    simp

theorem level04_rows :
    let Φ := fun x => qval (fun _ => 1) (LinearMap.range exD0) x
    let Γ := fun x => qval (fun _ => 1)
      (LinearMap.range (0 : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))) (exD1 x)
    (Φ ![2, 0, 0] = 0 ∧ Γ ![2, 0, 0] = 0) ∧ (Φ ![2, 3, 0] = 3 ∧ Γ ![2, 3, 0] = 0) ∧
      (Φ ![2, 3, 5] = 8 ∧ Γ ![2, 3, 5] = 5) := by
  intro Φ Γ
  simp only [Φ, Γ, (ex_values _ _ _).1, (ex_values _ _ _).2]
  norm_num

/-! ## CODA-09 -/

theorem sampling_collision {a b : ℝ} (hab : a < b) (s : Finset ℝ) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ x ∈ s, h x = 0) ∧ 0 < ∫ x in a..b, h x := by
  refine ⟨fun x => ∏ i ∈ s, (x - i) ^ 2, ?_, ?_, ?_⟩
  · exact continuous_finsetProd _ fun i _ => (continuous_id.sub continuous_const).pow 2
  · intro x hx
    exact prod_eq_zero hx (by simp)
  · obtain ⟨c, hc, hcs⟩ := (Set.Icc_infinite hab).exists_notMem_finset s
    refine intervalIntegral.integral_pos hab
      (continuous_finsetProd _ fun i _ =>
        (continuous_id.sub continuous_const).pow 2).continuousOn
      (fun x _ => prod_nonneg fun i _ => sq_nonneg _) ⟨c, hc, ?_⟩
    refine prod_pos fun i hi => ?_
    exact pow_two_pos_of_ne_zero (sub_ne_zero.mpr fun e => hcs (e ▸ hi))

/-- No function of the sample values returns the integral of every continuous `f`. -/
theorem no_integral_from_samples {a b : ℝ} (hab : a < b) (s : Finset ℝ) :
    ¬ ∃ R : (s → ℝ) → ℝ, ∀ f : ℝ → ℝ, Continuous f →
      R (fun i => f i) = ∫ x in a..b, f x := by
  rintro ⟨R, hR⟩
  obtain ⟨h, hc, hz, hpos⟩ := sampling_collision hab s
  have h0 := hR (fun _ => 0) continuous_const
  have h1 := hR h hc
  have e : (fun i : s => h i) = fun _ => 0 := funext fun i => hz _ i.2
  rw [e, h0] at h1
  simp at h1
  linarith

/-! ## CODA-10 and the Level 07 numbers -/

lemma sum_range_real (N : ℕ) : ∑ i ∈ range N, (i : ℝ) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem left_right_sums {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ range N, (10 / N : ℝ) * (10 * i / N)) = 50 - 50 / N ∧
      (∑ i ∈ range N, (10 / N : ℝ) * (10 * (i + 1) / N)) = 50 + 50 / N := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have left : (∑ i ∈ range N, (10 / N : ℝ) * (10 * i / N)) = 50 - 50 / N := by
    have e : ∀ i : ℕ, (10 / N : ℝ) * (10 * i / N) = 100 / N ^ 2 * i := fun i => by
      field_simp; ring
    simp only [e]
    rw [← mul_sum, sum_range_real]
    field_simp; ring
  refine ⟨left, ?_⟩
  have e : ∀ i : ℕ, (10 / N : ℝ) * (10 * (i + 1) / N) =
      (10 / N : ℝ) * (10 * i / N) + 100 / N ^ 2 := fun i => by field_simp; ring
  simp only [e]
  rw [sum_add_distrib, left, sum_const, card_range, nsmul_eq_mul]
  field_simp; ring

theorem integral_identity_on_ten : ∫ x in (0 : ℝ)..10, x = 50 := by
  rw [integral_id]; norm_num

/-- One panel of the trapezoid rule is exact for every affine function. -/
theorem trapezoid_affine (m c a b : ℝ) :
    ∫ x in a..b, (m * x + c) = (b - a) / 2 * ((m * a + c) + (m * b + c)) := by
  have h1 : IntervalIntegrable (fun x => m * x) MeasureTheory.volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add h1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

theorem two_samples_determine_affine {p q m c m' c' : ℝ} (hpq : p ≠ q)
    (hp : m * p + c = m' * p + c') (hq : m * q + c = m' * q + c') : m = m' ∧ c = c' := by
  have h : (m - m') * (p - q) = 0 := by linear_combination hp - hq
  rcases mul_eq_zero.mp h with k | k
  · have hm : m = m' := sub_eq_zero.mp k
    exact ⟨hm, by rw [hm] at hp; linarith⟩
  · exact absurd (sub_eq_zero.mp k) hpq

noncomputable def bump (x : ℝ) : ℝ := (x / 10 * (x / 10 - 1 / 2) * (x / 10 - 1)) ^ 2

theorem bump_samples : bump 0 = 0 ∧ bump 5 = 0 ∧ bump 10 = 0 := by norm_num [bump]

theorem bump_integral : ∫ x in (0 : ℝ)..10, bump x = 1 / 84 := by
  have e : bump = fun x => (1 / 1000000) * x ^ 6 - (3 / 100000) * x ^ 5
      + (13 / 40000) * x ^ 4 - (3 / 2000) * x ^ 3 + (1 / 400) * x ^ 2 := by
    funext x; unfold bump; ring
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · simp only [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem perturbed_integral : ∫ x in (0 : ℝ)..10, (x + bump x) = 4201 / 84 := by
  rw [intervalIntegral.integral_add, integral_identity_on_ten, bump_integral]
  · norm_num
  · exact continuous_id.intervalIntegrable _ _
  · exact Continuous.intervalIntegrable (by unfold bump; fun_prop) _ _

end AnomalonV000.LevelClaimsMathlib

#print axioms AnomalonV000.LevelClaimsMathlib.qval_attained
#print axioms AnomalonV000.LevelClaimsMathlib.qval_eq_zero_iff
#print axioms AnomalonV000.LevelClaimsMathlib.qval_add_mem
#print axioms AnomalonV000.LevelClaimsMathlib.trichotomy
#print axioms AnomalonV000.LevelClaimsMathlib.values_class_invariant
#print axioms AnomalonV000.LevelClaimsMathlib.matching_dual_bound
#print axioms AnomalonV000.LevelClaimsMathlib.ex_complex
#print axioms AnomalonV000.LevelClaimsMathlib.level04_rows
#print axioms AnomalonV000.LevelClaimsMathlib.sampling_collision
#print axioms AnomalonV000.LevelClaimsMathlib.no_integral_from_samples
#print axioms AnomalonV000.LevelClaimsMathlib.left_right_sums
#print axioms AnomalonV000.LevelClaimsMathlib.trapezoid_affine
#print axioms AnomalonV000.LevelClaimsMathlib.two_samples_determine_affine
#print axioms AnomalonV000.LevelClaimsMathlib.bump_integral
#print axioms AnomalonV000.LevelClaimsMathlib.perturbed_integral
