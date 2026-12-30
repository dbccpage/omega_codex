import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.ConverseHypotheses

noncomputable section

namespace FormsAsCovers.Close.Converse

open Complex Filter Topology MeasureTheory ComplexConjugate Automorphic Conductor AutomorphicGLn.Input GaussianFoundations.Zeros.LFun
open Module (finrank)

variable {k G : Type} [Field k] [NumberField k] [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Weil k G) {d e p j : ℕ} {f χ : G → ℂ}

def term (f : G → ℂ) (p j : ℕ) : ℂ := W.terms f (j * Real.log p)

def seq (f : G → ℂ) (n : AutomorphicGLn.Statement.Power k) : ℂ := f (W.Fr n.1 ^ (n.2 : ℕ))

theorem eventually_below {P : Place k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ p in atTop, ∀ v, AutomorphicGLn.Statement.below v = p → P v :=
  ((eventually_all_finite h).2 fun v _ => eventually_ne_atTop (AutomorphicGLn.Statement.below v)).mono fun _ h v e => not_not.1 fun b => h v b e.symm

theorem agree {M} (h : IsChar d f) (e : ∀ᶠ v in cofinite, ∀ j, seq W f (v, j) = M (v, j)) : Agree (term W f) (AutomorphicGLn.induced M) := by
  filter_upwards [W.large h, eventually_below e] with p eq large hp j pos
  refine mul_left_cancel₀ (ofReal_ne_zero.2 (Real.log_pos (Nat.one_lt_cast.2 hp.one_lt)).ne') ?_
  rw [term, ← Real.log_pow, ← Nat.cast_pow, LGroup.terms, eq hp j pos, Local.localSum_eq, Local.powerSum_eq, AutomorphicGLn.induced,
    finsum_cond_eq_sum_of_cond_iff (t := GaussianFoundations.HeckeCharacters₂.powers k (p ^ j)) _ fun _ => by exact GaussianFoundations.HeckeCharacters₂.mem_powers.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n m => ?_
  rw [← large n.1 ((size_eq_iff hp).1 (GaussianFoundations.HeckeCharacters₂.mem_powers.1 m)).1 n.2, Nat.cast_pow, Real.log_pow, seq]
  push_cast; ring

theorem exists_fits (h : IsChar d f) :
    ∃ (m : ℕ) (x : ℝ), Fits (term W f) (-m) x ∧ (0 ∉ W.poles f → m = 0) ∧ |x - W.conductor f 10| ≤ d * finrank ℚ k := by
  obtain ⟨Λ, c⟩ := W.completed h
  obtain ⟨ε, one, symm⟩ := c.symm
  obtain ⟨entire, two, δ, symm'⟩ := Local.poles_mem (W.poles f)
  set P := fun s : ℂ => ((W.poles f).map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod
  have root {s} (z : P s = 0) : ∃ τ ∈ W.poles f, s.im = τ ∧ s.re ≤ 1 := by
    obtain ⟨τ, m, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 z)
    exact ⟨τ, m, by obtain e | e := mul_eq_zero.1 e <;> simp [Complex.ext_iff, sub_eq_zero] at e <;> simp [e]⟩
  have b := W.norm_terms_le h.norm_le
  have D (s : ℂ) (l : 2 < s.re) : logDeriv (Λ / P) s = arch k1 (W.terms f) s - LSeries (LSeries.logMul (logCoeff (W.terms f))) s + W.scale f := by
    have e (s : ℂ) (l : 1 < s.re) : (Λ / P) s = exp (LSeries (logCoeff (W.terms f)) s + arch k0 (W.terms f) s + W.scale f * s) :=
      div_eq_of_eq_mul (fun z => (root z).elim fun _ h => l.not_ge h.2.2) ((c.eq s l).trans (mul_comm ..))
    replace l := one_lt_two.trans l
    rw [logDeriv_apply, ((((LSeries_hasDerivAt (abscissa_lt b l)).fun_add (hasDerivAt_archimedean_k0 (measurable_terms W h) b (by linarith))).fun_add
      ((hasDerivAt_id' s).const_mul _)).cexp.congr_of_eventuallyEq (eventually_of_mem ((isOpen_re 1).mem_nhds l) e)).deriv, e s l]
    field_simp; ring
  have mer : Meromorphic (Λ / P) := fun s => (c.entire.analyticAt s).meromorphicAt.div (entire.analyticAt s).meromorphicAt
  have ne : δ ≠ 0 := left_ne_zero_of_mul (symm' 2 ▸ two)
  have fits := Expands.fits (t := term W f) ⟨skew_logDeriv (ε := ε / δ) mer (div_ne_zero (norm_ne_zero_iff.1 (by simp [one])) ne) <|
    .of_forall fun s => by simp only [Pi.div_apply, symm s, symm' s, map_div₀]; ring, _, _, _, _, _, c.measurable, b, b, fun _ _ _ _ => rfl, D⟩ mer
  obtain ⟨m, o⟩ := ENat.ne_top_iff_exists.1 <| AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 2) (y := 1) (fun s _ => entire.analyticAt s)
    isPreconnected_univ trivial trivial (by simp [analyticOrderAt_eq_zero.2 (.inr two)])
  rw [meromorphicOrderAt_div (c.entire.analyticAt 1).meromorphicAt (entire.analyticAt 1).meromorphicAt, (c.entire.analyticAt 1).meromorphicOrderAt_eq,
    (entire.analyticAt 1).meromorphicOrderAt_eq, ← o, analyticOrderAt_eq_zero.2 (.inr (mt (c.riemann 1) (by norm_num)))] at fits
  refine ⟨m, _, by simpa using fits, fun n => mod_cast o.trans (analyticOrderAt_eq_zero.2 (.inr fun z => n (by simpa using root z))), ?_⟩
  have := abs_le.1 ((abs_re_le_norm _).trans (Curve.norm_primes_le (s := 10) b (by norm_num)))
  rw [D 10 (by norm_num), LGroup.conductor, abs_le]
  norm_num at this ⊢
  constructor <;> linarith

theorem exists_scale_le (h : IsChar d f) (pos : 0 < e) (B : ℝ) :
    ∃ C, ∀ {χ}, IsChar e χ → B ≤ W.conductor (χ * star χ) 10 → |W.scale (f * χ)| ≤ (d + 1) * |W.conductor χ 10| + C := by
  obtain ⟨M, max⟩ := W.maximum
  obtain ⟨K, eq⟩ : ∃ K : _ → ℝ, ∀ g, W.conductor g (10 : ℝ) = K g := ⟨_, fun _ => rfl⟩
  have key (r : ℝ) : ∃ C, ∀ {χ}, IsChar e χ → B ≤ K (χ * star χ) → r * K (f * χ) - (r * d + 1) * K χ ≤ C := by
    let c : Fin 3 → ℝ := ![r * e, 1, -(r * d + 1) * e]
    obtain ⟨A, a⟩ := exists_eq' (a' := M * (∑ i, |c i| * (![d, e, 1] i : ℕ)) ^ 2 / 10)
    refine ⟨(A - B - e ^ 2 * (r ^ 2 * K (f * star f) + (r * d + 1) ^ 2 * K 1 - 2 * r * (r * d + 1) * K f)) / (2 * e), fun {χ} k le => ?_⟩
    have := max (Fin 3) ![d, e, 1] ![star f, χ, 1] c (by simp [Fin.forall_fin_succ, h.star, k, isChar_one]) (by simp [Fin.sum_univ_three, c]; ring) 10
      (by norm_num)
    have s {d χ} (k : IsChar d χ) : K (star χ) = K χ := by simp only [← eq, conductor_star W k]
    unfold LGroup.conductor LGroup.terms at eq
    simp only [eq, a] at this
    simp [Fin.sum_univ_three, c, s h, s k, mul_comm _ f, show K (star f * star χ) = K (f * χ) by rw [← star_mul', s (h.mul k)]] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨A, a⟩ := key 1
  obtain ⟨C, c⟩ := key (-1)
  refine ⟨A ⊔ C + 36 * (d * e * finrank ℚ k) * Real.log 10, fun {χ} k le => ?_⟩
  have v := abs_le.1 (abs_conductor_sub W (h.mul k) (s := 10) (R := 10) (by norm_num) (by norm_num) (by simp))
  simp only [ofReal_ofNat] at eq
  simp only [eq, Nat.cast_mul, abs_le] at le v ⊢
  constructor <;> nlinarith [a k le, c k le, le_max_left A C, le_max_right A C, le_abs_self (K χ), neg_le_abs (K χ), d.cast_nonneg (α := ℝ)]

variable [OpensMeasurableSpace G]

theorem integrable (h : IsChar d f) (ξ) : Integrable f (W.μ ξ) :=
  have : IsFiniteMeasure (W.μ ξ) := ⟨(W.mass ξ).trans_lt (by simp)⟩
  .of_bound h.continuous.aestronglyMeasurable _ (.of_forall h.norm_le)

theorem term_sub (h : IsChar d f) (c : IsChar e χ) : term W (f - χ) = term W f - term W χ :=
  funext₂ fun _ _ => integral_sub (integrable W h _) (integrable W c _)

theorem term_relation {ι : Type} [Fintype ι] {u : ι → G → ℂ} {d : ι → ℕ} (h : ∀ a, IsChar (d a) (u a)) (char : IsChar e χ) (c : ι → ℂ)
    (z : ∑ a, ∑ b, c a * conj (c b) * term W (u a * star (u b)) p j = 0) : ∑ a, c a * term W (u a * χ) p j = 0 := by
  simp only [term, LGroup.terms, ← integral_const_mul, ← Fintype.sum_prod_type'] at z ⊢
  have i (x : ι × ι) := (integrable W ((h x.1).mul (h x.2).star) (j * Real.log p)).const_mul (c x.1 * conj (c x.2))
  have sq g : ∑ x : ι × ι, c x.1 * conj (c x.2) * (u x.1 * star (u x.2)) g = normSq (∑ a, c a * u a g) := by
    rw [← mul_conj, map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    congr! 2; simp; ring
  have int := (integrable_finsetSum .univ fun x _ => i x).re
  rw [← integral_finsetSum _ fun x _ => i x] at z
  simp only [sq, integral_complex_ofReal, ofReal_eq_zero, RCLike.re_to_complex, ofReal_re] at z int
  rw [← integral_finsetSum _ fun a _ => (integrable W ((h a).mul char) _).const_mul _]
  refine integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg (fun _ => normSq_nonneg _) int).1 z).mono fun g e => ?_)
  simp [← mul_assoc, ← Finset.sum_mul, normSq_eq_zero.1 e]

theorem not_isChar_sub_two {x} (h : IsChar d f) (simple : Fits (term W f) (-1) x) : ¬IsChar e (f - 2) := fun c => by
  obtain ⟨m, y, one, -⟩ := exists_fits W isChar_one
  have dvd d : ∀ {f n x}, IsChar d f → Fits (term W f) n x → (m : ℤ) ∣ n := by
    induction d with intro f n x h a
    | zero =>
      have e : f - f = f := by ext g; simpa [eq_comm] using h.norm_le g
      exact ⟨0, (a.unique (a.sub a) (by rw [← term_sub W h h, e]; simp [Agree])).1.trans (by simp)⟩
    | succ d ih =>
      obtain ⟨r, _, b, pole, -⟩ := exists_fits W h
      by_cases z : 0 ∈ W.poles f
      · simpa using ih (f := f - 1) (n := n - -m) (by simpa using! W.pole h z) (term_sub W h isChar_one ▸ a.sub one)
      · simp [(a.unique b (by simp [Agree])).1, pole z]
  obtain rfl : m = 1 := by simpa [Int.natCast_dvd] using dvd d h simple
  obtain ⟨r, _, b, -⟩ := exists_fits W c
  rw [← one_add_one_eq_two, ← sub_sub, term_sub W ((c.add isChar_one).of_eq rfl fun g => by simp; ring) isChar_one, term_sub W h isChar_one] at b
  have := (b.unique ((simple.sub one).sub one) (by simp [Agree])).1
  omega

end FormsAsCovers.Close.Converse
