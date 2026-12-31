import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingMajorants
open SymplecticTransfer AdelicSymplecticBasics
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG mN)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def mu (g : GG n v) : Fin n → ℤ := (iwasawa_GL g).choose_spec.choose
theorem mu_spec (g : GG n v) : ∃ u, ∃ k ∈ IntegralGLSubgroup v (Fin n), UniT u ∧ g = u * tμ n v (mu g) * k := by
  obtain ⟨k, hk, hu, e⟩ := (iwasawa_GL g).choose_spec.choose_spec
  exact ⟨_, k, hk, hu, e⟩
theorem mu_eq {u k : GG n v} {μ} (hu : UniT u) (hk : k ∈ IntegralGLSubgroup v (Fin n)) : mu (u * tμ n v μ * k) = μ := by
  obtain ⟨u', k', hk', hu', e⟩ := mu_spec (u * tμ n v μ * k)
  exact (iwasawa_unique hu hu' hk hk' e).symm
theorem mu_uni {u : GG n v} (hu : UniT u) (g : GG n v) : mu (u * g) = mu g := by
  obtain ⟨u', k', hk', hu', e⟩ := mu_spec g
  have e1 : u * g = (u * u') * tμ n v (mu g) * k' := by
    calc u * g = u * (u' * tμ n v (mu g) * k') := congrArg _ e
      _ = _ := by simp only [mul_assoc]
  rw [e1]; exact mu_eq (hu.mul hu') hk'
theorem mu_K (g : GG n v) {k : GG n v} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : mu (g * k) = mu g := by
  obtain ⟨u', k', hk', hu', e⟩ := mu_spec g
  have e1 : g * k = u' * tμ n v (mu g) * (k' * k) := by
    calc g * k = (u' * tμ n v (mu g) * k') * k := congrArg (· * k) e
      _ = _ := by simp only [mul_assoc]
  rw [e1]; exact mu_eq hu' (mul_mem hk' hk)
theorem mu_one : mu (1 : GG n v) = 0 := by
  simpa using mu_eq (v := v) (n := n) (μ := 0) UniT.one (one_mem _)
def truncatedZpowMajorant (c : ℕ) (x : ℝ) (m : ℤ) : ℝ := if -(c : ℤ) ≤ m then x ^ m else 0
def Phi (v : Pl F) (c : ℕ) (x E : ℝ) (μ : Fin n → ℤ) : ℝ := E * δnh v μ ^ 2 * ∏ i, truncatedZpowMajorant c x (μ i)
def Fl (c : ℕ) (x E : ℝ) (g : GG n v) : ℂ := (Phi v c x E (mu g) : ℝ)
theorem Fl_unipotent_mul {c x E} {u : GG n v} (hu : UniT u) (g : GG n v) : Fl c x E (u * g) = Fl c x E g := by
  rw [Fl, Fl, mu_uni hu]
theorem iwasawaExponentMajorant_mul_integral {c x E} (g : GG n v) {k : GG n v} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : Fl c x E (g * k) = Fl c x E g := by
  rw [Fl, Fl, mu_K g hk]
theorem continuous_iwasawaExponentMajorant {c x E} : Continuous (Fl c x E : GG n v → ℂ) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have h : ∀ᶠ y in 𝓝 g, Fl c x E y = Fl c x E g := by
    have o : IsOpen {y : GG n v | g⁻¹ * y ∈ IntegralGLSubgroup v (Fin n)} :=
      (integralGLSubgroup_open (v := v) (ι := Fin n)).preimage (continuous_const.mul continuous_id)
    filter_upwards [o.mem_nhds (by simp [one_mem] : g ∈ {y : GG n v | g⁻¹ * y ∈ IntegralGLSubgroup v (Fin n)})] with y hy
    have := iwasawaExponentMajorant_mul_integral (c := c) (x := x) (E := E) g hy
    rwa [mul_inv_cancel_left] at this
  exact continuousAt_const.congr (h.mono fun y e => e.symm)
theorem iwasawaExponentMajorant_one {c : ℕ} {x E} : Fl c x E (1 : GG n v) = E := by
  simp [Fl, mu_one, Phi, truncatedZpowMajorant, δnh]
theorem truncatedGeometric_nonneg₂ {c : ℕ} {x : ℝ} (h0 : 0 < x) (m) : 0 ≤ truncatedZpowMajorant c x m := by
  unfold truncatedZpowMajorant; split_ifs; exacts [(zpow_pos h0 _).le, le_rfl]
theorem tsum_truncatedGeometric {c : ℕ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∑' m : ℤ, ENNReal.ofReal (truncatedZpowMajorant c x m) = ENNReal.ofReal (x ^ (-(c : ℤ)) / (1 - x)) := by
  have hi : Function.Injective fun k : ℕ => (k : ℤ) - c := fun a b e => by simpa using e
  have hs : Function.support (fun m : ℤ => ENNReal.ofReal (truncatedZpowMajorant c x m)) ⊆ Set.range fun k : ℕ => (k : ℤ) - c := by
    intro m hm
    have : -(c : ℤ) ≤ m := by
      by_contra h
      exact hm (by simp [truncatedZpowMajorant, h])
    exact ⟨(m + c).toNat, by simp; omega⟩
  rw [← hi.tsum_eq hs]
  have e : ∀ k : ℕ, truncatedZpowMajorant c x ((k : ℤ) - c) = x ^ (-(c : ℤ)) * x ^ k := fun k => by
    rw [truncatedZpowMajorant, if_pos (by omega), sub_eq_neg_add, zpow_add₀ h0.ne', zpow_natCast]
  simp only [e]
  have hg := summable_geometric_of_lt_one h0.le h1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hg.mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one h0.le h1, div_eq_mul_inv]
theorem lintegral_iwasawaExponentMajorant {c : ℕ} {x E : ℝ} (h0 : 0 < x) (h1 : x < 1) (hE : 0 ≤ E) :
    ∫⁻ g, ‖Fl c x E g‖ₑ ∂mN n v = ENNReal.ofReal E * ENNReal.ofReal (x ^ (-(c : ℤ)) / (1 - x)) ^ n := by
  have key : ∀ μ : Fin n → ℤ, ENNReal.ofReal (δnh v μ ^ 2)⁻¹ * ∫⁻ k : IntegralGLSubgroup v (Fin n),
      ‖Fl c x E (tμ n v μ * k.1)‖ₑ ∂normalizedHaar _ Set.univ = ENNReal.ofReal E * ∏ i, ENNReal.ofReal (truncatedZpowMajorant c x (μ i)) := fun μ => by
    have : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) := haarN_univ_prob
    have e1 : ∀ k : IntegralGLSubgroup v (Fin n), ‖Fl c x E (tμ n v μ * k.1)‖ₑ = ‖Fl c x E (tμ n v μ)‖ₑ := fun k => by rw [iwasawaExponentMajorant_mul_integral _ k.2]
    have e2 : mu (tμ n v μ) = μ := by simpa using mu_eq (v := v) (μ := μ) UniT.one (one_mem _)
    have p : 0 < δnh v μ ^ 2 := pow_pos (LocalHarmonicAnalysis.Sph.δnh_pos μ) 2
    have q : 0 ≤ ∏ i, truncatedZpowMajorant c x (μ i) := Finset.prod_nonneg fun i _ => truncatedGeometric_nonneg₂ h0 _
    simp only [e1, lintegral_const, measure_univ, mul_one]
    rw [Fl, e2, Phi, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_prod_of_nonneg fun i _ => truncatedGeometric_nonneg₂ h0 _, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hE]
    congr 1
    generalize δnh v μ ^ 2 = D at p
    field_simp
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lm (fun g => ‖Fl c x E g‖ₑ) continuous_iwasawaExponentMajorant.measurable.enorm]
  simp only [key]
  rw [ENNReal.tsum_mul_left, tsum_pi_pow (fun m => ENNReal.ofReal (truncatedZpowMajorant c x m)) n, tsum_truncatedGeometric h0 h1]
theorem integrable_iwasawaExponentMajorant {c : ℕ} {x E : ℝ} (h0 : 0 < x) (h1 : x < 1) (hE : 0 ≤ E) : Integrable (Fl c x E) (mN n v) :=
  ⟨continuous_iwasawaExponentMajorant.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_enorm, lintegral_iwasawaExponentMajorant h0 h1 hE]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)⟩
theorem integral_norm_iwasawaExponentMajorant {c : ℕ} {x E : ℝ} (h0 : 0 < x) (h1 : x < 1) (hE : 0 ≤ E) :
    ∫ g, ‖Fl c x E g‖ ∂mN n v = E * (x ^ (-(c : ℤ)) / (1 - x)) ^ n := by
  have p : 0 ≤ x ^ (-(c : ℤ)) / (1 - x) := div_nonneg (zpow_pos h0 _).le (by linarith)
  rw [integral_norm_eq_lintegral_enorm continuous_iwasawaExponentMajorant.aestronglyMeasurable, lintegral_iwasawaExponentMajorant h0 h1 hE, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hE, ENNReal.toReal_ofReal p]
theorem pow_one_add_le (n : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : (1 + y) ^ n - 1 ≤ (2 ^ n - 1) * y := by
  induction n with
  | zero => simp
  | succ k ih =>
    have a : (1 + y) * ((1 + y) ^ k - 1) ≤ 2 * ((2 ^ k - 1) * y) := by
      have : 0 ≤ (1 + y) ^ k - 1 := by
        have := one_le_pow₀ (n := k) (show (1 : ℝ) ≤ 1 + y by linarith)
        linarith
      have : (0 : ℝ) ≤ 2 ^ k - 1 := by
        have := one_le_pow₀ (n := k) (show (1 : ℝ) ≤ 2 by norm_num)
        linarith
      exact mul_le_mul (by linarith) ih (by assumption) (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith
theorem summable_integral_norm_Fl {cc : Pl F → ℕ} {EE : Pl F → ℝ} (hE : ∀ v, 0 ≤ EE v) (h : ∀ᶠ v in cofinite, cc v = 0 ∧ EE v = 1) :
    Summable fun v : Pl F => (∫ g, ‖Fl (n := n) (v := v) (cc v) (qv v ^ (-2 : ℝ)) (EE v) g‖ ∂mN n v) - 1 := by
  refine Summable.of_norm_bounded_eventually (g := fun v : Pl F => 2 ^ n * 2 * qv v ^ (-2 : ℝ))
    ((summable_residueCard_rpow_neg₂ one_lt_two).mul_left _) ?_
  have hv : ∀ v : Pl F, 0 < qv v ^ (-2 : ℝ) ∧ qv v ^ (-2 : ℝ) ≤ 1 / 4 := fun v => by
    refine ⟨Real.rpow_pos_of_pos (residueCard_pos₃ v) _, ?_⟩
    rw [Real.rpow_neg (residueCard_pos₃ v).le, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := two_le_residueCard₃ v
    norm_num
    nlinarith
  filter_upwards [h] with v hv'
  obtain ⟨c0, e1⟩ := hv'
  obtain ⟨x0, x4⟩ := hv v
  simp only [c0, e1]
  generalize qv v ^ (-2 : ℝ) = x at x0 x4
  rw [integral_norm_iwasawaExponentMajorant x0 (by linarith) zero_le_one]
  have e : x ^ (-((0 : ℕ) : ℤ)) = 1 := by simp
  rw [e, one_mul, one_div]
  have a1 : 1 ≤ (1 - x)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  have a2 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith
  have a3 : 1 ≤ ((1 - x)⁻¹) ^ n := one_le_pow₀ a1
  rw [Real.norm_of_nonneg (by linarith)]
  have a4 := pow_one_add_le n (y := 2 * x) (by linarith) (by linarith)
  have a5 : ((1 - x)⁻¹) ^ n ≤ (1 + 2 * x) ^ n := pow_le_pow_left₀ (by linarith) a2 n
  have a6 : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith
theorem loc_le {A : ℕ} {s : ℝ} (hs : A + n + 2 ≤ s) (c : ℕ) {μ b : Fin n → ℤ} (h1 : ∀ i, -(c : ℤ) ≤ μ i)
    (h2 : ∀ i, b i ≤ μ i + c) :
    qv v ^ (A * ∑ i, (b i : ℝ) - s * ∑ i, (μ i : ℝ)) ≤
      Phi v c (qv v ^ (-2 : ℝ)) (qv v ^ ((c : ℝ) * (n * (s + n)))) μ := by
  have q0 := residueCard_pos₃ v
  have q1 := (one_lt_residueCard₇ v).le
  have e3 : ∏ i, truncatedZpowMajorant c (qv v ^ (-2 : ℝ)) (μ i) = qv v ^ (∑ i, -2 * (μ i : ℝ)) := by
    rw [Real.rpow_sum_of_pos q0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [truncatedZpowMajorant, if_pos (h1 i), ← Real.rpow_intCast, ← Real.rpow_mul q0.le]
  have e2 : δnh v μ ^ 2 = qv v ^ (-∑ i : Fin n, ((n : ℝ) - 1 - 2 * i) * μ i) := by
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.auxiliarySquare, ← Real.rpow_intCast]
    push_cast
    rfl
  rw [Phi, e3, e2, ← Real.rpow_add q0, ← Real.rpow_add q0]
  refine Real.rpow_le_rpow_of_exponent_le q1 ?_
  have term : ∀ i : Fin n, (A : ℝ) * b i - s * μ i ≤ (c : ℝ) * (s + n) + -(((n : ℝ) - 1 - 2 * i) * μ i) + -2 * μ i := fun i => by
    have m1 : -(c : ℝ) ≤ μ i := by exact_mod_cast h1 i
    have m2 : (b i : ℝ) ≤ μ i + c := by exact_mod_cast h2 i
    have i1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have i0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have A0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have b1 : 0 ≤ s - A - 2 - ((n : ℝ) - 1 - 2 * ((i : ℕ) : ℝ)) := by linarith
    have k1 := mul_nonneg b1 (show 0 ≤ (μ i : ℝ) + c by linarith)
    have k2 := mul_nonneg c0 (show 0 ≤ 2 * (n : ℝ) + 1 - 2 * ((i : ℕ) : ℝ) by linarith)
    have k3 := mul_le_mul_of_nonneg_left m2 A0
    nlinarith
  have T := Finset.sum_le_sum (s := Finset.univ) fun i _ => term i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_neg_distrib, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at T
  refine T.trans (le_of_eq ?_)
  ring
end UnitaryConverseTheorem.UnfoldingMajorants
