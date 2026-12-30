import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletAnalysis.LandauDerivatives

open Filter Complex Set Metric
open scoped Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.LandauLemma

def T {ι : Type} (Q f : ι → ℝ) (x1 r : ℝ) (n : ℕ) (p : ι) : ℝ :=
  f p * Real.exp (-(x1 * L Q p)) * ((r / 2) * L Q p) ^ n / n !

lemma dist_real (a b : ℝ) : dist (a : ℂ) (b : ℂ) = |a - b| := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

section
variable {ι : Type} {Q f : ι → ℝ}

lemma hasSum_D (hQ : ∀ p, 1 < Q p) {x : ℝ} (hx : Summable fun p => f p * Q p ^ (-x)) :
    HasSum (fun p => ((f p * Q p ^ (-x) : ℝ) : ℂ)) (D Q f 0 x) := by
  have h := (Complex.summable_ofReal.2 hx).hasSum
  simp only [term_eq hQ] at h ⊢
  exact h

lemma ident (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {g : ℂ → ℂ} {σ c : ℝ} (hσc : σ ≤ c)
    (hc : ∀ x : ℝ, c < x → Summable fun p => f p * Q p ^ (-x))
    (hg : ∀ x : ℝ, σ < x → AnalyticAt ℂ g x)
    (hev : ∀ᶠ x : ℝ in atTop, HasSum (fun p => ((f p * Q p ^ (-x) : ℝ) : ℂ)) (g x)) :
    ∀ x : ℝ, c < x → g =ᶠ[𝓝 (x : ℂ)] D Q f 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hHo : IsOpen {z : ℂ | c < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hWo : IsOpen ({z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z}) := hHo.inter (isOpen_analyticAt ℂ g)
  have hR : (fun x : ℝ => (x : ℂ)) '' Ioi c ⊆ {z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z} := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨by simpa using hx, hg x (lt_of_le_of_lt hσc hx)⟩
  have hRc : IsPreconnected ((fun x : ℝ => (x : ℂ)) '' Ioi c) :=
    isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn
  obtain ⟨x0, hx0d⟩ : ∃ x0 : ℝ, x0 = max N (c + 1) := ⟨_, rfl⟩
  have hx0 : c < x0 := by rw [hx0d]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hx0N : N ≤ x0 := by rw [hx0d]; exact le_max_left _ _
  have hx0R : (x0 : ℂ) ∈ (fun x : ℝ => (x : ℂ)) '' Ioi c := ⟨x0, hx0, rfl⟩
  have hUo : IsOpen (connectedComponentIn ({z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z}) (x0 : ℂ)) :=
    hWo.connectedComponentIn
  have hRU := hRc.subset_connectedComponentIn hx0R hR
  have hUW := connectedComponentIn_subset ({z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z}) (x0 : ℂ)
  have hgU : AnalyticOnNhd ℂ g
      (connectedComponentIn ({z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z}) (x0 : ℂ)) :=
    fun z hz => (hUW hz).2
  have hDU : AnalyticOnNhd ℂ (D Q f 0)
      (connectedComponentIn ({z : ℂ | c < z.re} ∩ {z | AnalyticAt ℂ g z}) (x0 : ℂ)) :=
    ((diff hQ hf hc).analyticOnNhd hHo).mono (fun z hz => (hUW hz).1)
  have hreal : ∀ x : ℝ, N ≤ x → g x = D Q f 0 x := by
    intro x hx
    have h := hN x hx
    simp only [term_eq hQ] at h
    exact h.tsum_eq.symm
  have hfreq : ∃ᶠ z in 𝓝[≠] (x0 : ℂ), g z = D Q f 0 z := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] x0) (𝓝[≠] (x0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by
          have hx' : x0 < x := hx
          simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using (ne_of_gt hx'))
    exact ht.frequently (Eventually.frequently
      (eventually_nhdsWithin_of_forall fun x hx => hreal x (le_trans hx0N (le_of_lt hx))))
  have hEq := hgU.eqOn_of_preconnected_of_frequently_eq hDU isPreconnected_connectedComponentIn
    (mem_connectedComponentIn (hR hx0R)) hfreq
  intro x hx
  have hxU := hRU ⟨x, hx, rfl⟩
  exact Filter.eventually_of_mem (hUo.mem_nhds hxU) hEq

lemma T_nonneg (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) (x1 : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (p : ι) : 0 ≤ T Q f x1 r n p :=
  div_nonneg (mul_nonneg (mul_nonneg (hf p) (Real.exp_pos _).le)
    (pow_nonneg (mul_nonneg (by linarith) (L_pos hQ p).le) n)) (Nat.cast_nonneg _)

lemma tsum_T (hQ : ∀ p, 1 < Q p) (x1 r : ℝ) (p : ι) :
    HasSum (fun n => T Q f x1 r n p) (f p * Q p ^ (-(x1 - r / 2))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r / 2) * L Q p)).mul_left
    (f p * Real.exp (-(x1 * L Q p)))
  simp only [← Real.exp_eq_exp_ℝ] at h
  have e1 : (fun n => T Q f x1 r n p) =
      fun i : ℕ => f p * Real.exp (-(x1 * L Q p)) * ((r / 2 * L Q p) ^ i / (i ! : ℝ)) := by
    funext n; simp only [T]; ring
  have e2 : f p * Real.exp (-((x1 - r / 2) * L Q p)) =
      f p * Real.exp (-(x1 * L Q p)) * Real.exp (r / 2 * L Q p) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [rpow_eq hQ, e1, e2]; exact h

lemma extend (hQ : ∀ p, 1 < Q p) (hf : ∀ p, 0 ≤ f p) {g : ℂ → ℂ} {σ c : ℝ} (hσc : σ < c)
    (hc : ∀ x : ℝ, c < x → Summable fun p => f p * Q p ^ (-x))
    (hg : ∀ x : ℝ, σ < x → AnalyticAt ℂ g x)
    (heq : ∀ x : ℝ, c < x → g =ᶠ[𝓝 (x : ℂ)] D Q f 0) :
    ∃ c' < c, Summable fun p => f p * Q p ^ (-c') := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg c hσc).eventually_analyticAt
  obtain ⟨x1, hx1d⟩ : ∃ x1 : ℝ, x1 = c + r / 4 := ⟨_, rfl⟩
  have hx1 : c < x1 := by rw [hx1d]; linarith
  have hdiff : DifferentiableOn ℂ g (ball (x1 : ℂ) (3 * r / 4)) := by
    intro z hz
    refine (hball z ?_).differentiableAt.differentiableWithinAt
    have h1 : dist z (x1 : ℂ) < 3 * r / 4 := hz
    have h2 : dist (x1 : ℂ) (c : ℂ) = r / 4 := by
      rw [dist_real, hx1d, abs_of_nonneg (by linarith)]; ring
    show dist z (c : ℂ) < r
    linarith [dist_triangle z (x1 : ℂ) (c : ℂ)]
  have hz : ((x1 - r / 2 : ℝ) : ℂ) ∈ ball (x1 : ℂ) (3 * r / 4) := by
    rw [mem_ball, dist_real, abs_of_nonpos (by linarith)]; linarith
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff hz
  have hit : ∀ n : ℕ, iteratedDeriv n g x1 = D Q f n x1 := fun n =>
    ((heq x1 hx1).iteratedDeriv_eq n).trans (iter hQ hf hc n x1 (by simpa using hx1))
  obtain ⟨b, hcb, hbx⟩ := exists_between hx1
  have hin : ∀ n : ℕ, Summable fun p => T Q f x1 r n p := fun n =>
    ((summable_bound hQ hf hbx (hc b hcb) n).mul_left ((r / 2) ^ n / n !)).congr
      (fun p => by simp only [T]; ring)
  have hterm : ∀ n : ℕ, (n ! : ℂ)⁻¹ • (((x1 - r / 2 : ℝ) : ℂ) - x1) ^ n • iteratedDeriv n g x1 =
      ((∑' p, T Q f x1 r n p : ℝ) : ℂ) := by
    intro n
    rw [hit n, Complex.ofReal_tsum, smul_eq_mul, smul_eq_mul, D, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; funext p
    have e : (-((r : ℂ) / 2)) ^ n * (-(L Q p : ℂ)) ^ n = ((r : ℂ) / 2 * L Q p) ^ n := by
      rw [← mul_pow, neg_mul_neg]
    have hz1 : ((x1 - r / 2 : ℝ) : ℂ) - (x1 : ℂ) = -((r : ℂ) / 2) := by push_cast; ring
    rw [hz1]
    simp only [T, F]
    push_cast
    linear_combination ((n ! : ℂ)⁻¹ * (f p : ℂ) * cexp (-((x1 : ℂ) * L Q p))) * e
  have hout : Summable fun n => ∑' p, T Q f x1 r n p := by
    have h := hT.summable
    simp only [hterm] at h
    exact Complex.summable_ofReal.1 h
  have hprod : Summable fun q : ℕ × ι => T Q f x1 r q.1 q.2 :=
    (summable_prod_of_nonneg (fun q => T_nonneg hQ hf x1 hr q.1 q.2)).2 ⟨hin, hout⟩
  have hswap : Summable fun q : ι × ℕ => T Q f x1 r q.2 q.1 := hprod.prod_symm
  have hp := ((summable_prod_of_nonneg (fun q : ι × ℕ => T_nonneg hQ hf x1 hr q.2 q.1)).1 hswap).2
  exact ⟨x1 - r / 2, by rw [hx1d]; linarith, hp.congr fun p => (tsum_T hQ x1 r p).tsum_eq⟩

end

end GeneralLinearForms.Proofs₂.LandauLemma
