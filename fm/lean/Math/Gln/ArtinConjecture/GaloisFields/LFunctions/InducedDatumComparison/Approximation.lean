import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.CompletedRatio
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.Pair ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.FieldTowers ArtinGalois.InducedDatumApproximation DworkFamily.St ArtinGaloisProofs.e_adj

theorem ball_bd {G : ℂ → ℂ} {c : GoodnessConstants} {X : ℝ} {N : ℕ} (hX : 1 ≤ X)
    (h1 : ∀ u : ℂ, -((1 : ℕ) : ℝ) ≤ u.re → ‖G u‖ ≤ c.CM 1 * (X * (1 + ‖u‖) ^ N) ^ (c.C₀ * 1)) {u : ℂ}
    (hu : u ∈ Metric.closedBall (2 : ℂ) 3) : ‖G u‖ ≤ (|c.CM 1| * (6 : ℝ) ^ (N * c.C₀)) * X ^ c.C₀ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  have hre : -((1 : ℕ) : ℝ) ≤ u.re := by
    have := Complex.abs_re_le_norm (u - 2)
    rw [Complex.sub_re, abs_le] at this
    simp at this ⊢; linarith
  have hn : ‖u‖ ≤ 5 := by
    have := norm_sub_norm_le u 2
    simp at this; linarith
  refine (h1 u hre).trans ?_
  have hb : (X * (1 + ‖u‖) ^ N) ^ (c.C₀ * 1) ≤ (X * 6 ^ N) ^ c.C₀ := by
    rw [mul_one]
    gcongr
    linarith
  calc c.CM 1 * (X * (1 + ‖u‖) ^ N) ^ (c.C₀ * 1) ≤ |c.CM 1| * (X * 6 ^ N) ^ c.C₀ :=
        mul_le_mul (le_abs_self _) hb (by positivity) (abs_nonneg _)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

theorem prod_bd {r : ℕ} (F : Option (Fin r) → ℂ → ℂ) (K : Option (Fin r) → ℝ) (Cn : Option (Fin r) → ℕ)
    {X : ℝ} (hX : 0 ≤ X) (hK : ∀ ι, 0 ≤ K ι) {u : ℂ} (h : ∀ ι, ‖F ι u‖ ≤ K ι * X ^ Cn ι) :
    ‖F none u * ∏ i, F (some i) u‖ ≤ (∏ ι, K ι) * X ^ ((∑ ι, Cn ι : ℕ) : ℝ) := by
  rw [norm_mul, norm_prod]
  calc ‖F none u‖ * ∏ i, ‖F (some i) u‖ ≤ (K none * X ^ Cn none) * ∏ i, (K (some i) * X ^ Cn (some i)) :=
        mul_le_mul (h none) (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h (some i))
          (Finset.prod_nonneg fun i _ => norm_nonneg _) (by have := hK none; positivity)
    _ = ∏ ι, (K ι * X ^ Cn ι) := (Fintype.prod_option (fun ι => K ι * X ^ Cn ι)).symm
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Real.rpow_natCast]

section stepA
variable {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower k} {Sig : Finset (RamanujanSelberg.Pl k)} {r : ℕ}

theorem differentiable_hd (Δ : Dat k) {Y : ℝ} (hY : 0 ≤ Y) (t t' : Tw.Dat) : Differentiable ℂ (hd Tw Δ Y t t') := by
  have e : hd Tw Δ Y t t' = fun u => ∑ n ∈ Finset.range (⌊Y⌋₊ + 1), hc Tw Δ Y t t' n * (n : ℂ) ^ (-u) :=
    funext fun u => differencePolynomial_eq_sum_range Tw Δ hY t t' u
  rw [e]
  refine Differentiable.fun_sum fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hc_small Tw Δ Y t t' 0 (by norm_num)]; simp
  · exact (differentiable_const _).mul ((differentiable_id.neg).const_cpow (Or.inl (by exact_mod_cast hn.ne')))

theorem approx_in (dat : Option (Fin r) → Dat k) (Δ : Dat k)
    (hΔ : ∀ w, w ∉ Sig → ∀ m, 0 < m → Δ w m = dat none w m - ∑ i, dat (some i) w m)
    (hΔS : ∀ w ∈ Sig, ∀ m, Δ w m = 0) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hb : ∀ ι w m, 0 < m → ‖dat ι w m‖ ≤ Cb * RamanujanSelberg.q w ^ ((m : ℝ) / 2))
    (hbΔ : ∀ w m, 0 < m → ‖Δ w m‖ ≤ Cb * RamanujanSelberg.q w ^ ((m : ℝ) / 2))
    (c : Option (Fin r) → GoodnessConstants) (t t' : Tw.Dat) (ht : ∀ w, ∀ z ∈ t w, ‖z‖ = 1)
    (ht' : ∀ w, ∀ z ∈ t' w, ‖z‖ = 1) (hN : ∀ w, (t w).card = Tw.N) (hN' : ∀ w, (t' w).card = Tw.N)
    (e : ℕ) (G Gp : Option (Fin r) → ℂ → ℂ) (hGd : ∀ ι, Differentiable ℂ (G ι))
    (hGpd : ∀ ι, Differentiable ℂ (Gp ι))
    (hGL : ∀ ι u, 1 < u.re → G ι u = TwistedPartialEulerProduct Tw Sig (dat ι) t u)
    (hGpL : ∀ ι u, 1 < u.re → Gp ι u = TwistedPartialEulerProduct Tw Sig (dat ι) t' u)
    (hG1 : ∀ ι (u : ℂ), -((1 : ℕ) : ℝ) ≤ u.re →
      ‖G ι u‖ ≤ (c ι).CM 1 * (Tw.X e * (1 + ‖u‖) ^ Tw.N) ^ ((c ι).C₀ * 1))
    (hGp1 : ∀ ι (u : ℂ), -((1 : ℕ) : ℝ) ≤ u.re →
      ‖Gp ι u‖ ≤ (c ι).CM 1 * (Tw.X e * (1 + ‖u‖) ^ Tw.N) ^ ((c ι).C₀ * 1))
    (β : ℝ) (hβ : 0 < β) (A : ℕ) (CM : ℝ)
    (hhd : ∀ u : ℂ, -β / 2 ≤ u.re → ‖hd Tw Δ (Tw.X e ^ ((A : ℝ) / 2)) t t' u‖ ≤ CM * (1 + ‖u‖))
    (C : ℝ) (hX1 : 1 ≤ Tw.X e)
    (hCb1 : ∏ ι, (|(c ι).CM 1| * (6 : ℝ) ^ (Tw.N * (c ι).C₀)) ≤ C)
    (hCL : Real.exp (Tw.N * Cb * Z2 Tw) ^ (r + 1) ≤ C) (hCM : CM ≤ C)
    (hCt : 2 * (2 * Tw.N * Cb * Z2 Tw) * Real.exp (Tw.N * Cb * Z2 Tw) ^ (r + 1) * Real.exp (6 * |CM|) ≤ C)
    (hY : 2 * Tw.N * Cb * Z2 Tw ≤ Tw.X e ^ ((A : ℝ) / 2))
    (hAX : ∀ L₁ L₂ h : ℂ → ℂ, Differentiable ℂ L₁ → Differentiable ℂ L₂ →
      Differentiable ℂ h →
      (∀ u ∈ Metric.closedBall (2 : ℂ) 3, ‖L₁ u‖ ≤ C * Tw.X e ^ ((∑ ι, (c ι).C₀ : ℕ) : ℝ) ∧
        ‖L₂ u‖ ≤ C * Tw.X e ^ ((∑ ι, (c ι).C₀ : ℕ) : ℝ)) → C⁻¹ ≤ ‖L₂ 2‖ →
      (∀ u : ℂ, -β / 2 ≤ u.re → ‖h u‖ ≤ C * (1 + ‖u‖)) →
      (∀ u : ℂ, u.re = 3 → |u.im| ≤ 2 → ‖L₁ u - Complex.exp (h u) * L₂ u‖ ≤ C / Tw.X e ^ ((A : ℝ) / 2)) →
      1 ≤ MeasureTheory.volume {y : ℝ | |y| ≤ 1 ∧ L₂ (y * Complex.I) ≠ 0 ∧
        ‖L₁ (y * Complex.I) / L₂ (y * Complex.I) - Complex.exp (h (y * Complex.I))‖ ≤ (Tw.X e)⁻¹}) :
    1 ≤ MeasureTheory.volume {y : ℝ | |y| ≤ 1 ∧
      (Gp none (y * I) * ∏ i, G (some i) (y * I)) ≠ 0 ∧
      ‖(G none (y * I) * ∏ i, Gp (some i) (y * I)) / (Gp none (y * I) * ∏ i, G (some i) (y * I)) -
        Complex.exp (hd Tw Δ (Tw.X e ^ ((A : ℝ) / 2)) t t' (y * I))‖ ≤ (Tw.X e)⁻¹} := by
  set X := Tw.X e with hXdef
  set Y := X ^ ((A : ℝ) / 2) with hYdef
  set N := Tw.N
  set Z := Z2 Tw
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hZ := Z2_nn Tw
  refine hAX (fun u => G none u * ∏ i, Gp (some i) u) (fun u => Gp none u * ∏ i, G (some i) u)
    (hd Tw Δ Y t t') ?_ ?_ (differentiable_hd Δ hY0 t t') ?_ ?_ ?_ ?_
  · exact (hGd none).mul (Differentiable.fun_finset_prod fun i _ => hGpd (some i))
  · exact (hGpd none).mul (Differentiable.fun_finset_prod fun i _ => hGd (some i))
  · intro u hu
    have hX0 : (0 : ℝ) ≤ X := by linarith
    have hKn : ∀ ι, 0 ≤ |(c ι).CM 1| * (6 : ℝ) ^ (N * (c ι).C₀) := fun ι => by positivity
    have hsum : ((∑ ι, (c ι).C₀ : ℕ) : ℝ) = ((∑ ι, (c ι).C₀ : ℕ) : ℝ) := rfl
    have hXp : 0 ≤ X ^ ((∑ ι, (c ι).C₀ : ℕ) : ℝ) := Real.rpow_nonneg hX0 _
    constructor
    · have := prod_bd (fun ι => Option.elim ι (G none) (fun i => Gp (some i)))
        (fun ι => |(c ι).CM 1| * (6 : ℝ) ^ (N * (c ι).C₀)) (fun ι => (c ι).C₀) hX0 hKn (u := u)
        (fun ι => by cases ι with
          | none => exact ball_bd hX1 (hG1 none) hu
          | some i => exact ball_bd hX1 (hGp1 (some i)) hu)
      exact this.trans (mul_le_mul_of_nonneg_right hCb1 hXp)
    · have := prod_bd (fun ι => Option.elim ι (Gp none) (fun i => G (some i)))
        (fun ι => |(c ι).CM 1| * (6 : ℝ) ^ (N * (c ι).C₀)) (fun ι => (c ι).C₀) hX0 hKn (u := u)
        (fun ι => by cases ι with
          | none => exact ball_bd hX1 (hGp1 none) hu
          | some i => exact ball_bd hX1 (hG1 (some i)) hu)
      exact this.trans (mul_le_mul_of_nonneg_right hCb1 hXp)
  · have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
    have h2' : (2 : ℝ) ≤ (2 : ℂ).re := by norm_num
    set a := N * Cb * Z
    have hlow : ∀ ι, Real.exp (-a) ≤ ‖Gp ι 2‖ ∧ Real.exp (-a) ≤ ‖G ι 2‖ := fun ι =>
      ⟨(hGpL ι 2 h2) ▸ twistedPartialEulerProduct_lower (dat ι) t' hCb ht' hN' (hb ι) h2',
        (hGL ι 2 h2) ▸ twistedPartialEulerProduct_lower (dat ι) t hCb ht hN (hb ι) h2'⟩
    rw [norm_mul, norm_prod]
    have hp : Real.exp (-a) ^ r ≤ ∏ i, ‖G (some i) 2‖ := by
      have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin r))) (fun i _ => (Real.exp_pos (-a)).le)
        (fun i _ => (hlow (some i)).2)
      simpa using this
    have hC0 : 0 < Real.exp a ^ (r + 1) := by positivity
    calc C⁻¹ ≤ (Real.exp a ^ (r + 1))⁻¹ := inv_anti₀ hC0 hCL
      _ = Real.exp (-a) * Real.exp (-a) ^ r := by rw [← inv_pow, ← Real.exp_neg, pow_succ']
      _ ≤ ‖Gp none 2‖ * ∏ i, ‖G (some i) 2‖ :=
          mul_le_mul (hlow none).1 hp (by positivity) (norm_nonneg _)
  · intro u hu
    exact (hhd u hu).trans (mul_le_mul_of_nonneg_right hCM (by positivity))
  · intro u hu hui
    have hre1 : 1 < u.re := by rw [hu]; norm_num
    have hre2 : 2 ≤ u.re := by rw [hu]; norm_num
    have hre3 : 3 ≤ u.re := le_of_eq hu.symm
    have hYpos : 0 < Y := lt_of_lt_of_le one_pos (Real.one_le_rpow hX1 (by positivity))
    set A : Option (Fin r) → ℂ := fun ι => ∑' p, ser Tw Sig (dat ι) t u p with hAdef
    set A' : Option (Fin r) → ℂ := fun ι => ∑' p, ser Tw Sig (dat ι) t' u p with hA'def
    have hs : ∀ ι, Summable (ser Tw Sig (dat ι) t u) := fun ι => summable_series_of_two_le_re (dat ι) t hCb ht hN (hb ι) hre2
    have hs' : ∀ ι, Summable (ser Tw Sig (dat ι) t' u) := fun ι => summable_series_of_two_le_re (dat ι) t' hCb ht' hN' (hb ι) hre2
    have hfull : ∑' p, hterm Tw Δ t t' u p = (A none - A' none) - ∑ i, (A (some i) - A' (some i)) := by
      rw [← tsum_congr (ser_diff dat Δ hΔ hΔS t t' u)]
      rw [Summable.tsum_sub ((hs none).sub (hs' none)) (summable_sum fun i _ => (hs (some i)).sub (hs' (some i))),
        Summable.tsum_sub (hs none) (hs' none), Summable.tsum_finsetSum fun i _ => (hs (some i)).sub (hs' (some i))]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Summable.tsum_sub (hs (some i)) (hs' (some i))
    have hL1 : G none u * ∏ i, Gp (some i) u = Complex.exp (A none + ∑ i, A' (some i)) := by
      rw [Complex.exp_add, Complex.exp_sum, hGL none u hre1, twistedPartialEulerProduct_eq]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [hGpL _ u hre1, twistedPartialEulerProduct_eq]
    have hL2 : Gp none u * ∏ i, G (some i) u = Complex.exp (A' none + ∑ i, A (some i)) := by
      rw [Complex.exp_add, Complex.exp_sum, hGpL none u hre1, twistedPartialEulerProduct_eq]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [hGL _ u hre1, twistedPartialEulerProduct_eq]
    set F := ∑' p, hterm Tw Δ t t' u p with hF
    set hv := hd Tw Δ Y t t' u with hhv
    have key : G none u * ∏ i, Gp (some i) u - Complex.exp hv * (Gp none u * ∏ i, G (some i) u) =
        (Gp none u * ∏ i, G (some i) u) * Complex.exp hv * (Complex.exp (F - hv) - 1) := by
      rw [hL1, hL2]
      have : A none + ∑ i, A' (some i) = F + (A' none + ∑ i, A (some i)) := by
        rw [hfull, Finset.sum_sub_distrib]; ring
      rw [this, Complex.exp_add, Complex.exp_sub]
      field_simp
    rw [key, norm_mul, norm_mul]
    have htail : ‖F - hv‖ ≤ 2 * N * Cb * Z / Y := tail_bd Δ t t' hCb ht ht' hN hN' hbΔ hYpos hre3
    have htail1 : ‖F - hv‖ ≤ 1 := htail.trans ((div_le_one hYpos).2 hY)
    have he1 : ‖Complex.exp (F - hv) - 1‖ ≤ 2 * (2 * N * Cb * Z / Y) :=
      (Complex.norm_exp_sub_one_le htail1).trans (by linarith)
    set a := N * Cb * Z
    have hupL : ‖Gp none u * ∏ i, G (some i) u‖ ≤ Real.exp a ^ (r + 1) := by
      rw [norm_mul, norm_prod, pow_succ']
      refine mul_le_mul ((hGpL none u hre1) ▸ twistedPartialEulerProduct_upper (dat none) t' hCb ht' hN' (hb none) hre2) ?_
        (Finset.prod_nonneg fun i _ => norm_nonneg _) (Real.exp_pos _).le
      have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin r))) (fun i _ => norm_nonneg _)
        (fun i _ => (hGL (some i) u hre1) ▸ twistedPartialEulerProduct_upper (dat (some i)) t hCb ht hN (hb (some i)) hre2)
      simpa using this
    have hun : ‖u‖ ≤ 5 := by
      refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
      rw [hu, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have hhv : ‖Complex.exp hv‖ ≤ Real.exp (6 * |CM|) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((hhd u (by rw [hu]; linarith)).trans ?_))
      calc CM * (1 + ‖u‖) ≤ |CM| * (1 + ‖u‖) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |CM| * 6 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = 6 * |CM| := by ring
    calc ‖Gp none u * ∏ i, G (some i) u‖ * ‖Complex.exp hv‖ * ‖Complex.exp (F - hv) - 1‖
        ≤ Real.exp a ^ (r + 1) * Real.exp (6 * |CM|) * (2 * (2 * N * Cb * Z / Y)) :=
          mul_le_mul (mul_le_mul hupL hhv (norm_nonneg _) (by positivity)) he1 (norm_nonneg _) (by positivity)
      _ = 2 * (2 * N * Cb * Z) * Real.exp a ^ (r + 1) * Real.exp (6 * |CM|) / Y := by ring
      _ ≤ C / Y := div_le_div_of_nonneg_right hCt hYpos.le

end stepA

end ArtinGaloisProofs.TowerRankinSelbergBounds
