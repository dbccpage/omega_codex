import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.PowerSaving
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter MeasureTheory Complex Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis

theorem bd_cont {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (hq : ∀ p : (base T).P, 1 ≤ nm p) {m : ℕ} (π : Fin m → Form k) (p : (base T).P) :
    Continuous fun t : Fin m → ℝ => bd T Tw n gc π (line 2 t) p := by
  simp only [bd_apply]
  refine continuous_finsetSum _ fun a _ => Continuous.mul continuous_const ?_
  refine Continuous.const_cpow ?_ (Or.inl (by exact_mod_cast (ne_of_gt (hq p : 0 < nm p))))
  unfold line
  fun_prop

theorem highRank_bound : TestPolynomialHighRankTerms := by
  unfold TestPolynomialHighRankTerms
  intro A R r hr p8
  intro k _ _ k' L K _ _ hS T gc hb η hη C
  refine ⟨5 * (r + 2) ^ 2 + 5, fun n hn O => ⟨2 * ((r + 3) * |O| + 2 * r + 3), fun M₀ hM₀ =>
    ⟨0, fun Tw hN _ _ G hs _ M Ω hM1 hM2 _ c x => ?_⟩⟩⟩
  have hax : HasBoundedNormMultiplicity (places k) := A.pl k
  have hn1 : r + 1 ≤ n := le_trans (by nlinarith) hn
  have hq : ∀ p : (base T).P, 1 ≤ nm p := fun p => le_trans (by norm_num) (two_le_primeNorm₂ hax p)
  obtain ⟨K₁, hK₁⟩ := (A.b41 k k' L K hS T gc hb).1 R
  have hrank : ∀ a, (base T).rank (c.2.1 a) ≤ r + 1 := fun a => by
    have := Finset.single_le_sum (f := fun a => (base T).rank (c.2.1 a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [c.2.2] at this
    exact this
  have hth : 0 < th R := by unfold th; positivity
  have hK : ∀ a p, ‖(base T).dat (c.2.1 a) p‖ ≤ max K₁ 0 := by
    intro a p
    have h := hK₁ (c.2.1 a) p (by have := hrank a; omega)
    have h1 : (nm p : ℝ) ^ (-th R) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq p) (by linarith)
    calc _ ≤ K₁ * (nm p : ℝ) ^ (-th R) := h
      _ ≤ max K₁ 0 * (nm p : ℝ) ^ (-th R) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max K₁ 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ = max K₁ 0 := mul_one _
  set K₀ := max K₁ 0 with hK₀
  have hK0 : 0 ≤ K₀ := le_max_right _ _
  have hr' : ∀ a, (base T).rank (c.2.1 a) < Tw.N := fun a => by rw [hN]; have := hrank a; omega
  choose K₂ hK₂ hT using fun a => (A.functionalEquation₃ k k' L K hS T gc hb Tw n (c.2.1 a) hN (hr' a)).2 2
  set ce : Fam Tw → Fin c.1 → ℝ := fun i a =>
    (K₂ a)⁻¹ * Tw.X i.1 ^ (-(((base T).rank (c.2.1 a) : ℝ) * 2)) with hce_def
  have hce : ∀ i a, 0 < ce i a := fun i a => by
    have := X_pos Tw i.1; have := hK₂ a; simp only [hce_def]; positivity
  have hlow : ∀ i a (u : ℂ), u.re = 2 → ce i a ≤ ‖eps Tw i (c.2.1 a) u‖ := fun i a u hu => by
    have := ((hT a i).2 u (by rw [hu]; norm_num)).1
    rw [hu] at this
    exact this
  have heps : ∀ i a, Continuous (eps Tw i (c.2.1 a)) ∧
      ∃ c' > (0 : ℝ), ∀ u : ℂ, u.re = 2 → c' ≤ ‖eps Tw i (c.2.1 a) u‖ := fun i a =>
    ⟨(hT a i).1.continuous, ce i a, hce i a, hlow i a⟩
  set Mj : (base T).P → ℝ := fun p => ((c.1 : ℕ) : ℝ) * K₀ * ((nm p : ℝ) ^ 2)⁻¹ with hMj
  have hMj0 : ∀ p, 0 ≤ Mj p := fun p => by positivity
  have hMx : ∀ p, Mj p ≤ ((c.1 : ℕ) : ℝ) * K₀ := fun p => by
    have h1 : (1 : ℝ) ≤ (nm p : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq p)
    have h2 : ((nm p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h3 : (0 : ℝ) ≤ ((c.1 : ℕ) : ℝ) * K₀ := by positivity
    calc Mj p = ((c.1 : ℕ) : ℝ) * K₀ * ((nm p : ℝ) ^ 2)⁻¹ := rfl
      _ ≤ ((c.1 : ℕ) : ℝ) * K₀ * 1 := mul_le_mul_of_nonneg_left h2 h3
      _ = ((c.1 : ℕ) : ℝ) * K₀ := mul_one _
  have hMs : Summable Mj := (summable_inv_primeNorm_sq hax).mul_left _
  have hbd : ∀ (t : Fin c.1 → ℝ) p, ‖bd T Tw n gc c.2.1 (line 2 t) p‖ ≤ Mj p := fun t p =>
    bd_norm T Tw n gc hq c.2.1 K₀ hK hK0 _ (line_re t) p
  have hA : ∀ p, Continuous fun t : Fin c.1 → ℝ => bd T Tw n gc c.2.1 (line 2 t) p :=
    fun p => bd_cont T Tw n gc hq c.2.1 p
  obtain ⟨-, CA, hCA⟩ := asaiProduct_continuous_and_bounded (fun t : Fin c.1 → ℝ => bd T Tw n gc c.2.1 (line 2 t)) Mj
    (((c.1 : ℕ) : ℝ) * K₀) hA hMs hMj0 hbd hMx 1
  have hCA0 : 0 ≤ CA := (norm_nonneg _).trans (hCA 0)
  set I1 := ∫ t, ‖g0 x (line 2 t) * ∏ a, ∏ b,
    (if a ≠ b ∧ c.2.1 a = c.2.1 b then line 2 t a - line 2 t b else 1)‖ with hI1
  set Cc := Real.exp (((W0 T Tw n gc).N + 1 + 1) *
    (1 + ∑' p : (base T).P, ((c.1 : ℕ) : ℝ) * K₀ * ((nm p : ℝ) ^ 2)⁻¹) ^ 2) with hCc
  set c2 := ‖((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹‖ with hc2
  set Kp := ∏ a, K₂ a with hKp
  have hI0 : 0 ≤ I1 := integral_nonneg fun t => norm_nonneg _
  have hKp0 : 0 ≤ Kp := Finset.prod_nonneg fun a _ => (hK₂ a).le
  set D0 := c2 * (Cc * (I1 * (Kp * CA))) with hyp120
  have hD0 : 0 ≤ D0 := by positivity
  have hprod : ∀ i : Fam Tw, (∏ a, ce i a)⁻¹ = Kp * Tw.T i.1 ^ (((2 * n + 1 : ℕ) : ℝ) * (2 * (r + 1))) := by
    intro i
    have hX' : 0 < Tw.X i.1 := X_pos Tw i.1
    have hsum : ∑ a, (-(((base T).rank (c.2.1 a) : ℝ) * 2)) = -(2 * ((r : ℝ) + 1)) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Nat.cast_sum, c.2.2]; push_cast; ring
    have hXT : Tw.X i.1 = Tw.T i.1 ^ (((2 * n + 1 : ℕ) : ℝ)) := by
      unfold Tower.X; rw [hN, Real.rpow_natCast]
    simp only [hce_def]
    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hX', hsum, mul_inv, Finset.prod_inv_distrib, inv_inv,
      Real.rpow_neg hX'.le, inv_inv, hXT, ← Real.rpow_mul (T_pos Tw i.1).le]
  obtain ⟨Cs, hCs⟩ := hs.2 M hM1 hM2
  set Q := |Cs| * 3 ^ O * 3 ^ M * D0 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hM0 : M₀ ≤ M := hM1.le
  have key : ∀ i : Fam Tw, ‖∑ r' ∈ Finset.Ioc (r + 1) n,
      G.E i r' (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i))‖ ≤ n * Q * (Tw.T i.1)⁻¹ := by
    intro i
    have hs1 : 1 ≤ Tw.T i.1 := le_trans (one_le_pow₀ (by norm_num)) (T_ge Tw i.1)
    have hX1 : 1 ≤ (W0 T Tw n gc).X i := by
      show 1 ≤ Tw.T i.1 ^ (2 * n + 1)
      exact one_le_pow₀ hs1
    have hY1 : 1 ≤ Ytr T Tw n gc r i := Real.one_le_rpow hX1 (by positivity)
    have hY : 0 < Ytr T Tw n gc r i := by linarith
    have hl1 : 1 ≤ 3 * Ytr T Tw n gc r i := by linarith
    have hmem := mem_core T Tw n gc hax i c.2.1 x K₀ hK hK0 (heps i) _ hY
    have hnr : (W0 T Tw n gc).integralLpNorm 2 (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) ≤
        D0 * Tw.T i.1 ^ (((2 * n + 1 : ℕ) : ℝ) * (2 * (r + 1))) := by
      refine nrm_le _ _ _ (by positivity) fun g => ?_
      refine (norm_testFunction_le T Tw n gc hax i c.2.1 x K₀ hK hK0 (ce i) (hce i) (hlow i) CA hCA _ hY g).trans
        (le_of_eq ?_)
      rw [hprod i, hyp120]
      convert (show c2 * (Cc * (I1 * ((Kp * Tw.T i.1 ^ (((2 * n + 1 : ℕ) : ℝ) * (2 * (r + 1)))) * CA))) =
        c2 * (Cc * (I1 * (Kp * CA))) * Tw.T i.1 ^ (((2 * n + 1 : ℕ) : ℝ) * (2 * (r + 1))) by ring) using 10
      all_goals (split_ifs <;> first | rfl | (exfalso; tauto))
    have hnr0 : 0 ≤ (W0 T Tw n gc).integralLpNorm 2 (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) := by
      unfold TowerWithFamilies.integralLpNorm
      exact Real.rpow_nonneg (integral_nonneg fun g => by positivity) _
    have hXeq : (W0 T Tw n gc).X i = Tw.T i.1 ^ (((2 * n + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]; rfl
    have hterm : ∀ r' ∈ Finset.Ioc (r + 1) n,
        ‖G.E i r' (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i))‖ ≤ Q * (Tw.T i.1)⁻¹ := by
      intro r' hr''
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hr''
      have hb1 := hCs i (3 * Ytr T Tw n gc r i) hl1 _ hmem r' (Finset.mem_Icc.2 ⟨by omega, h2⟩)
      have hf := final_bound r (Tw.T i.1) hs1 (((2 * n + 1 : ℕ) : ℝ)) ((W0 T Tw n gc).X i) (Ytr T Tw n gc r i)
        hXeq rfl ((r' : ℝ) * (((2 * n + 1 : ℕ) : ℝ) - r')) Cs O M D0 hD0
        (exponent_le_neg_one r n r' O M hn (by omega) h2 (by linarith)) _ hnr0 hnr
      rw [Real.rpow_neg_one] at hf
      exact hb1.trans hf
    calc _ ≤ ∑ r' ∈ Finset.Ioc (r + 1) n, ‖G.E i r' (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r' ∈ Finset.Ioc (r + 1) n, Q * (Tw.T i.1)⁻¹ := Finset.sum_le_sum hterm
      _ = (Finset.Ioc (r + 1) n).card * (Q * (Tw.T i.1)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * (Q * (Tw.T i.1)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hQ0 (inv_nonneg.2 (T_pos Tw i.1).le))
          rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le n (r + 1)
      _ = n * Q * (Tw.T i.1)⁻¹ := by ring
  refine squeeze_zero_norm key ?_
  have := (T_inv_tendsto Tw).const_mul ((n : ℝ) * Q)
  rw [mul_zero] at this
  exact this

end ArtinGaloisProofs.a12_s12
