import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.UniformBounds
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set NumberField
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

set_option maxHeartbeats 800000 in
theorem automorphic_configuration_measure_density (A : Ana) {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hk : BaseField k) (R r : ℕ)
    (hr : r < R) (Tw : Tower2 k) (n : ℕ) (hN : R < Tw.N) (M₀ M : ℝ) (hM1 : 1 ≤ M) (hM : M < 2 * M₀) (Ω : ConfigurationMeasure k)
    (hg : ∀ π : Form k, 1 ≤ (base T).rank π → (base T).rank π ≤ r + 1 → ∃ g, IsCompletedContinuation T Tw n gc π (2 * M₀) g ∧
      ∃ A A' : ℝ, ∀ u : ℂ, -1 ≤ u.re → u.re ≤ M → ‖g u‖ ≤ A * (1 + ‖u‖) ^ A')
    (c : Cf (base T) (r + 1)) (heq : InductionStepIdentity T Tw n gc c.2.1 M Ω) :
    ∃ g : Fin c.1 → ℂ → ℂ, (∀ a, IsCompletedContinuation T Tw n gc (c.2.1 a) (2 * M₀) (g a) ∧
      ∃ A A' : ℝ, ∀ u : ℂ, -1 ≤ u.re → u.re ≤ M → ‖g a u‖ ≤ A * (1 + ‖u‖) ^ A') ∧
    ∀ F : (Fin c.1 → ℝ) → ℂ, Continuous F → HasCompactSupport F → ∫ t, F t * Ω.d c.2.1 t ∂Ω.ν c.2.1 =
      ((2 * Real.pi : ℂ) ^ c.1.val)⁻¹ * ∫ t, F t * (∏ a, g a (line M t a) / line M t a *
        Apm (-1) (sh ((W0 T Tw n gc).dat (c.2.1 a)) (line M t a)) / ((W0 T Tw n gc).Res (c.2.1 a) : ℂ)) *
        ∏ a, ∏ b, if a < b then pfE (W0 T Tw n gc) (c.2.1 a, line M t a) (c.2.1 b, line M t b) else 1 := by
  set W := W0 T Tw n gc with hW
  set π := c.2.1 with hπ
  have hB : (base T).toPlaces.HasBoundedNormMultiplicity := A.pl k
  obtain ⟨A₀, hA₀⟩ := A.a4 k k' L K hS T hk
  obtain ⟨C4, -, h4all⟩ := hA₀ (max A₀ R) (le_max_left _ _)
  set c4 : Consts := ⟨max A₀ R, 0, C4⟩
  have h4 : W.A4 c4 := h4all 0 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  have hR4 : R ≤ c4.R := by
    show R ≤ 2 * max A₀ R + 1
    have := le_max_right A₀ R; omega
  have hrk : ∀ a, 1 ≤ (base T).rank (π a) ∧ (base T).rank (π a) ≤ r + 1 := by
    intro a
    refine ⟨(h4.rank _).1, ?_⟩
    have h2 := c.2.2
    rw [← h2]
    exact Finset.single_le_sum (f := fun b => (base T).rank (π b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  obtain ⟨hb41a, hb41b⟩ := A.b41 k k' L K hS T gc hk
  have hrR : ∀ a, (base T).rank (π a) ≤ R := fun a => by have := (hrk a).2; omega
  have hrS : ∀ a, (base T).rank (conjugateDualForm (π a)) ≤ R := fun a =>
    calc (base T).rank (conjugateDualForm (π a)) = (base T).rank (π a) := (hb41b (π a)).2.1
      _ ≤ R := hrR a
  have hcS : ∀ a, (base T).cond (conjugateDualForm (π a)) = (base T).cond (π a) := fun a => (hb41b (π a)).2.2.1
  obtain ⟨K₁, hK₁⟩ := hb41a R
  set Kd := max K₁ 0
  have hKd : 0 ≤ Kd := le_max_right _ _
  set θ := th R
  have hθ : 0 < θ := th_pos R
  have hθ1 : θ ≤ 1 := th_le_one R
  have hdat : ∀ ρ : Form k, (base T).rank ρ ≤ R → ∀ p, ‖W.dat ρ p‖ ≤ Kd * (nm p : ℝ) ^ (-θ) := by
    intro ρ hρ p
    refine le_trans (norm_off_le _ _ p) (le_trans (hK₁ ρ p hρ) ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hd : ∀ a p, ‖W.dat (π a) p‖ ≤ Kd * (nm p : ℝ) ^ (-θ) := fun a => hdat _ (hrR a)
  have hd' : ∀ a p, ‖W.dat ((base T).star (π a)) p‖ ≤ Kd * (nm p : ℝ) ^ (-θ) := fun a => hdat _ (hrS a)
  have hstar : ∀ a, W.dat ((base T).star (π a)) = st (W.dat (π a)) := by
    intro a
    show off W.S ((base T).dat (conjugateDualForm (π a))) = st (off W.S ((base T).dat (π a)))
    calc off W.S ((base T).dat (conjugateDualForm (π a))) = off W.S (st ((base T).dat (π a))) :=
          congrArg (off W.S) ((hb41b (π a)).2.2.2)
      _ = st (off W.S ((base T).dat (π a))) := ArtinGaloisProofs.A6Symm.off_st _ _
  obtain ⟨CL, hCL⟩ := A.l1 k k' L K hS T gc hk R
  obtain ⟨KL, hKL⟩ := hCL Tw n (2 * M) (by linarith)
  have hex : ∀ ρ ρ' : Form k, (base T).rank ρ ≤ R → (base T).rank ρ' ≤ R → IsEntireRankinSelbergExtension W ρ ρ' (DEz W ρ ρ') ∧
      ∀ z : ℂ, -(2 * M) ≤ z.re → z.re ≤ 1 →
        ‖DEz W ρ ρ' z‖ ≤ KL * ((base T).cond ρ * (base T).cond ρ' * (2 + ‖z‖)) ^ (CL * (2 * M)) := by
    intro ρ ρ' h1 h2
    obtain ⟨G, hG1, hG2⟩ := hKL ρ ρ' h1 h2
    rw [entireRankinSelberg_eq_of_extension W hG1]; exact ⟨hG1, hG2⟩
  have hDE1 : ∀ a b, IsEntireRankinSelbergExtension W ((base T).star (π a)) (π b) (DEz W ((base T).star (π a)) (π b)) :=
    fun a b => (hex _ _ (hrS a) (hrR b)).1
  have hDE2 : ∀ a b, IsEntireRankinSelbergExtension W (π a) ((base T).star (π b)) (DEz W (π a) ((base T).star (π b))) :=
    fun a b => (hex _ _ (hrR a) (hrS b)).1
  have hDE3 : ∀ a b, IsEntireRankinSelbergExtension W (π a) (π b) (DEz W (π a) (π b)) := fun a b => (hex _ _ (hrR a) (hrR b)).1
  have hRes : ∀ a, (W.Res (π a) : ℂ) ≠ 0 := fun a => Res_ne W h4 (le_trans (hrR a) hR4)
  have hnz : ∀ a b, a ≠ b → ∀ s : ℝ, DEz W (π a) (π b) (s * I) ≠ 0 := fun a b _ s =>
    entireRankinSelberg_ne_zero_imaginaryAxis W h4 (le_trans (hrR a) hR4) (le_trans (hrR b) hR4) (hDE3 a b) s
  set Q : ℝ := ∏ a, (base T).cond (π a)
  have hc1 : ∀ a, 1 ≤ (base T).cond (π a) := fun a => (h4.rank _).2
  have hcQ : ∀ a, (base T).cond (π a) ≤ Q := fun a => single_le_prod_univ_of_one_le (fun b => (base T).cond (π b)) hc1 a
  set E := CL * (2 * M)
  have hDb3 : ∀ a b (s : ℝ), ‖DEz W (π a) (π b) (s * I)‖ ≤ (|KL| * (2 * (Q * Q)) ^ |E|) * (1 + |s|) ^ |E| := by
    intro a b s
    have h1 := (hex _ _ (hrR a) (hrR b)).2 (s * I) (by simp; linarith) (by simp)
    have hn : ‖(s : ℂ) * I‖ = |s| := by simp
    rw [hn] at h1
    refine le_trans h1 (le_trans (cond_bound KL _ (Q * Q) 2 |s| E (by nlinarith [hc1 a, hc1 b])
      (mul_le_mul (hcQ a) (hcQ b) (by linarith [hc1 b]) (by linarith [hc1 a, hcQ a])) (abs_nonneg _) (by norm_num) le_rfl) ?_)
    rw [mul_assoc]
  have hDb : ∀ a b (z : ℂ), -2 * M ≤ z.re → z.re ≤ 2 → ‖DEz W ((base T).star (π a)) (π b) z‖ ≤
      (|KL| * (2 * (Q * Q)) ^ |E| + Real.exp (Kd * S0 (B := base T) Kd θ)) * (1 + ‖z‖) ^ (|E| + 1) := by
    intro a b z h1 h2
    have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have p1 : (1 + ‖z‖) ^ |E| ≤ (1 + ‖z‖) ^ (|E| + 1) := Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
    have p2 : (1 + ‖z‖) ≤ (1 + ‖z‖) ^ (|E| + 1) := by
      conv_lhs => rw [← Real.rpow_one (1 + ‖z‖)]
      exact Real.rpow_le_rpow_of_exponent_le hz1 (by linarith [abs_nonneg E])
    have hA0 : 0 ≤ |KL| * (2 * (Q * Q)) ^ |E| := by
      have : 0 ≤ Q := Finset.prod_nonneg fun a _ => le_trans zero_le_one (hc1 a)
      positivity
    by_cases hz : z.re ≤ 1
    · have hb := (hex _ _ (hrS a) (hrR b)).2 z (by linarith) hz
      rw [hcS a] at hb
      have hb2 := le_trans hb (cond_bound KL _ (Q * Q) 2 ‖z‖ E (by nlinarith [hc1 a, hc1 b])
        (mul_le_mul (hcQ a) (hcQ b) (by linarith [hc1 b]) (by linarith [hc1 a, hcQ a])) (norm_nonneg _) (by norm_num) le_rfl)
      calc ‖DEz W ((base T).star (π a)) (π b) z‖ ≤ |KL| * (2 * (Q * Q)) ^ |E| * (1 + ‖z‖) ^ |E| := hb2
        _ ≤ |KL| * (2 * (Q * Q)) ^ |E| * (1 + ‖z‖) ^ (|E| + 1) := mul_le_mul_of_nonneg_left p1 hA0
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (Kd * S0 (B := base T) Kd θ)])
            (by positivity)
    · push Not at hz
      have hz0 : 0 < z.re := by linarith
      have hv := (hDE1 a b).2 z hz0
      rw [hv, norm_mul]
      obtain ⟨x1, -, x3⟩ := tsum_sh_le hB hKd hθ (hd' a) (u := z) (by linarith)
      have hy : ∀ p, ‖st (W.dat (π b)) p‖ ≤ Kd := fun p => by
        unfold st; rw [Complex.norm_conj]
        exact le_trans (hd b _) (by have := rpow_neg_le_one hB (bar p) (y := θ) hθ.le; nlinarith)
      have he := norm_exp_pairing_le hB x1 hy x3 hKd
      have hf : ‖(if (base T).star (π a) = π b then z else 1 : ℂ)‖ ≤ 1 + ‖z‖ := by
        split
        · linarith
        · simp [norm_nonneg]
      calc ‖(if (base T).star (π a) = π b then z else 1 : ℂ)‖ * ‖D (sh (W.dat ((base T).star (π a))) z) (st (W.dat (π b)))‖
          ≤ (1 + ‖z‖) * Real.exp (Kd * S0 (B := base T) Kd θ) := mul_le_mul hf he (norm_nonneg _) (by positivity)
        _ ≤ (1 + ‖z‖) ^ (|E| + 1) * Real.exp (Kd * S0 (B := base T) Kd θ) :=
            mul_le_mul_of_nonneg_right p2 (Real.exp_pos _).le
        _ ≤ _ := by nlinarith [Real.exp_pos (Kd * S0 (B := base T) Kd θ), show 0 ≤ (1 + ‖z‖) ^ (|E| + 1) by positivity]
  obtain ⟨-, Aγ, Kγ, Jγ, hγ⟩ := A.epsG k k' L K hS T gc hk R Tw hN 2
  have hγd : ∀ a (z : ℂ), -3 < z.re → z.re < -1 + θ / 2 → DifferentiableAt ℂ (gam Tw (π a)) z := by
    intro a z h1 h2
    refine ((hγ (π a) (hrR a)).1).differentiableAt (IsOpen.mem_nhds (isOpen_lt Complex.continuous_re continuous_const) ?_)
    show z.re < th R
    linarith
  have hγb : ∀ a (z : ℂ), -2 ≤ z.re → z.re ≤ -1 → ‖gam Tw (π a) z‖ ≤ (|Kγ| * (2 * Q) ^ |Aγ|) * (1 + ‖z‖) ^ |Aγ| := by
    intro a z h1 h2
    have hb := (hγ (π a) (hrR a)).2.1 z h1 (by linarith [th_pos R])
    refine le_trans hb (le_trans (cond_bound Kγ _ Q 1 ‖z‖ Aγ (hc1 a) (hcQ a) (norm_nonneg _) le_rfl (by norm_num)) ?_)
    rw [mul_assoc]
  have hg' := fun a => hg (π a) (hrk a).1 (hrk a).2
  choose g hgC hgB using hg'
  obtain ⟨Cg, Ng, hNg, hgb⟩ := unif_bound {u : ℂ | -1 ≤ u.re ∧ u.re ≤ M} norm (fun u => norm_nonneg u)
    (fun a u => ‖g a u‖) fun a => by
      obtain ⟨A1, A2, hA⟩ := hgB a
      exact ⟨A1, A2, fun u hu => hA u hu.1 hu.2⟩
  refine ⟨g, fun a => ⟨hgC a, hgB a⟩, fun F hFc hFs => ?_⟩
  have hfin := Ω.fin c.1 π
  have := hfin.1
  exact configuration_measure_density W hB π hKd hθ hθ1 hd hd' hstar hDE1 hDE2 hDE3 hRes hnz _ |E| (abs_nonneg _) hDb3
    M (2 * M₀) hM1 hM _ (|E| + 1) (by positivity) hDb (fun a => gam Tw (π a)) hγd _ |Aγ| (abs_nonneg _) hγb
    g (fun a => (hgC a).1) (fun a u h1 h2 => (hgC a).2 u h1 h2) Cg Ng hNg (fun a u h1 h2 => hgb a u ⟨h1, h2⟩)
    (Ω.ν π) (Ω.d π) hfin.2.1 hfin.2.2 (fun x => by convert heq x <;> first | exact Iff.rfl | rfl) F hFc hFs

end ArtinGaloisProofs.a12_s4
