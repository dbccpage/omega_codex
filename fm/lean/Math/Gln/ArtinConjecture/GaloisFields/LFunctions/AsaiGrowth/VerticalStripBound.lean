import Gln.Functoriality.SmallRank.LFunctions.Asai.FamilyIntegral
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.a12_as
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open RankinSelbergTheory.D (IsSmallAgainstPowers)
open CyclicBaseChange.A.FlickerIntegralFamily

def JFg : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP (μ₁ : Measure (G1 K (Fin n))) D₁
  (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [SFinite ν]
  (F : Y → G K n → ℂ) (Φ : Y → AdelicRowVector K (Fin n) → ℂ) (z : ℂ) (L : ℕ), 0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → μ₁.IsHaarMeasure →
  SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ → 0 < L → z.re = 0 → (Continuous fun p : Y × G K n => F p.1 p.2) →
  (Continuous fun p : Y × AdelicRowVector K (Fin n) => Φ p.1 p.2) → (∀ y γ g, F y (rationalToAdelicGL₄ K _ γ * g) = F y g) →
  (∀ y (τ : ℝ) g, F y (scA (aI τ) * g) = Complex.exp (z * τ) * F y g) → (∀ y, RapidDecayWithFourier (Φ y) ∧ Φ y 0 = 0) →
  (∀ k : ℕ, ∃ α β : Y → ℝ, Integrable (fun y => β y * α y) ν ∧ ∀ y, (∀ g, ‖F y g‖ ≤ β y * m1 g ^ k) ∧
    Bd L k (α y) (Φ y) ∧ Bd L k (α y) (FT (Φ y))) →
  ∃ I : ℂ → ℂ, Differentiable ℂ I ∧ (∀ s : ℂ, 1 < s.re →
      IntegrableOn (fun g => (∫ y, F y g * Φ y (lr g) ∂ν) * (ad g : ℂ) ^ s) DP μ ∧
      I s = (nd K (Fin n) * (s - 1) + z) * ∫ g in DP, (∫ y, F y g * Φ y (lr g) ∂ν) * (ad g : ℂ) ^ s ∂μ) ∧
    ((∀ y, ∫ g in D₁, F y g.1 ∂μ₁ = 0) → I (1 - z / nd K (Fin n)) = 0) ∧
    ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖I s‖ ≤ C * (1 + ‖s‖)

theorem jFg : JFg := by
  intro K _ _ n μ DP μ₁ D₁ Y _ _ _ _ ν _ F Φ z L hn hμ hP hμ₁ hD₁ hL hz Fc Φc Fi Fa hΦ hb
  have : NeZero n := ⟨hn.ne'⟩
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ EqualRankIntegral.gSig
  obtain ⟨c, c0, hc⟩ := RankinSelbergTheory.D.split μ μ₁
  obtain ⟨hD, hc⟩ := hc D₁ hD₁
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D₁ hμ₁ hD₁).1
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  have nc : (nd K (Fin n) : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  choose α β αi hb using hb
  have m1p : ∀ g : G K n, 0 < m1 g := KirillovKernel.m1_pos
  have m1l : ∀ g : G K n, m1 g ≤ 1 := fun g => min_le_left _ _
  have β0 : ∀ k y, 0 ≤ β k y := fun k y => by
    have := (norm_nonneg _).trans ((hb k y).1 1)
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (pow_pos (m1p 1) k)
  have Fn : ∀ k y g, ‖F y g‖ ≤ β k y := fun k y g =>
    ((hb k y).1 g).trans (mul_le_of_le_one_right (β0 k y) (pow_le_one₀ (m1p g).le (m1l g)))
  have Fcy : ∀ y, Continuous (F y) := fun y => Fc.comp (continuous_const.prodMk continuous_id)
  have Fb : ∀ y, ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers (F y) r M := fun y r r0 => ⟨_, growthBound_of_norm_le_pow (hb ⌈r⌉₊ y).1 r0 (Nat.le_ceil r)⟩
  let H := fun y s => CompletedFlickerIntegral D₁ μ₁ c (F y) (Φ y) z s
  have He : ∀ y s, 1 < s.re → H y s = (nd K (Fin n) * (s - 1) + z) * ∫ g in DP, F y g * (Φ y (lr g) * (ad g : ℂ) ^ s) ∂μ :=
    fun y s hs => HH_eq_mul_integral hD hc fin hP (Fcy y) (Fi y) hz (Fa y) (Fb y) (Fn 0 y) (hΦ y).1 (hΦ y).2 hs
  have cn : ∀ s : ℂ, Continuous fun p : Y × G K n => F p.1 p.2 * (Φ p.1 (lr p.2) * (ad p.2 : ℂ) ^ s) := fun s =>
    Fc.mul ((Φc.comp (continuous_fst.prodMk (C2.lr_cont.comp continuous_snd))).mul ((EqualRankIntegral.ad_cpow_cont s).comp continuous_snd))
  have hm : ∀ s : ℂ, 1 < s.re → Measurable fun y => H y s := fun s hs => by
    have e : (fun y => H y s) = fun y => (nd K (Fin n) * (s - 1) + z) * ∫ g in DP, F y g * (Φ y (lr g) * (ad g : ℂ) ^ s) ∂μ :=
      funext fun y => He y s hs
    rw [e]
    exact (StronglyMeasurable.integral_prod_right (f := fun y g => F y g * (Φ y (lr g) * (ad g : ℂ) ^ s))
      (cn s).stronglyMeasurable).measurable.const_mul _
  have fub : ∀ s : ℂ, 1 < s.re → Integrable (fun p : Y × G K n => F p.1 p.2 * (Φ p.1 (lr p.2) * (ad p.2 : ℂ) ^ s))
      (ν.prod (μ.restrict DP)) := fun s hs => by
    obtain ⟨N, hN⟩ := KirillovKernel.fin_int hP hL hs
    have m : Measurable fun g : G K n => KirillovKernel.mF N g * (((wt L N (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (s.re : ℂ)) :=
      (KirillovKernel.measurable_mF N).mul ((Complex.measurable_ofReal.comp (C2.wt_meas L N)).mul (EqualRankIntegral.ad_cpow_cont _).measurable)
    have i : Integrable (fun g : G K n => KirillovKernel.mF N g * (((wt L N (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (s.re : ℂ))) (μ.restrict DP) :=
      ⟨m.aestronglyMeasurable, hN⟩
    refine ((αi N).mul_prod i.norm).mono' (cn s).aestronglyMeasurable (.of_forall fun p => ?_)
    have a := (hb N p.1).1 p.2
    have b := (hb N p.1).2.1.le (lr p.2)
    have a0 : 0 ≤ ad p.2 ^ s.re := (Real.rpow_pos_of_pos (RankinSelbergTheory.ad_pos p.2) _).le
    rw [norm_mul, norm_mul, norm_mul, norm_mul, KirillovKernel.norm_mF_eq_pow, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _),
      EqualRankIntegral.norm_cpow_ad, EqualRankIntegral.norm_cpow_ad, Complex.ofReal_re]
    calc _ ≤ (β N p.1 * m1 p.2 ^ N) * ((α N p.1 * wt L N (lr p.2)) * ad p.2 ^ s.re) :=
          mul_le_mul a (mul_le_mul_of_nonneg_right b a0) (mul_nonneg (norm_nonneg _) a0) ((norm_nonneg _).trans a)
      _ = _ := by ring
  have hbd2 : ∀ a b : ℝ, ∃ k : ℕ, ∀ y (s : ℂ), a ≤ s.re → s.re ≤ b → ‖H y s‖ ≤ (β k y * α k y) *
      (((c : ℝ) * μ₁.real D₁) * (‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * (2 * cT K (Fin n) k * L ^ (k : ℝ)) + 1)) := fun a b => by
    obtain ⟨k, hk⟩ := exists_nat_ge (nd K (Fin n) * (|a| + |b| + 1) + 2)
    have a0 := abs_nonneg a; have a1 := neg_abs_le a; have b0 := abs_nonneg b; have b1 := le_abs_self b
    refine ⟨k, fun y s h1 h2 => ?_⟩
    have := norm_HH_le (c := c) fin hL (r := k) (M := β k y) (A := α k y) ?_ (hb k y).2.1 (hb k y).2.2
      (growthBound_of_norm_le_pow (hb k y).1 k.cast_nonneg le_rfl) (Fn k y) hz (s := s) ?_ ?_
    · simpa [mul_assoc] using this
    · nlinarith
    · nlinarith
    · nlinarith
  have hbd : ∀ a b : ℝ, ∃ (g : Y → ℝ) (P : ℂ → ℝ), Integrable g ν ∧ (∀ y, 0 ≤ g y) ∧ Continuous P ∧
      ∀ y (s : ℂ), a ≤ s.re → s.re ≤ b → ‖H y s‖ ≤ g y * P s := fun a b => by
    obtain ⟨k, hk⟩ := hbd2 a b
    exact ⟨fun y => β k y * α k y, fun s => ((c : ℝ) * μ₁.real D₁) * (‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ *
      (2 * cT K (Fin n) k * L ^ (k : ℝ)) + 1), αi k, fun y => mul_nonneg (β0 k y) (hb k y).2.1.nonneg, by fun_prop, hk⟩
  refine ⟨fun s => ∫ y, H y s ∂ν, EqualRankIntegral.int_ent (fun y => differentiable_HH fin (Fcy y) hz (Fb y) (hΦ y).1) hm hbd, fun s hs => ?_,
    fun h0 => ?_, fun a b => ?_⟩
  · have ii := fub s hs
    have e : ∀ g, (∫ y, F y g * (Φ y (lr g) * (ad g : ℂ) ^ s) ∂ν) = (∫ y, F y g * Φ y (lr g) ∂ν) * (ad g : ℂ) ^ s := fun g => by
      rw [← integral_mul_const]; simp only [mul_assoc]
    constructor
    · refine ii.swap.integral_prod_left.congr (Eventually.of_forall fun g => ?_)
      exact e g
    · show ∫ y, H y s ∂ν = _
      rw [integral_congr_ae (.of_forall fun y => He y s hs), integral_const_mul,
        integral_integral_swap (f := fun y g => F y g * (Φ y (lr g) * (ad g : ℂ) ^ s)) ii]
      congr 1
      exact integral_congr_ae (.of_forall e)
  · show ∫ y, H y _ ∂ν = 0
    have e : (nd K (Fin n) : ℂ) * ((1 - z / nd K (Fin n)) - 1) + z = 0 := by field_simp; ring
    have : ∀ y, H y (1 - z / nd K (Fin n)) = 0 := fun y => by
      simp only [H, CyclicBaseChange.A.FlickerIntegralFamily.CompletedFlickerIntegral, e, zero_mul, h0 y, mul_zero, add_zero]
    simp [this]
  · obtain ⟨k, hk⟩ := hbd2 a b
    set X : ℝ := 2 * cT K (Fin n) k * L ^ (k : ℝ) with hXd
    set c₀ : ℝ := (c : ℝ) * μ₁.real D₁ with hc₀
    set B : ℝ := ∫ y, β k y * α k y ∂ν with hB
    have hc0 : 0 ≤ c₀ := by positivity
    have hB0 : 0 ≤ B := integral_nonneg fun y => mul_nonneg (β0 k y) (hb k y).2.1.nonneg
    refine ⟨B * (c₀ * (((nd K (Fin n) : ℝ) + ‖z‖) * |X| + 1 + (nd K (Fin n) : ℝ) * |X|)), fun s h1 h2 => ?_⟩
    have hP : ∀ y, ‖H y s‖ ≤ (β k y * α k y) * (c₀ * (‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * X + 1)) := fun y => hk y s h1 h2
    have hint : ‖∫ y, H y s ∂ν‖ ≤ ∫ y, (β k y * α k y) * (c₀ * (‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * X + 1)) ∂ν :=
      norm_integral_le_of_norm_le ((αi k).mul_const _) (.of_forall hP)
    rw [integral_mul_const] at hint
    have hn1 : ‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ ≤ (nd K (Fin n) : ℝ) * ‖s‖ + (nd K (Fin n) : ℝ) + ‖z‖ := by
      calc ‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ ≤ ‖(nd K (Fin n) : ℂ) * (s - 1)‖ + ‖z‖ := norm_add_le _ _
        _ ≤ (nd K (Fin n) : ℝ) * (‖s‖ + 1) + ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg n0.le]
            gcongr
            calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = ‖s‖ + 1 := by simp
        _ = _ := by ring
    have hPs : c₀ * (‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * X + 1) ≤
        c₀ * (((nd K (Fin n) : ℝ) + ‖z‖) * |X| + 1 + (nd K (Fin n) : ℝ) * |X|) * (1 + ‖s‖) := by
      have hs0 := norm_nonneg s
      have hX1 : ‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * X ≤ ((nd K (Fin n) : ℝ) * ‖s‖ + (nd K (Fin n) : ℝ) + ‖z‖) * |X| :=
        (le_abs_self _).trans (by rw [abs_mul, abs_norm]; exact mul_le_mul_of_nonneg_right hn1 (abs_nonneg _))
      have hnd : (0 : ℝ) ≤ (nd K (Fin n) : ℝ) := by positivity
      have hz0 := norm_nonneg z
      have hXa := abs_nonneg X
      calc c₀ * (‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * X + 1) ≤
            c₀ * ((((nd K (Fin n) : ℝ) + ‖z‖) * |X| + 1 + (nd K (Fin n) : ℝ) * |X|) * (1 + ‖s‖)) := by
            apply mul_le_mul_of_nonneg_left _ hc0
            nlinarith [mul_nonneg hnd hXa, mul_nonneg hz0 hXa, mul_nonneg (mul_nonneg hnd hXa) hs0,
              mul_nonneg (mul_nonneg hz0 hXa) hs0]
        _ = _ := by ring
    calc ‖∫ y, H y s ∂ν‖ ≤ B * (c₀ * (‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * X + 1)) := hint
      _ ≤ B * (c₀ * (((nd K (Fin n) : ℝ) + ‖z‖) * |X| + 1 + (nd K (Fin n) : ℝ) * |X|) * (1 + ‖s‖)) :=
          mul_le_mul_of_nonneg_left hPs hB0
      _ = _ := by ring

end ArtinGaloisProofs.a12_as
