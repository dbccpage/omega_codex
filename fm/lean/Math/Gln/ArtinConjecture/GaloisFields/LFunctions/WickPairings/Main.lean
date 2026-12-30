import Gln.ArtinConjecture.GaloisFields.LFunctions.WickPairings.TruncatedMonomials
import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.SmoothCutoffTransforms
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Legs
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.IdlePieceBound

lemma pow_small {a : ℝ} (ha : 0 ≤ a) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, (a * Real.log T) ^ m ≤ T ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hε).def (inv_pos.2 (show (0 : ℝ) < a ^ m + 1 by positivity))
  obtain ⟨T₀, hT⟩ := eventually_atTop.1 h
  refine ⟨max T₀ 1, fun T hT' => ?_⟩
  have h1 : 1 ≤ T := le_trans (le_max_right _ _) hT'
  have := hT T (le_trans (le_max_left _ _) hT')
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg h1) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at this
  rw [mul_pow]
  have hT0 : 0 ≤ T ^ ε := Real.rpow_nonneg (by linarith) _
  calc a ^ m * Real.log T ^ m ≤ a ^ m * ((a ^ m + 1)⁻¹ * T ^ ε) := mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ 1 * T ^ ε := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hT0
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    _ = _ := one_mul _

lemma integrable_and_integral_norm_line_weight_le (hc : CutInt) : ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ b : ℝ, 0 < b →
    (Continuous fun t : ℝ => (b : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I)) ∧
    (Integrable fun t : ℝ => (b : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I)) ∧
    ∫ t : ℝ, ‖(b : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I)‖ ≤ b ^ σ * (K / σ) := by
  obtain ⟨K, hK0, hK⟩ := ArtinGaloisProofs.CutoffMomentBound.integral_norm_kk_line_le hc
  obtain ⟨G, hG, -, hk, -⟩ := hc.2
  refine ⟨K, hK0, fun σ h0 h1 b hb => ?_⟩
  have hre : ∀ t : ℝ, ((σ : ℂ) + t * I).re = σ := fun t => by simp
  have ck : Continuous fun t : ℝ => kk ((σ : ℂ) + t * I) := by
    simp only [fun t : ℝ => hk ((σ : ℂ) + t * I) (by rw [hre]; exact h0)]
    refine (hG.continuous.comp (by fun_prop)).div (by fun_prop) fun t ht => ?_
    have := congrArg Complex.re ht
    rw [hre] at this; simp at this; linarith
  have hn : ∀ t : ℝ, ‖(b : ℂ) ^ ((σ : ℂ) + t * I)‖ = b ^ σ := fun t => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hb, hre]
  have cb : Continuous fun t : ℝ => (b : ℂ) ^ ((σ : ℂ) + t * I) :=
    (by fun_prop : Continuous fun t : ℝ => (σ : ℂ) + t * I).const_cpow (Or.inl (by exact_mod_cast hb.ne'))
  refine ⟨cb.mul ck, (hK σ h0 h1).1.bdd_mul cb.aestronglyMeasurable (Eventually.of_forall fun t => (hn t).le), ?_⟩
  simp only [norm_mul, hn]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hK σ h0 h1).2 (by positivity)

end ArtinGaloisProofs.A6Legs

open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.IdlePieceBound ArtinGaloisProofs.A6Legs

theorem ArtinGalois.MeanValueTheory.legs_holds : ArtinGalois.MeanValueTheory.Legs := by
  rintro ⟨api, -, hcut, -, -, h61, -⟩ hmass hwick hhigh hcore hins c
  obtain ⟨f₁, hins⟩ := hins c
  obtain ⟨e₀, hcore⟩ := hcore c
  obtain ⟨C', hmass⟩ := hmass c
  set Cerr : ℝ := |C'| + (2 * c.A) * (|C'| + 1) + WickIntegrandExponent c + 1 with hCerr
  have hCerr0 : 0 ≤ Cerr := by rw [hCerr]; positivity
  refine ⟨max (max f₁ e₀) (max (2 * Cerr / c.ϑ) 0), fun e₁ he₁ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at he₁
  obtain ⟨⟨hf₁, he₀⟩, he₁', he₁0⟩ := he₁
  obtain ⟨f₂, hins⟩ := hins e₁ hf₁
  obtain ⟨e₀', hcore⟩ := hcore e₁ he₀
  refine ⟨max (max f₂ e₀') 0, fun e₂ he₂ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at he₂
  obtain ⟨⟨hf₂, he₀'⟩, he₂0⟩ := he₂
  obtain ⟨N₁, hins⟩ := hins e₂ hf₂
  obtain ⟨N₂, hcore⟩ := hcore e₂ he₀'
  obtain ⟨N₃, hhigh⟩ := hhigh c e₁ e₂ he₁0 he₂0
  refine ⟨max (max N₁ N₂) (max N₃ (⌈2 * e₁⌉₊ + 1)), fun B W hN hW nB ε hε => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩ := hN
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨Ki, Ti, hKi, hins⟩ := hins B W hN₁ hW nB
  obtain ⟨Kco, Tc, hKco, hcore⟩ := hcore B W hN₂ hW nB _ hε2
  obtain ⟨Kh, Th, hKh, hhigh⟩ := hhigh B W hN₃ hW nB
  obtain ⟨Km, Tm, hKm, hmass⟩ := hmass B W hW
  obtain ⟨⟨Ka, hKa⟩, h61b, -⟩ := h61 B c W hW nB
  obtain ⟨K61, T61, -, h61b⟩ := h61b 1 one_pos
  obtain ⟨K₂, hK₂, -⟩ := hW.a4.b41
  obtain ⟨K₁, hK₁⟩ := hW.a3.l32 (|Ka| + (2 * c.A + 1 : ℕ) * (c.R * (2 * |K₂|)))
  obtain ⟨Kk, hKk⟩ := hwick B c W hW.a3 hW.pl (|Ka| + (2 * c.A + 1 : ℕ) * (c.R * (2 * |K₂|))) nB
  obtain ⟨K0, hK0, hwt⟩ := integrable_and_integral_norm_line_weight_le hcut
  obtain ⟨Te, hTe⟩ := exists_env_of_large_T (W := W) (c := c) hW
  let aL : ℝ := (2 * c.A + 1 : ℕ) * (2 * c.R)
  have haL : 0 ≤ aL := by positivity
  obtain ⟨T1, hT1⟩ := pow_small haL (2 * nB + 1) hε2
  obtain ⟨T2, hT2⟩ := pow_small haL (2 * c.A + nB) one_pos
  obtain ⟨T3, hT3⟩ := pow_small haL (2 * nB) one_pos
  let p2 : ℝ := ‖(2 * Real.pi : ℂ)⁻¹‖
  let cw : ℝ := max 1 (p2 * Real.exp (4 * e₂) * K0)
  have hcw : 0 ≤ cw := le_trans zero_le_one (le_max_left _ _)
  let Ke : ℝ := Km * ((cw * Km + 1) ^ (2 * c.A) * |Kk|)
  let cI : ℝ := Real.exp (3 * ((W.N : ℝ) * (c.A - 1 : ℕ))) * K0
  refine ⟨Ki + p2 * (TermCountBound nB c.A * (cI * Kco + Kh) + cI * (2 ^ (2 * c.A) * Ke)),
    max (max (max Ti Tc) (max Th Tm)) (max (max T61 Te) (max (max T1 T2) (max T3 (Real.exp 4)))), by positivity,
    fun i hi a ha r₁ r₂ k hr => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨⟨hTi, hTc⟩, hTh, hTm⟩, ⟨hT61, hTe'⟩, ⟨hT1', hT2'⟩, hT3', h4⟩ := hi
  have he : Env W c i := hTe i hTe'
  have hT : 1 ≤ W.T i := by linarith [he.hT]
  have hT0 : 0 < W.T i := by linarith
  have hX : 1 ≤ W.X i := X_one (i := i) hW
  have hNpos : 0 < W.N := by omega
  have hTε : 1 ≤ W.T i ^ ε := Real.one_le_rpow hT hε.le
  by_cases hr₂ : r₂ ≤ 2 * c.A
  swap
  · rw [legSer_zero hW he hNpos (by omega)]
    simp only [TowerWithFamilies.E, Pi.zero_apply, mul_zero, Finset.sum_const_zero, norm_zero]
    positivity
  have hL4 : 4 ≤ W.𝓛 i := by
    have := Real.log_le_log (Real.exp_pos 4) h4
    rwa [Real.log_exp] at this
  have hιL : W.ι i * W.𝓛 i = 1 := by
    show 1 / W.𝓛 i * W.𝓛 i = 1
    rw [one_div, inv_mul_cancel₀ (by linarith : W.𝓛 i ≠ 0)]
  have hι4 : 4 * W.ι i ≤ 1 := by nlinarith [he.hi]
  have hLT : W.𝓛 i ≤ W.T i := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
  have eL : L0 W c i = aL * W.𝓛 i := by simp only [L0, aL]; ring
  have hL0 : 0 ≤ L0 W c i := by rw [eL]; exact mul_nonneg haL (by linarith)
  set Y : ℝ := W.T i ^ e₁ with hYdef
  set Z : ℝ := W.X i ^ (1 / 2 : ℝ) with hZdef
  have hY : 1 ≤ Y := Real.one_le_rpow hT he₁0
  have hYZ : Y ≤ Z := by
    rw [hZdef, X_rpow hW]
    refine Real.rpow_le_rpow_of_exponent_le hT ?_
    have h1 : 2 * e₁ ≤ (⌈2 * e₁⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * e₁⌉₊ + 1 : ℕ) : ℝ) ≤ W.N := by exact_mod_cast hN₄
    push_cast at h2
    linarith
  have hZX : Z ≤ W.X i ^ c.A := by
    rw [hZdef, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hX ?_
    have : (1 : ℝ) ≤ c.A := by exact_mod_cast hW.A1.1
    linarith
  obtain ⟨s1, s2, s3⟩ := h61b i hT61 a ha
  rw [one_mul] at s2 s3
  have hKa' : ∀ p, ‖a p‖ ≤ Ka * (nm p : ℝ) ^ (-c.ϑ) := hKa i a ha
  have piece : ∀ {lo hi : ℝ}, 0 ≤ lo → hi ≤ W.X i ^ c.A → Sm W c i Ka (part lo hi a) := fun h1 h2 =>
    small_part_of_normSq_le api.1 hW ha h1 h2 hKa' s1 s2 s3
  let a₀ := part 0 Y a
  let m := part Y Z a
  let l := part Z (W.X i ^ c.A) a
  let b := part Y (W.X i ^ c.A) a
  let U : Set (B.P → ℂ) := {m, l}
  have hv : UnshiftedWickData W c i Ka Y K₁ K₂ Kk nB a₀ U := by
    refine ⟨hW, api, he, hY, hK₂, fun f hf => (hK₁ i).1 f hf, fun Θ L hL hΘ hl => ?_,
      ⟨piece le_rfl (hYZ.trans hZX), fun p hp => (supp_part 0 Y a p hp).2⟩, ?_⟩
    · have h1 : (1 : ℝ) ≤ aL := by
        simp only [aL]
        norm_cast
        exact Nat.one_le_iff_ne_zero.2 (by simp [ArtinGalois.AW.Consts.R])
      exact hKk i Y (L0 W c i) Θ L hY (by rw [eL]; nlinarith) hL hΘ hl
    · rintro f (rfl | rfl)
      · exact ⟨piece (by linarith) hZX, fun p hp => (supp_part Y Z a p hp).1⟩
      · exact ⟨piece (by linarith) le_rfl, fun p hp => hYZ.trans_lt (supp_part Z _ a p hp).1⟩
  set Kn : ℝ := Km * W.T i ^ C' with hKndef
  set Kw : ℝ := p2 * (Real.exp (4 * e₂) * (K0 * W.𝓛 i)) with hKwdef
  have hKn : 0 ≤ Kn := by positivity
  obtain ⟨w1, w2, w3⟩ := hwt (4 * W.ι i) (by linarith [he.hi]) hι4 (W.T i ^ e₂) (by positivity)
  have hb4 : (W.T i ^ e₂) ^ (4 * W.ι i) = Real.exp (4 * e₂) := by
    rw [← Real.rpow_mul hT0.le, Real.rpow_def_of_pos hT0]
    congr 1
    calc W.𝓛 i * (e₂ * (4 * W.ι i)) = 4 * e₂ * (W.ι i * W.𝓛 i) := by ring
      _ = _ := by rw [hιL, mul_one]
  have hx : Cx W c i e₂ Kn Kw := by
    refine ⟨hW, he, hKn, fun Φ bb hΦ => ?_, w1, w2, ?_⟩
    · have := hmass i hTm (W.ι i) le_rfl (by linarith [he.hy, he.hi, show W.ι i ≤ c.y / 100 from he.hy]) Φ bb 0
        fun cf hcf => ⟨hΦ cf hcf, fun h => absurd h (Nat.not_lt_zero _)⟩
      simpa using this
    · refine mul_le_mul_of_nonneg_left (w3.trans ?_) (norm_nonneg _)
      rw [hb4]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [div_le_iff₀ (by linarith [he.hi])]
      nlinarith [he.hi]
  obtain ⟨-, w5, w6⟩ := hwt (3 * W.ι i) (by linarith [he.hi]) (by linarith [he.hi]) (W.X i ^ (c.A - 1)) (by positivity)
  set w : ℝ → ℂ := fun t => ((W.X i ^ (c.A - 1) : ℝ) : ℂ) ^ (((3 * W.ι i : ℝ) : ℂ) + t * I) *
    kk (((3 * W.ι i : ℝ) : ℂ) + t * I) with hwdef
  have hIw : ∫ t, ‖w t‖ ≤ cI * L0 W c i := by
    refine w6.trans ?_
    have e : (W.X i ^ (c.A - 1)) ^ (3 * W.ι i) = Real.exp (3 * ((W.N : ℝ) * (c.A - 1 : ℕ))) := by
      rw [← Real.rpow_natCast (W.X i), ← Real.rpow_mul (by linarith), X_rpow hW, Real.rpow_def_of_pos hT0]
      congr 1
      calc W.𝓛 i * ((W.N : ℝ) * (((c.A - 1 : ℕ) : ℝ) * (3 * W.ι i))) = 3 * ((W.N : ℝ) * (c.A - 1 : ℕ)) * (W.ι i * W.𝓛 i) := by ring
        _ = _ := by rw [hιL, mul_one]
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [div_le_iff₀ (by linarith [he.hi])]
    have : W.𝓛 i ≤ L0 W c i := hv.L1.1
    calc K0 = K0 * (W.ι i * W.𝓛 i) := by rw [hιL, mul_one]
      _ ≤ K0 * ((3 * W.ι i) * L0 W c i) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ this (by linarith) (by linarith [he.hi])) hK0
        linarith [he.hi]
      _ = _ := by ring
  have hKe : ∀ q ≤ 2 * c.A, Kn * ((Kw * Kn) ^ q * (b0 W c i * (|Kk| * L0 W c i ^ nB * Y ^ (-c.ϑ / 2)))) ≤ Ke := by
    intro q hq
    have hTq : 1 ≤ W.T i ^ (|C'| + 1) := Real.one_le_rpow hT (by positivity)
    have hC : W.T i ^ C' ≤ W.T i ^ |C'| := Real.rpow_le_rpow_of_exponent_le hT (le_abs_self _)
    have hKn' : Kn ≤ Km * W.T i ^ |C'| := mul_le_mul_of_nonneg_left hC hKm.le
    have hKw' : Kw ≤ cw * W.T i := by
      calc Kw = p2 * Real.exp (4 * e₂) * K0 * W.𝓛 i := by rw [hKwdef]; ring
        _ ≤ cw * W.T i := mul_le_mul (le_max_right _ _) hLT (by linarith) hcw
    have hKw0 : 0 ≤ Kw := by
      have : 0 ≤ W.𝓛 i := by linarith
      positivity
    have hq' : (Kw * Kn) ^ q ≤ (cw * Km + 1) ^ (2 * c.A) * W.T i ^ ((2 * c.A : ℝ) * (|C'| + 1)) := by
      calc (Kw * Kn) ^ q ≤ ((cw * Km + 1) * W.T i ^ (|C'| + 1)) ^ q := by
            refine pow_le_pow_left₀ (mul_nonneg hKw0 hKn) ?_ q
            calc Kw * Kn ≤ (cw * W.T i) * (Km * W.T i ^ |C'|) := mul_le_mul hKw' hKn' hKn (by positivity)
              _ = cw * Km * W.T i ^ (|C'| + 1) := by rw [Real.rpow_add hT0, Real.rpow_one]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ ((cw * Km + 1) * W.T i ^ (|C'| + 1)) ^ (2 * c.A) :=
            pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by nlinarith) hTq) hq
        _ = _ := by rw [mul_pow, ← Real.rpow_natCast (W.T i ^ (|C'| + 1)), ← Real.rpow_mul hT0.le]; push_cast; ring_nf
    have hb : b0 W c i * L0 W c i ^ nB ≤ W.T i ^ ((WickIntegrandExponent c : ℝ) + 1) := by
      rw [b0, mul_assoc, ← pow_add, eL, Real.rpow_add hT0, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (hT2 _ hT2') (by positivity)
    have hY' : Y ^ (-c.ϑ / 2) ≤ W.T i ^ (-Cerr) := by
      rw [hYdef, ← Real.rpow_mul hT0.le]
      refine Real.rpow_le_rpow_of_exponent_le hT ?_
      have := (div_le_iff₀ (th_pos (c := c))).1 he₁'
      linarith
    have hb0 : 0 ≤ b0 W c i * L0 W c i ^ nB := by unfold b0; positivity
    calc Kn * ((Kw * Kn) ^ q * (b0 W c i * (|Kk| * L0 W c i ^ nB * Y ^ (-c.ϑ / 2))))
        = Kn * ((Kw * Kn) ^ q * ((b0 W c i * L0 W c i ^ nB) * Y ^ (-c.ϑ / 2))) * |Kk| := by ring
      _ ≤ (Km * W.T i ^ |C'|) * (((cw * Km + 1) ^ (2 * c.A) * W.T i ^ ((2 * c.A : ℝ) * (|C'| + 1))) *
            (W.T i ^ ((WickIntegrandExponent c : ℝ) + 1) * W.T i ^ (-Cerr))) * |Kk| := by
          gcongr
      _ = Ke * (W.T i ^ |C'| * (W.T i ^ ((2 * c.A : ℝ) * (|C'| + 1)) * (W.T i ^ ((WickIntegrandExponent c : ℝ) + 1) * W.T i ^ (-Cerr)))) := by
          simp only [Ke]; ring
      _ = Ke := by
          simp only [← Real.rpow_add hT0]
          rw [show |C'| + ((2 * c.A : ℝ) * (|C'| + 1) + ((WickIntegrandExponent c : ℝ) + 1 + -Cerr)) = 0 by rw [hCerr]; ring,
            Real.rpow_zero, mul_one]
  have hvK : UnshiftedWickData W c i Ka Y (max K₁ 0) K₂ |Kk| nB a₀ U :=
    { hv with
      h1 := fun f hf => (hv.h1 f hf).trans (le_max_left _ _)
      hW := fun Θ L h1 h2 h3 => (hv.hW Θ L h1 h2 h3).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)) }
  have hTs : ∀ {f : B.P → ℂ}, Tame W c i nB f → ∀ t : ℝ, Tame W c i nB (sh f (((3 * W.ι i : ℝ) : ℂ) + t * I)) :=
    fun hf t => ArtinGaloisProofs.CutoffMomentBound.tame_sh api.1 hW.pl hf (by simp [he.hi.le])
  have hsrc : ∀ p, Y < nm p → a₀ p = 0 := fun p hp => if_neg fun h => absurd h.2 (not_le.2 hp)
  have legs0 : ∀ (med : List (B.P → ℂ)) (r : ℕ) (lg : Fin r → B.P → ℂ), med.length ≤ r₁ → r ≤ r₂ →
      (∀ f ∈ med, f = m) → (∀ j, lg j = l) → ArtinGalois.LabelledConfigurationBounds.Legs W c i nB e₁ a₀ med lg :=
    fun med r lg h1 h2 h3 h4 => ⟨h2.trans hr₂, by omega, ⟨tame_piece ha _ _, hsrc⟩,
      fun f hf => (h3 f hf).symm ▸ ⟨tame_piece ha _ _, supp_part _ _ _⟩,
      fun j => (h4 j).symm ▸ ⟨tame_piece ha _ _, supp_part _ _ _⟩⟩
  have hcT : 0 ≤ Kco * W.T i ^ (ε / 2) := by positivity
  have main := line_bound hx hvK (b := b) (m := m) (l := l) (piece (by linarith) le_rfl) (Or.inl rfl) (Or.inr rfl)
    hr hr₂ w5 (le_max_right _ _) (abs_nonneg _) (Kc := Kco * W.T i ^ (ε / 2)) (Kh := Kh) (Ke := Ke) hcT
    (by rw [eL]; exact (hT3 _ hT3').trans_eq (Real.rpow_one _)) hKe
    (fun t med r lg h1 h2 h3 h4 => by
      intro u
      refine hcore i hTc _ _ r _ ⟨h2.trans hr₂, by rw [List.length_map]; omega, ⟨hTs (tame_piece ha _ _) t, fun p hp => by
        simp [sh, hsrc p hp]⟩, fun f hf => ?_, fun j => ?_⟩
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        exact (h3 g hg).symm ▸ ⟨hTs (tame_piece ha _ _) t, supp_sh (supp_part _ _ _) _⟩
      · dsimp only; rw [h4 j]; exact ⟨hTs (tame_piece ha _ _) t, supp_sh (supp_part _ _ _) _⟩)
    (fun med r lg h1 h2 h3 h4 g hg hg' => hhigh i hTh a₀ med r lg (legs0 med r lg h1 h2 h3 h4) g hg hg')
  have hL : L0 W c i * L0 W c i ^ (2 * nB) ≤ W.T i ^ (ε / 2) := by
    rw [← pow_succ', eL]; exact hT1 _ hT1'
  have hI : (∫ t, ‖w t‖) * L0 W c i ^ (2 * nB) ≤ cI * W.T i ^ (ε / 2) := by
    refine (mul_le_mul_of_nonneg_right hIw (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  have hεε : W.T i ^ (ε / 2) * W.T i ^ (ε / 2) = W.T i ^ ε := by rw [← Real.rpow_add hT0]; ring_nf
  have hεh : W.T i ^ (ε / 2) ≤ W.T i ^ ε := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have hKe0 : 0 ≤ Ke := by positivity
  have hin := hins i hTi a ha r₁ r₂ k hr
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hin (le_of_eq_of_le (norm_mul _ _)
    (mul_le_mul_of_nonneg_left main (norm_nonneg _)))).trans ?_)
  have q1 : (∫ t, ‖w t‖) * L0 W c i ^ (2 * nB) * (Kco * W.T i ^ (ε / 2)) ≤ cI * Kco * W.T i ^ ε := by
    calc _ ≤ (cI * W.T i ^ (ε / 2)) * (Kco * W.T i ^ (ε / 2)) := mul_le_mul_of_nonneg_right hI hcT
      _ = _ := by rw [← hεε]; ring
  have q2 : (∫ t, ‖w t‖) * L0 W c i ^ (2 * nB) * (2 ^ (2 * c.A) * Ke) ≤ cI * (2 ^ (2 * c.A) * Ke) * W.T i ^ ε := by
    calc _ ≤ (cI * W.T i ^ ε) * (2 ^ (2 * c.A) * Ke) :=
          mul_le_mul_of_nonneg_right (hI.trans (mul_le_mul_of_nonneg_left hεh (by positivity))) (by positivity)
      _ = _ := by ring
  have q3 : Ki ≤ Ki * W.T i ^ ε := le_mul_of_one_le_right hKi.le hTε
  have q4 : Kh ≤ Kh * W.T i ^ ε := le_mul_of_one_le_right hKh.le hTε
  calc _ ≤ Ki * W.T i ^ ε + p2 * ((TermCountBound nB c.A : ℝ) * (cI * Kco * W.T i ^ ε + Kh * W.T i ^ ε) +
        cI * (2 ^ (2 * c.A) * Ke) * W.T i ^ ε) :=
        add_le_add q3 (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add q1 q4) (Nat.cast_nonneg _)) q2) (norm_nonneg _))
    _ = _ := by ring
