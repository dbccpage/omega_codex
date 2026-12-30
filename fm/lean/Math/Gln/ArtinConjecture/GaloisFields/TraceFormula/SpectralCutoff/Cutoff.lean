import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.MeanOnLine
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem chi_w (gc' : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : ArtinGalois.PW.WeightMassData T Tw) :
    (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).χ = (W0 T Tw n gc').χ := rfl

theorem nuT_succ_eq_sum_truncated_integrals (mm : ∀ i, ArtinGalois.PW.Mem Tw i → ℝ) (c : Consts) (i : ArtinGalois.PW.Fam Tw) (f : (W0 T Tw n gc).K → ℂ)
    (P : Finset (ArtinGalois.PW.base T).Form) (hP : ∀ x, (W0 T Tw n gc).Pool c i x ↔ x ∈ P) (m : ℕ) :
    nuT (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc mm)) c i c.y
        (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc mm)).placewiseMean i f
          ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc mm)).J cf)) (m + 1) =
      ∑ π ∈ (Fintype.piFinset fun _ : Fin (m + 1) => P) with ∑ a, (ArtinGalois.PW.base T).rank (π a) ≤ c.R,
        truncatedConfigurationIntegral T Tw n gc c i f (m + 1) π := by
  unfold nuT
  rw [nu_fin (ArtinGalois.PW.base T).rank P ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc mm)).Pool c i) hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold truncatedConfigurationIntegral wt
  congr 1
  refine congrArg _ (funext fun t => ?_)
  rw [Finset.prod_mul_distrib]
  calc _ = (∏ a, om T Tw n gc i (π a) (c.y + t a * I)) *
        (∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (π a, c.y + t a * I) (π b, c.y + t b * I) else 1) *
        (∏ a, (W0 T Tw n gc).χ c i (c.y + t a * I)) *
        (W0 T Tw n gc).placewiseMean i f ((W0 T Tw n gc).J (List.ofFn fun a => (π a, c.y + t a * I))) := by
        rw [pairFactor_eq T Tw n gc gc, worldOfWeightMass_weight_eq T Tw n gc, chi_w T Tw n gc gc, worldOfWeightMass_mean_eq T Tw n gc gc, J_w T Tw n gc gc]
        ring
    _ = _ := rfl
end

set_option maxHeartbeats 800000 in
theorem pCut_of (hB : QBad) (hM : QMean) (hC : QCont) (hF : QFin) : PCut := by
  intro hH k k' L K _ _ _ _ hS T hb gc₀ A hA η hη Cg
  obtain ⟨hrk, hfinQ⟩ := hF hH k k' L K hS T hb
  obtain ⟨C₀, hC₀, hBad⟩ := hB hH k k' L K hS T hb A hA
  obtain ⟨n₂, hBad⟩ := hBad C₀ le_rfl
  obtain ⟨n₃, hMeanStatement⟩ := hM hH k k' L K hS T hb A hA
  obtain ⟨n₄, hCont⟩ := hC hH k k' L K hS T hb A hA
  obtain ⟨-, hP8⟩ := hH.2 (2 * A + 1) (2 * A + 1) le_rfl k k' L K hS T gc₀ hb
  obtain ⟨C', n₁, hP8⟩ := hP8 η hη Cg 0
  refine ⟨C₀, hC₀, max (max n₁ n₂) (max n₃ n₄), ?_⟩
  intro n hn O
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : n₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨M₁, hP8⟩ := hP8 n hn1 O
  refine ⟨M₁, ?_⟩
  intro M₀ hM₀
  obtain ⟨g₀, hP8⟩ := hP8 M₀ hM₀
  refine ⟨g₀, ?_⟩
  intro Tw hN hgap hU G hsp hL mm gc C
  have hP8 := hP8 Tw hN hgap hU G hsp hL
  obtain ⟨KB, TB, hBad⟩ := hBad n hn2 Tw hN gc
  obtain ⟨KM, TM, hMeanStatement⟩ := hMeanStatement n hn3 Tw hN gc
  have hCont := hCont n hn4 Tw hN gc
  set c : Consts := ⟨A, C₀, C⟩ with hc
  have hcR : c.R = 2 * A + 1 := rfl
  have hK : ∀ r ∈ Finset.Icc 1 (2 * A + 1), ∃ K₁ : ℝ, ∀ i : ArtinGalois.PW.Fam Tw,
      ∑' c' : Cf (ArtinGalois.PW.base T) r, ∫⁻ t, ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖ ≤
        ENNReal.ofReal (K₁ * Tw.T i.1 ^ C' * (W0 T Tw n gc₀).X i ^ (-(r * c.y))) := by
    intro r hr
    obtain ⟨K₁, hK₁⟩ := (hP8 r hr).2.1 (th (2 * A + 1) / 20) (by simp)
    refine ⟨K₁, fun i => ?_⟩
    have := hK₁ i
    simp only [Real.rpow_zero, one_mul] at this
    exact this
  choose! K1 hK1 using hK
  set B₀ := Real.exp (c.y ^ 2) with hB₀
  have hB1 : 1 ≤ B₀ := Real.one_le_exp (by positivity)
  set SK : ℝ := ∑ r ∈ Finset.Icc 1 (2 * A + 1), |K1 r| with hSK
  have hSK0 : 0 ≤ SK := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set s : ℝ := C' + ((2 * n + 1 : ℕ) : ℝ) * (3 * A) with hs
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (1 / 2) (by norm_num)).eventually (Iic_mem_nhds one_pos))
  set K₂ : ℝ := |KM| * ((2 * A + 1 : ℕ) * B₀ ^ (2 * A + 1) * (B₀ * Real.sqrt 2) * SK +
    (2 * A + 1 : ℕ) * (1 + B₀ ^ (2 * A + 1)) * |KB|) + 1 with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨K₂, max (max TB TM) (max T₁ 1), hK₂0, ?_⟩
  intro i hTi f hf
  set Tt := Tw.T i.1 with hTt
  have hTi' : max (max TB TM) (max T₁ 1) ≤ Tt := hTi
  have hTt1 : 1 ≤ Tt := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTi'
  have hTB : TB ≤ Tt := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTi'
  have hTM : TM ≤ Tt := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTi'
  have hT1 : T₁ ≤ Tt := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTi'
  have hXeq : (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc mm)).X i = Tw.X i.1 := X_w T Tw n gc _ i hN
  set X := Tw.X i.1 with hXdef
  have hXT : X = Tt ^ ((2 * n + 1 : ℕ) : ℝ) := by
    rw [hXdef]; show Tw.T i.1 ^ Tw.N = _; rw [hN, Real.rpow_natCast]
  have hX1 : 1 ≤ X := by rw [hXT]; exact Real.one_le_rpow hTt1 (by positivity)
  have hX0 : 0 < X := by linarith
  have hXw0 : (W0 T Tw n gc₀).X i = X := X_w T Tw n gc₀ ⟨fun _ _ _ => 0, fun _ _ => 0⟩ i hN
  have hf' : f ∈ (W0 T Tw n gc).LenK i (X ^ A) := by rw [← hXeq]; exact hf
  have hMi := hMeanStatement i hTM f hf'
  have hnrm0 : 0 ≤ (W0 T Tw n gc).integralLpNorm 2 f := by
    unfold TowerWithFamilies.integralLpNorm; exact Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  set S : ℝ := |KM| * X ^ (2 * A : ℝ) * (W0 T Tw n gc).integralLpNorm 2 f with hSdef
  have hS0 : 0 ≤ S := by positivity
  set H := (W0 T Tw n gc).H c i with hHdef
  have hHT : H = Tt ^ C₀ := rfl
  have hH0 : 0 ≤ H := by rw [hHT]; exact Real.rpow_nonneg (by linarith) _
  set P := (hfinQ (2 * A + 1) H).toFinset with hPdef
  have hP : ∀ x, (W0 T Tw n gc).Pool c i x ↔ x ∈ P := by
    intro x; rw [hPdef, Set.Finite.mem_toFinset]; rfl
  rw [nu_split (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc mm)) c i c.y f]
  have hre : ∑ m ∈ Finset.range c.R, nuT (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc mm)) c i c.y
      (fun cf => (ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc mm)).placewiseMean i f
        ((ArtinGalois.PW.worldOfWeightMass T Tw n gc (Dom T Tw n gc mm)).J cf)) (m + 1) =
      ∑ r ∈ Finset.Icc 1 (2 * A + 1), ∑' c' : Cf (ArtinGalois.PW.base T) r,
        (if ∀ a, (W0 T Tw n gc).Pool c i (c'.2.1 a) then truncatedConfigurationIntegral T Tw n gc c i f c'.1 c'.2.1 else 0) := by
    simp_rw [nuT_succ_eq_sum_truncated_integrals T Tw n gc mm c i f P hP]
    rw [hcR, reidx (ArtinGalois.PW.base T).rank (fun x => (hrk x).1) P (2 * A + 1) (truncatedConfigurationIntegral T Tw n gc c i f)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [tsum_configurations_eq_sum (ArtinGalois.PW.base T) r P ((W0 T Tw n gc).Pool c i) hP]
  rw [hre, show ∀ a b d : ℂ, a + b - (a + d) = b - d from fun a b d => by ring, ← Finset.sum_sub_distrib]
  set E := Real.exp (-(H ^ 2 / 2)) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set δ : ℝ := ((2 * A + 1 : ℕ) : ℝ) * B₀ ^ (2 * A + 1) * (B₀ * Real.sqrt 2 * E) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hper : ∀ r ∈ Finset.Icc 1 (2 * A + 1),
      ‖G.E i r f - ∑' c' : Cf (ArtinGalois.PW.base T) r,
        (if ∀ a, (W0 T Tw n gc).Pool c i (c'.2.1 a) then truncatedConfigurationIntegral T Tw n gc c i f c'.1 c'.2.1 else 0)‖ ≤
      S * (δ * (|K1 r| * Tt ^ C') + (1 + B₀ ^ (2 * A + 1)) * (|KB| * X ^ (-(3 * A : ℝ)))) := by
    intro r hr
    have hrR : r ≤ c.R := (Finset.mem_Icc.1 hr).2
    have hrank : ∀ c' : Cf (ArtinGalois.PW.base T) r, ∑ a, (ArtinGalois.PW.base T).rank (c'.2.1 a) ≤ 2 * A + 1 := fun c' => by
      rw [c'.2.2]; exact hrR
    have hPc : HasSum (fun c' : Cf (ArtinGalois.PW.base T) r =>
        wt c'.1 * ∫ t, dn T Tw n gc c.y i c'.2.1 t * MeanOnVerticalLine T Tw n gc c.y i f c'.2.1 t) (G.E i r f) :=
      (hP8 r hr).1 (th (2 * A + 1) / 20) (by simp) i (X ^ A) f hf'
    have hfin : ∀ c' : Cf (ArtinGalois.PW.base T) r, ∫⁻ t, ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖ ≠ ⊤ := fun c' =>
      ((ENNReal.le_tsum c').trans (hK1 r hr i)).trans_lt ENNReal.ofReal_lt_top |>.ne
    have h := perR T Tw n gc c i f r (G.E i r f) S hrR hrk hH0 hPc (fun c' => hCont i c'.1 c'.2.1 (hrank c'))
      (fun c' => (hMi c'.1 c'.2.1 (hrank c')).1)
      (fun c' t => ((hMi c'.1 c'.2.1 (hrank c')).2 t).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hX0.le _))
          hnrm0)) hfin P hP
    have h1 : ∑' c' : Cf (ArtinGalois.PW.base T) r, ∫⁻ t, ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖ ≤
        ENNReal.ofReal (|K1 r| * Tt ^ C') := by
      refine (hK1 r hr i).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hXw0]
      have hx1 : X ^ (-(r * c.y)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by
        have : 0 ≤ c.y := by simp [Consts.y, Consts.ϑ]; positivity
        have : (0 : ℝ) ≤ r := by positivity
        nlinarith)
      have hx0 : 0 ≤ X ^ (-(r * c.y)) := Real.rpow_nonneg hX0.le _
      have hT0 : 0 ≤ Tt ^ C' := Real.rpow_nonneg (by linarith) _
      calc K1 r * Tt ^ C' * X ^ (-(r * c.y)) ≤ |K1 r| * Tt ^ C' * X ^ (-(r * c.y)) := by
            gcongr; exact le_abs_self _
        _ ≤ |K1 r| * Tt ^ C' * 1 := by gcongr
        _ = _ := mul_one _
    have h2 : ∑' c' : Cf (ArtinGalois.PW.base T) r, ∫⁻ t, {t | H ≤ Cc c'.2.1 t}.indicator
          (fun t => ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖) t ≤
        ENNReal.ofReal (|KB| * X ^ (-(3 * A : ℝ))) := by
      refine (hBad i hTB r hr).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr; exact le_abs_self _
    have h3 : ‖G.E i r f - ∑' c' : Cf (ArtinGalois.PW.base T) r,
        (if ∀ a, (W0 T Tw n gc).Pool c i (c'.2.1 a) then truncatedConfigurationIntegral T Tw n gc c i f c'.1 c'.2.1 else 0)‖ₑ ≤
        ENNReal.ofReal S * (ENNReal.ofReal δ * ENNReal.ofReal (|K1 r| * Tt ^ C') +
          ENNReal.ofReal (1 + B₀ ^ (2 * A + 1)) * ENNReal.ofReal (|KB| * X ^ (-(3 * A : ℝ)))) := by
      refine h.trans ?_
      exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2))
    rw [← ENNReal.ofReal_mul hδ0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_mul hS0, ← ofReal_norm] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [hXeq]
  show _ ≤ K₂ * X ^ (-(A : ℝ)) * (W0 T Tw n gc).integralLpNorm 2 f
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper).trans ?_)
  set Q : ℝ := (1 + B₀ ^ (2 * A + 1)) * (|KB| * X ^ (-(3 * A : ℝ))) with hQ
  have hcard : ((Finset.Icc 1 (2 * A + 1)).card : ℝ) = ((2 * A + 1 : ℕ) : ℝ) := by simp
  have hsum : ∑ r ∈ Finset.Icc 1 (2 * A + 1), S * (δ * (|K1 r| * Tt ^ C') + Q) =
      S * δ * Tt ^ C' * SK + ((2 * A + 1 : ℕ) : ℝ) * (S * Q) := by
    rw [hSK, Finset.mul_sum, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsum]
  have hE : E ≤ Real.exp (-(1 / 2) * Tt) := by
    rw [hEdef]
    apply Real.exp_le_exp.2
    have hHT' : Tt ≤ H := by
      rw [hHT]
      calc Tt = Tt ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ Tt ^ C₀ := Real.rpow_le_rpow_of_exponent_le hTt1 hC₀
    have h1 : Tt * Tt ≤ H * H := mul_le_mul hHT' hHT' (by linarith) (by linarith)
    have h2 : Tt ≤ Tt * Tt := le_mul_of_one_le_right (by linarith) hTt1
    have h3 : H ^ 2 = H * H := sq H
    linarith
  have hTs : Tt ^ s * Real.exp (-(1 / 2) * Tt) ≤ 1 := hT₁ Tt hT1
  have hXs : Tt ^ C' * X ^ (3 * A : ℝ) = Tt ^ s := by
    rw [hXT, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ Tt), ← Real.rpow_add (by linarith : (0 : ℝ) < Tt)]
  have h2A : X ^ (2 * A : ℝ) = X ^ (-(A : ℝ)) * X ^ (3 * A : ℝ) := by
    rw [← Real.rpow_add hX0]; ring_nf
  have hXA0 : 0 ≤ X ^ (-(A : ℝ)) := Real.rpow_nonneg hX0.le _
  have key1 : X ^ (2 * A : ℝ) * Tt ^ C' * E ≤ X ^ (-(A : ℝ)) := by
    have hsE : Tt ^ s * E ≤ 1 :=
      (mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg (by linarith) _)).trans hTs
    calc X ^ (2 * A : ℝ) * Tt ^ C' * E = X ^ (-(A : ℝ)) * (Tt ^ C' * X ^ (3 * A : ℝ) * E) := by rw [h2A]; ring
      _ ≤ X ^ (-(A : ℝ)) * 1 := mul_le_mul_of_nonneg_left (by rw [hXs]; exact hsE) hXA0
      _ = _ := mul_one _
  have key2 : X ^ (2 * A : ℝ) * X ^ (-(3 * A : ℝ)) = X ^ (-(A : ℝ)) := by
    rw [← Real.rpow_add hX0]; ring_nf
  have e1 : S * δ * Tt ^ C' * SK = (|KM| * (W0 T Tw n gc).integralLpNorm 2 f * (((2 * A + 1 : ℕ) : ℝ) * B₀ ^ (2 * A + 1) *
      (B₀ * Real.sqrt 2)) * SK) * (X ^ (2 * A : ℝ) * Tt ^ C' * E) := by rw [hSdef, hδ]; ring
  have e2 : ((2 * A + 1 : ℕ) : ℝ) * (S * Q) = (((2 * A + 1 : ℕ) : ℝ) * |KM| * (W0 T Tw n gc).integralLpNorm 2 f *
      (1 + B₀ ^ (2 * A + 1)) * |KB|) * (X ^ (2 * A : ℝ) * X ^ (-(3 * A : ℝ))) := by rw [hSdef, hQ]; ring
  rw [e1, e2, key2]
  have hc1 : 0 ≤ |KM| * (W0 T Tw n gc).integralLpNorm 2 f * (((2 * A + 1 : ℕ) : ℝ) * B₀ ^ (2 * A + 1) *
      (B₀ * Real.sqrt 2)) * SK := by positivity
  have hlast : K₂ * X ^ (-(A : ℝ)) * (W0 T Tw n gc).integralLpNorm 2 f -
      ((|KM| * (W0 T Tw n gc).integralLpNorm 2 f * (((2 * A + 1 : ℕ) : ℝ) * B₀ ^ (2 * A + 1) * (B₀ * Real.sqrt 2)) * SK) *
        X ^ (-(A : ℝ)) + (((2 * A + 1 : ℕ) : ℝ) * |KM| * (W0 T Tw n gc).integralLpNorm 2 f *
      (1 + B₀ ^ (2 * A + 1)) * |KB|) * X ^ (-(A : ℝ))) = X ^ (-(A : ℝ)) * (W0 T Tw n gc).integralLpNorm 2 f := by
    rw [hK₂]; ring
  have := mul_le_mul_of_nonneg_left key1 hc1
  have h0 := mul_nonneg hXA0 hnrm0
  linarith
end ArtinGaloisProofs.a12_fin5z
