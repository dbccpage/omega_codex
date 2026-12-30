import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.TailBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.LowPart
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.ShiftedNormBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffMomentBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts}

theorem nrm_bdd (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hPt : ArtinGalois.MeanValueSeriesProperties.Point) (hW : W.Ax c) (i : W.Fam) {l : ℝ} {g F : W.Pt i → ℂ}
    (hg : g ∈ W.Len i l) {M : ℝ} (hM0 : 0 ≤ M) (hF : ∀ z, ‖F z‖ ≤ M) :
    W.nrm i 2 (fun z => g z * F z) ≤ M * W.nrm i 2 g := by
  obtain ⟨o, -, -, hp⟩ := hPt B c W hW i
  haveI := (hP B c W hW.pl hW.a3).1
  rw [(hp _).1, (hp g).1]
  obtain ⟨hgm, ⟨Mg, hMg⟩, -⟩ := ((hP B c W hW.pl hW.a3).2 i).2.2.2.1 _ _ (((hp g).2.1 l).1 hg)
  have hint : Integrable (fun x => ‖g (o, x)‖ ^ (2 : ℝ)) W.μK :=
    Integrable.of_bound (hgm.norm.pow_const (2 : ℝ)).aestronglyMeasurable (Mg ^ (2 : ℝ)) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hMg x) (by norm_num))
  unfold TowerWithFamilies.integralLpNorm
  calc (∫ x, ‖g (o, x) * F (o, x)‖ ^ (2 : ℝ) ∂W.μK) ^ (1 / (2 : ℝ))
      ≤ (∫ x, M ^ (2 : ℝ) * ‖g (o, x)‖ ^ (2 : ℝ) ∂W.μK) ^ (1 / (2 : ℝ)) := by
        refine Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
          (integral_mono_of_nonneg (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _) (hint.const_mul _)
            (ae_of_all _ fun x => ?_)) (by norm_num)
        simp only [norm_mul]
        rw [← Real.mul_rpow hM0 (norm_nonneg _), mul_comm M]
        exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)) (by norm_num)
    _ = _ := by
        rw [integral_const_mul, Real.mul_rpow (by positivity) (integral_nonneg fun x => by positivity),
          ← Real.rpow_mul hM0]
        norm_num

theorem main_c (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hE : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hTr : ArtinGalois.MeanValueSeriesProperties.Triv) (hMeanStatement : ArtinGalois.MeanValueSeriesProperties.Mean)
    (hPt : ArtinGalois.MeanValueSeriesProperties.Point) (h31 : ArtinGalois.LabelledConfigurationBounds.ExponentialFiniteSumIdentity) (hcut : ArtinGalois.LabelledConfigurationBounds.CutInt) (h61 : ArtinGalois.A6.TameDataBound) (hC : ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility)
    (hmass : ArtinGalois.A6.Mass) (h71 : ArtinGalois.LabelledConfigurationBounds.BiasLengthSymmetrySize₂) (h92d : ArtinGalois.A9.NonemptyConfigurationBound) (h92e : ArtinGalois.A9.EmptyConfigurationBound) : ArtinGalois.A9.FlatTermBound := by
  intro B c Y p hA hY hcl
  obtain ⟨Cm, hCm⟩ := hmass c
  obtain ⟨d₂, hd₂⟩ := h92d B c Y p hA hY hcl
  obtain ⟨g₂, hg₂⟩ := h92e B c Y p hA hY hcl
  refine ⟨max (max d₂ g₂) 0, fun e₂ he₂ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at he₂
  obtain ⟨⟨he₂d, he₂e⟩, he₂p⟩ := he₂
  obtain ⟨d₃, hd₃⟩ := hd₂ e₂ he₂d
  obtain ⟨g₃, hg₃⟩ := hg₂ e₂ he₂e
  refine ⟨max (max d₃ g₃) 0, fun e₃ he₃ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at he₃
  obtain ⟨d₄, hd₄⟩ := hd₃ e₃ he₃.1.1
  obtain ⟨g₄, hg₄⟩ := hg₃ e₃ he₃.1.2
  refine ⟨max d₄ g₄, fun e₄ he₄ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at he₄
  obtain ⟨rd, Nd, hNd⟩ := hd₄ e₄ he₄.1
  obtain ⟨re', Ne, hNe⟩ := hg₄ e₄ he₄.2
  set n₀ := p.natDegree
  set h := hh B n₀ with hhd
  set NB := 2 + h * 2 + (2 + h * 2) + (2 + h * 2 + (2 + h * 2)) with hNBd
  obtain ⟨b, hbd⟩ : ∃ b, b = max Cm 0 + 3 * e₂ := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = 16 * ((h : ℝ) + 1) ^ 2 + 2 * ((h : ℝ) + 3) := ⟨_, rfl⟩
  obtain ⟨Nn, hNn⟩ := exists_nat_ge (max (max (2 * (b + 2)) (4 * e₃)) (P + 1))
  refine ⟨max (max rd re') 2, max (max Nd Ne) Nn, fun W hN hW => ?_⟩
  simp only [max_le_iff] at hN hNn
  obtain ⟨⟨hNd', hNe'⟩, hN'⟩ := hN
  have hNr : (Nn : ℝ) ≤ W.N := by exact_mod_cast hN'
  obtain ⟨C, hcu⟩ := exists_twiceDiffBoundedCut_twoPointCutoff
  obtain ⟨Kk, hKk0, hKk⟩ := integral_norm_kk_line_le hcut
  obtain ⟨K₀, hK1, -, T₀, hT₀⟩ := members hM hP h31 h61 h71 hW he₂p (le_refl NB) one_pos 0
  obtain ⟨⟨K₁, hK₁⟩, -⟩ := h61 B c W hW NB
  obtain ⟨Kβ, hKβ, T₁, hT₁⟩ := beta_sup hM hE hP hTr hC (hCm B W hW) hW he₂p
  obtain ⟨Ks, hKs0, hKs⟩ := series_bd hM B.toPlaces hW.pl (abs_nonneg K₁) (m := (W.N : ℝ) + 2) (by positivity)
  obtain ⟨Kss, hKss, hss⟩ := norm_le_const_mul_exp_linear hM hTr hW |K₁| h
  obtain ⟨Kd, Td, hKd, hTd⟩ := hNd W hNd' hW
  obtain ⟨Ke, Te, hKe, hTe⟩ := hNe W hNe' hW
  obtain ⟨Kz, Tz, hKz, hTz⟩ := hW.a5.kuz
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (((hcu 0 0 (by norm_num)).bd 0).1)
  set W₀ := max 1 (C * ((2 * aa B + 4) * W.N + 2) * (2 * Real.exp (W.N + 1)) * LargeMemberFactorialConstant W.N h *
    (Real.exp e₄ * Kk)) with hW₀
  have hW₀0 : 0 ≤ W₀ := zero_le_one.trans (le_max_left _ _)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = (W₀ * K₀ ^ (h + 2) * Ks + C * Kss) ^ 2 + 2 * (W₀ * K₀ ^ (h + 2)) ^ 2 * Ks :=
    ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by subst hM₁; positivity
  have hy : 0 < c.y := by
    have := ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c
    unfold Consts.y; positivity
  refine ⟨Kz * M₁ + Ke + Kd, max (max (max T₀ T₁) (max Td Te)) (max (max Tz Kβ) (Real.exp (1 / c.y))),
    by positivity, fun i hTi => ?_⟩
  simp only [max_le_iff] at hTi
  obtain ⟨⟨⟨t0, t1⟩, td, te⟩, ⟨tz, tK⟩, ty⟩ := hTi
  intro vdm ψ η j hAdm u u' g hu hu' hui hu'i hg hgn
  have hM' := hT₀ i t0 K₀ le_rfl
  rw [Real.rpow_one] at hM'
  obtain ⟨hR, hN1, hι, hι1, hlog, -, -, -, hT, hX0, -, -, -, -⟩ := hM'.big.facts
  have hT2 : 2 ≤ W.T i := hW.T1 i
  have hCh := adm_choice hW hY (le_max_right _ _) hAdm
  obtain ⟨hj0, -, hΛ0, hΛ⟩ := lam_le hM'.big hCh.hh' hM'.hlX hCh.hj1 hCh.hj2
  have hιy : W.ι i ≤ 2 * c.y := by
    have h1 := (Real.le_log_iff_exp_le hT).2 ty
    have hl0 : 0 < W.𝓛 i := by unfold TowerWithFamilies.𝓛; linarith [one_div_pos.2 hy]
    rw [TowerWithFamilies.ι, div_le_iff₀ hl0]
    rw [div_le_iff₀ hy] at h1
    unfold TowerWithFamilies.𝓛
    linarith
  have hb0 : 0 ≤ b := by linarith [le_max_right Cm 0]
  have hl : Lin W c i e₂ (W.N + 2) :=
    memberSeries_bound_of_large hM hP hC hW hb0 (by linarith [le_max_right Cm 0]) (by linarith [hNn.1.1]) i hιy hι tK fun q z =>
      (hT₁ i t1 q z).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [le_max_left Cm 0])) hKβ)
  have hb : ∀ a, ArtinGalois.A6.Tame W c i NB a → ∀ q, ‖a q‖ ≤ |K₁| := fun a ha q => by
    refine (hK₁ i a ha q).trans ((mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_)))
    · exact_mod_cast le_trans one_le_two ((hM B.toPlaces hW.pl).1 q).2.2.2
    · linarith [ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c]
  have hb1 : ∀ a, ArtinGalois.A6.Tame W c i 1 a → ∀ q, ‖a q‖ ≤ |K₁| := fun a ha =>
    hb a (by
      obtain ⟨m, s, d, v, J, hm, hk, e⟩ := ha
      exact ⟨m, s, d, v, J, hm.trans (by omega), hk, e⟩)
  obtain ⟨hFm, hFb⟩ := flat_member (n₀ := n₀) hP (fun B' l μ z => (hE B' ℂ).2.2.2.2 _ l μ z) hM' hCh vdm e₃ e₄ hcu hKk
    hKk0 (le_max_right 1 _) hl (abs_nonneg K₁) hKs0 hKss hKs hb
    (hss i hb1 vdm ψ η j hj0 hCh.hη hCh.hd) hu hu'
  have hF : ∀ z, ‖ArtinGalois.A9.Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z‖ ≤
      M₁ * W.T i ^ P * Real.exp (6 * Λ W i h j) := fun z => by
    refine (hFb z).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have eq : W₀ * (K₀ * W.T i) ^ (h + 2) * W.T i ^ (1 / 20 : ℝ) ≤ W₀ * K₀ ^ (h + 2) * W.T i ^ ((h : ℝ) + 3) := by
      rw [mul_pow, ← Real.rpow_natCast (W.T i), mul_assoc, mul_assoc, mul_assoc W₀,
        ← Real.rpow_add hT]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)) (by positivity)) hW₀0
    have h3 : 1 ≤ W.T i ^ ((h : ℝ) + 3) := Real.one_le_rpow (by linarith) (by positivity)
    have h16 : 1 ≤ W.T i ^ (16 * ((h : ℝ) + 1) ^ 2) := Real.one_le_rpow (by linarith) (by positivity)
    have eP : W.T i ^ P = W.T i ^ (16 * ((h : ℝ) + 1) ^ 2) * (W.T i ^ ((h : ℝ) + 3)) ^ 2 := by
      rw [hPd, Real.rpow_add hT, ← Real.rpow_mul_natCast hT.le]; ring_nf
    have hq0 : 0 ≤ W₀ * (K₀ * W.T i) ^ (h + 2) * W.T i ^ (1 / 20 : ℝ) := by positivity
    rw [hM₁, eP]
    refine le_of_le_of_eq (add_le_add ?_ ?_) (add_mul _ _ _).symm
    · calc _ ≤ (W₀ * K₀ ^ (h + 2) * W.T i ^ ((h : ℝ) + 3) * Ks + C * Kss * W.T i ^ ((h : ℝ) + 3)) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) (add_le_add (mul_le_mul_of_nonneg_right eq hKs0) ?_) 2
            exact le_mul_of_one_le_right (by positivity) h3
        _ = (W₀ * K₀ ^ (h + 2) * Ks + C * Kss) ^ 2 * (1 * (W.T i ^ ((h : ℝ) + 3)) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h16 (sq_nonneg _)) (sq_nonneg _)
    · calc _ ≤ 2 * W.T i ^ (16 * ((h : ℝ) + 1) ^ 2) * (W₀ * K₀ ^ (h + 2) * W.T i ^ ((h : ℝ) + 3)) ^ 2 * Ks :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 eq 2) (by positivity)) hKs0
        _ = _ := by ring
  set F := fun z => g z * ArtinGalois.A9.Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z with hFd
  have hA6 : 6 * (A₁ B : ℝ) + 1 ≤ c.A := by
    obtain ⟨ha, -, -, hε₁, -, -, hA₁⟩ := consts B
    refine le_trans ?_ hA
    have : ε₁ B ≤ 1 / 3 := by
      simp only [ε₁, δ₁]
      have h1A : (1 : ℝ) ≤ A₁ B := by rw [hA₁]; linarith
      rw [div_div, div_le_iff₀ (by linarith)]
      linarith
    have h1 : 6 * (A₁ B : ℝ) ≤ 2 * A₁ B / ε₁ B := by
      rw [le_div_iff₀ hε₁]
      calc 6 * (A₁ B : ℝ) * ε₁ B ≤ 6 * (A₁ B : ℝ) * (1 / 3) :=
            mul_le_mul_of_nonneg_left this (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        _ = _ := by ring
    linarith
  have hlXe : ∀ k : ℕ, W.X i ^ k = Real.exp (k * ArtinGalois.A9.lX W i) := fun k => by
    rw [Real.exp_nat_mul, ArtinGalois.A9.lX, Real.exp_log hX0]
  have hX1 : 1 ≤ W.X i := one_le_pow₀ (by linarith : 1 ≤ W.T i)
  have hlX0 : 0 ≤ ArtinGalois.A9.lX W i := Real.log_nonneg hX1
  have hPi := (hP B c W hW.pl hW.a3).2 i
  have hFlen : F ∈ W.Len i (W.X i ^ c.A) := by
    refine hPi.2.1 ?_ ((hPi.2.2.2.2.1 _ g hg).2.2.2.2.2 _ _ hFm).1
    have h4 : (W.T i ^ e₃) ^ 4 ≤ W.X i ^ 1 := by
      rw [pow_one, TowerWithFamilies.X, ← Real.rpow_natCast (W.T i) W.N, ← Real.rpow_mul_natCast hT.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith [hNn.1.2])
    refine (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans ?_
    rw [hlXe, hlXe, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hA6 hlX0
    have h0 : 0 ≤ (A₁ B : ℝ) * ArtinGalois.A9.lX W i := mul_nonneg (Nat.cast_nonneg _) hlX0
    push_cast
    linarith
  have hFn : W.nrm i 2 F ≤ M₁ * W.T i ^ P * Real.exp (6 * Λ W i h j) := by
    have hM0 : 0 ≤ M₁ * W.T i ^ P * Real.exp (6 * Λ W i h j) := by positivity
    exact (nrm_bdd hP hPt hW i hg hM0 hF).trans (mul_le_of_le_one_right hM0 hgn)
  obtain ⟨σ', hσ1', hσ2', hd'⟩ := hTd i td
  set Φ : List (Ptc B) → ℂ := fun cf => W.mean i (fun z => F z * W.Γs i 0 cf z.1) (W.J cf) with hΦd
  have hΦ0 : Φ [] = W.E₀ i F := by
    obtain ⟨o, hΓ, -, hp⟩ := hPt B c W hW i
    simp only [hΦd, hΓ, mul_one]
    rw [(hp F).2.2.1, (hp F).2.2.2, show W.J [] = 0 from rfl]
    exact ((hMeanStatement B c W hW.pl hW.a3).2 i _ (one_le_pow₀ hX1) _ (((hp F).2.1 _).1 hFlen)).2.1
  set Ψ : List (Ptc B) → ℂ := fun cf => if cf = [] then 0 else Φ cf with hΨd
  have hsplit : W.nu c i σ' Φ = Φ [] + W.nu c i σ' Ψ :=
    ArtinGaloisProofs.A6Mass.nu_split hW i σ' Φ Ψ (fun cf h _ => by simp [hΨd, h]) (by simp [hΨd])
  have hA' : hh B n₀ = h := rfl
  have hd'' : ‖W.nu c i σ' Ψ‖ ≤ Kd / W.T i :=
    hd' vdm ψ η j (adm_mono ((le_max_left _ _).trans (le_max_left _ _)) hAdm) u u' g hu hu' hui hu'i hg hgn
  have he'' : ‖W.E₀ i F‖ ≤ Ke / W.T i :=
    hTe i te vdm ψ η j (adm_mono ((le_max_right _ _).trans (le_max_left _ _)) hAdm) u u' g hu hu' hui hu'i hg hgn
  have hk := hTz i tz F hFlen σ' hσ1' hσ2'
  have herr : Kz * W.X i ^ (-(c.A : ℝ)) * W.nrm i 2 F ≤ Kz * M₁ / W.T i := by
    refine (mul_le_mul_of_nonneg_left hFn (by positivity)).trans ?_
    rw [mul_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hKz.le
    have h6 : W.X i ^ (-(c.A : ℝ)) * Real.exp (6 * Λ W i h j) ≤ W.X i ^ (-(1 : ℝ)) := by
      rw [Real.rpow_def_of_pos hX0, Real.rpow_def_of_pos hX0, ← Real.exp_add,
        show Real.log (W.X i) = ArtinGalois.A9.lX W i from rfl]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hA6 hlX0
      linarith
    have h7 : W.T i ^ P * W.X i ^ (-(1 : ℝ)) ≤ (W.T i)⁻¹ := by
      rw [← Real.rpow_neg_one (W.T i), TowerWithFamilies.X, ← Real.rpow_natCast (W.T i) W.N, ← Real.rpow_mul hT.le,
        ← Real.rpow_add hT]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hNn.2])
    calc W.X i ^ (-(c.A : ℝ)) * (M₁ * W.T i ^ P * Real.exp (6 * Λ W i h j))
        = M₁ * (W.T i ^ P * (W.X i ^ (-(c.A : ℝ)) * Real.exp (6 * Λ W i h j))) := by ring
      _ ≤ M₁ * (W.T i ^ P * W.X i ^ (-(1 : ℝ))) := by gcongr
      _ ≤ M₁ * (W.T i)⁻¹ := by gcongr
      _ = _ := by rw [div_eq_mul_inv]
  calc ‖W.E i F‖ = ‖(W.E i F - W.nu c i σ' Φ) + (Φ [] + W.nu c i σ' Ψ)‖ := by rw [← hsplit]; congr 1; ring
    _ ≤ Kz * M₁ / W.T i + (Ke / W.T i + Kd / W.T i) := by
        refine (norm_add_le _ _).trans (add_le_add (hk.trans herr) ((norm_add_le _ _).trans (add_le_add ?_ hd'')))
        rw [hΦ0]; exact he''
    _ = _ := by ring

end ArtinGaloisProofs.LowProductMeanSteps

theorem ArtinGalois.MeanValueTheory.kernelProductFirstBound_holds : ArtinGalois.MeanValueTheory.FlatReplacementReduction := by
  unfold ArtinGalois.MeanValueTheory.FlatReplacementReduction
  intro tl h52 h71 h72 h92a
  obtain ⟨⟨hM, -, hP, -, -, -, hPt⟩, h31, hcut, -, -, h61, -⟩ := tl
  exact ArtinGaloisProofs.LowProductMeanSteps.main_b hM hP hPt h31 hcut h61 h52 h71 h72 h92a

theorem ArtinGalois.MeanValueTheory.kernelProductSecondBound_holds : ArtinGalois.MeanValueTheory.FlatTermBoundReduction := by
  unfold ArtinGalois.MeanValueTheory.FlatTermBoundReduction
  intro tl h71 h92d h92e
  have hmass := ArtinGalois.MeanValueTheory.mass_holds tl
  obtain ⟨⟨hM, hE, hP, hTr, hMeanStatement, -, hPt⟩, h31, hcut, -, -, h61, hC⟩ := tl
  exact ArtinGaloisProofs.LowProductMeanSteps.main_c hM hE hP hTr hMeanStatement hPt h31 hcut h61 hC hmass h71 h92d h92e
