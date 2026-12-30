import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.GaugeLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.Bound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSections
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.EisensteinSectionBound (height_blocks_le_height_parabolic height_eq_one_add_nm_one_of_mem_KO exp_mul_abs_logNormDet_le_height_pow)
open GeneralLinearForms.Proofs₂.UnfoldingShear (cont_uni)
variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

lemma hh_levi_le_mul_hh (hb : St_base) (ht : St_ht) (S : Finset (Pl k)) (C₀ : ℝ) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S → (∀ p, D.x p ∈ box C₀) →
    hh D.d ≤ K₀ * hh D.el := by
  have H := ht k (i + l)
  have h1 : ∀ {n : ℕ} (g : G k n), 1 ≤ hh g := fun {n} g => ((ht k n).one g).1
  have hK : IsCompact (Set.univ.pi fun _ : Blk (i + l) l => box (k := k) C₀) := isCompact_univ_pi fun _ => hb.box k _
  obtain ⟨Cx, hCx⟩ := (hK.image (H.cont.comp (cont_uni (k := k) (n := i + l) (l := l)))).bddAbove
  obtain ⟨n1, hn1⟩ : ∃ x : ℝ, x = hh (1 : G k (i + l)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x : ℝ, x = hh (wb i l : G k (i + l)) := ⟨_, rfl⟩
  have n10 : 0 ≤ n1 := by rw [hn1]; exact zero_le_one.trans (h1 _)
  have w0 : 0 ≤ w := by rw [hw]; exact zero_le_one.trans (h1 _)
  refine ⟨n1 * |Cx| * w, mul_nonneg (mul_nonneg n10 (abs_nonneg _)) w0, fun D oD hx => ?_⟩
  have A0 : 0 ≤ hh D.el := zero_le_one.trans (h1 D.el)
  have eP : uni D.u * bl D.a D.d = D.el * D.κ⁻¹ * (uni D.x)⁻¹ * (wb i l)⁻¹ := by unfold BigCellDecomposition₂.el; group
  have q1 := (H.one (D.el * D.κ⁻¹ * (uni D.x)⁻¹)).2.2.2 (wb i l)⁻¹
  have q2 := (H.one (D.el * D.κ⁻¹)).2.2.2 (uni D.x)⁻¹
  have q3 := (H.one D.el).2.2.2 D.κ⁻¹
  rw [(H.one (wb i l)).2.1, ← hw] at q1
  rw [(H.one (uni D.x)).2.1] at q2
  have eK : hh D.κ = n1 := by
    rw [hn1, height_eq_one_add_nm_one_of_mem_KO hb.cmp D.κ oD.2.1 oD.2.2.2, height_eq_one_add_nm_one_of_mem_KO hb.cmp 1 (map_one _) fun v => by rw [map_one]; exact one_mem _]
  rw [(H.one D.κ).2.1, eK] at q3
  have q4 : hh (uni D.x : G k (i + l)) ≤ |Cx| := (hCx ⟨D.x, fun p _ => hx p, rfl⟩).trans (le_abs_self _)
  have hP : hh (uni D.u * bl D.a D.d) ≤ n1 * |Cx| * w * hh D.el := by
    rw [eP]
    calc _ ≤ hh (D.el * D.κ⁻¹ * (uni D.x)⁻¹) * w := q1
      _ ≤ (hh (D.el * D.κ⁻¹) * hh (uni D.x : G k (i + l))) * w := mul_le_mul_of_nonneg_right q2 w0
      _ ≤ ((hh D.el * n1) * |Cx|) * w :=
          mul_le_mul_of_nonneg_right (mul_le_mul q3 q4 (zero_le_one.trans (h1 _)) (mul_nonneg A0 n10)) w0
      _ = _ := by ring
  exact (height_blocks_le_height_parabolic hb.bas D.u D.a D.d).2.trans hP

lemma exists_moderateGrowth_section (hb : St_base) (ht : St_ht) (ht2 : St_ht2) (hF : BigCellSectionWellDefined) (hB : BigCellSectionBound) (hC : BigCellSectionContinuous) (S : Finset (Pl k)) M b
    (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (r : ℕ) (hS : SecD S M b Φ Φ') (hΦ : HasModerateGrowthOfOrder r Φ) (hΦ' : HasModerateGrowthOfOrder r Φ') :
    ∃ r', HasModerateGrowthOfOrder r' (sec S M b Φ Φ' z) := by
  obtain ⟨⟨C₀, hbox⟩, C, B, hvl⟩ := hB k i l S M b Φ Φ' r hS hΦ hΦ'
  obtain ⟨K₀, hK0, hK⟩ := hh_levi_le_mul_hh (i := i) (l := l) hb ht S C₀
  obtain ⟨c, hc, -⟩ := ht2 k l
  have h1 : ∀ {n : ℕ} (g : G k n), 1 ≤ hh g := fun {n} g => ((ht k n).one g).1
  set j : ℕ := ⌈|z.re|⌉₊ with hj
  have hcont : Continuous (sec S M b Φ Φ' z) :=
    (hC k i l S M b Φ Φ' hS).comp (continuous_const.prodMk continuous_id)
  refine ⟨B + j * c, hcont, |C| * (Real.exp (j * c) * K₀ ^ (j * c)), fun g => ?_⟩
  have g0 : 0 ≤ hh g := zero_le_one.trans (h1 g)
  by_cases hg : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g
  · obtain ⟨D, oD, rfl⟩ := hg
    rw [hF k i l S M b Φ Φ' z hS D oD]
    by_cases hr : rho S M b D.x = 0
    · unfold BigCellDecomposition₂.vl; rw [hr]; simp only [Complex.ofReal_zero, mul_zero, norm_zero]
      positivity
    · have hd := hK D oD fun p => hbox D.x hr p fun v hv => oD.1 v hv p
      have d0 : 0 ≤ hh D.d := zero_le_one.trans (h1 D.d)
      have e1 : Real.exp (-z.re * lnd D.d) ≤ Real.exp (j * c) * (K₀ * hh D.el) ^ (j * c) := by
        have a1 : -z.re * lnd D.d ≤ j * |lnd D.d| := by
          have : |z.re| ≤ j := Nat.le_ceil _
          calc -z.re * lnd D.d ≤ |-z.re * lnd D.d| := le_abs_self _
            _ = |z.re| * |lnd D.d| := by rw [abs_mul, abs_neg]
            _ ≤ _ := mul_le_mul_of_nonneg_right this (abs_nonneg _)
        refine (Real.exp_le_exp.2 a1).trans ((exp_mul_abs_logNormDet_le_height_pow c D.d (h1 _) (hc _) j).trans ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d0 hd _) (Real.exp_pos _).le
      calc _ ≤ C * hh D.el ^ B * Real.exp (-z.re * lnd D.d) := hvl z D oD
        _ ≤ |C| * hh D.el ^ B * (Real.exp (j * c) * (K₀ * hh D.el) ^ (j * c)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg g0 _)) e1 (Real.exp_pos _).le (by positivity)
        _ = _ := by rw [mul_pow, pow_add]; ring
  · unfold sec; rw [dif_neg hg, norm_zero]; positivity

end GeneralLinearForms.Proofs₂.EisensteinSections
