import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.Positivity
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
open NumberField Complex Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AutomorphicHeckeAnalysis.Pt ArtinGalois.AutomorphicHeckeAnalysis.TruncationTailPieces
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem tailBound_holds : TailIntegrandsIntegrable := by
  unfold TailIntegrandsIntegrable
  intro ha hc R r hr k _ _ k' L K _ _ hS T gc hk
  obtain ⟨n₁, hL6⟩ := ha.l6 k k' L K hS T gc hk R
  obtain ⟨N₀, hA3⟩ := w0_A3 ha.a3 T gc hk ⟨R, 1, 1⟩
  obtain ⟨hB41a, hB41b⟩ := ha.b41 k k' L K hS T gc hk
  obtain ⟨Kd, hKd⟩ := hB41a R
  obtain ⟨A₀, hA4⟩ := ha.a4 k k' L K hS T hk
  obtain ⟨C4, -, hC4⟩ := hA4 A₀ le_rfl
  have hPl : (base T).toPlaces.HasBoundedNormMultiplicity := ha.pl k
  refine ⟨max (max n₁ N₀) R, fun n hn Tw hN => ?_⟩
  obtain ⟨O, hO⟩ := hL6 n (by omega)
  have hW3 : (W0 T Tw n gc).A3 ⟨R, 1, 1⟩ := hA3 Tw n hN (by omega)
  have hrk1 : ∀ π : Form k, 1 ≤ (base T).rank π := fun π =>
    ((hC4 1 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩).rank π).1
  intro cc x σ θ B hθ0 hθ hθσ hB
  obtain ⟨K₁, hK₁⟩ := hO Tw hN (σ + 1)
  set K₄ := K₁ * (W0 T Tw n gc).integralLpNorm 2 1 with hK₄
  set Kp := max Kd 0 with hKp
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have hT := ArtinGalois.MeanValueTheory.basicEstimates_holds
  have hMo := hT.1.1 (base T).toPlaces hPl
  have hnm : ∀ p : (base T).P, (1 : ℝ) ≤ nm p := fun p => by
    have := (hMo.1 p).2.2.2; have : (2 : ℝ) ≤ nm p := by exact_mod_cast this
    linarith
  have hbar : ∀ p : (base T).P, nm (bar p) = nm p := fun p => (hMo.1 p).2.1
  have hϑ := th_pos' R
  have hσ0 : 0 ≤ σ := le_trans hθ0 hθσ
  have hB1 : 1 ≤ B := by linarith
  set W := W0 T Tw n gc with hWdef
  set π : Fin cc.1 → Form k := cc.2.1 with hπdef
  have hrkπ : ∀ a, (base T).rank (π a) ≤ R := by
    intro a
    have h1 : (base T).rank (π a) ≤ ∑ b, (base T).rank (π b) :=
      Finset.single_le_sum (f := fun b => (base T).rank (π b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h2 : ∑ b, (base T).rank (π b) = r + 1 := cc.2.2
    omega
  have hdat : ∀ (ρ : Form k), (base T).rank ρ ≤ R → ∀ p, ‖W.dat ρ p‖ ≤ Kp * (nm p : ℝ) ^ (-th R) := by
    intro ρ hρ p
    refine dat_le W ρ Kp (th R) (fun q => ?_) p
    exact (hKd ρ q hρ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hd : ∀ a p, ‖W.dat (π a) p‖ ≤ Kp * (nm p : ℝ) ^ (-th R) := fun a => hdat _ (hrkπ a)
  have hε : ∀ a : Fin cc.1, ∃ Ke > (0 : ℝ), ∀ i : Fam Tw, Differentiable ℂ (eps Tw i (π a)) ∧ ∀ u : ℂ, |u.re| ≤ B →
      Ke⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * u.re)) ≤ ‖eps Tw i (π a) u‖ ∧
        ‖eps Tw i (π a) u‖ ≤ Ke * Tw.X i.1 ^ (-((base T).rank (π a) * u.re)) := fun a =>
    (ha.functionalEquation₃ k k' L K hS T gc hk Tw n (π a) hN (by have := hrkπ a; omega)).2 B
  choose Ke hKe0 hKe using hε
  obtain ⟨CA, hCAc, hCAb⟩ := asaiProduct_line_continuous_and_bounded W hPl π Kp (th R) B hKp0 hϑ hB1 hd
  refine ⟨(∏ a, Ke a) * CA * (∏ a, GaussianMajorantConstant cc.1 B (x a)) * (∫ τ : ℝ, Real.exp (-(1 / 2) * τ ^ 2)) ^ (cc.1 : ℕ),
    fun i Y hY m' π' hπ' s hs => ?_⟩
  have hX := X_pos T Tw n gc i
  have hXe : W.X i = Tw.X i.1 := by
    show Tw.T i.1 ^ (2 * n + 1) = Tw.T i.1 ^ Tw.N
    rw [hN]
  have hX' : 0 < Tw.X i.1 := hXe ▸ hX
  have hlineRe : ∀ (t : Fin cc.1 → ℝ) a, (line B t a).re = B := fun t a => by simp [line]
  have heps_lb : ∀ (t : Fin cc.1 → ℝ) a, 0 < (Ke a)⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * (line B t a).re)) ∧
      (Ke a)⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * (line B t a).re)) ≤ ‖eps Tw i (π a) (line B t a)‖ := by
    intro t a
    refine ⟨mul_pos (inv_pos.2 (hKe0 a)) (Real.rpow_pos_of_pos hX' _), ((hKe a i).2 _ ?_).1⟩
    rw [hlineRe, abs_of_pos (by linarith)]
  have heps_ne : ∀ (t : Fin cc.1 → ℝ), ∏ a, eps Tw i (π a) (line B t a) ≠ 0 := by
    intro t
    rw [Finset.prod_ne_zero_iff]
    intro a _ h0
    have := heps_lb t a
    rw [h0, norm_zero] at this
    linarith [this.1, this.2]
  have hsumr : ∑ a, ((base T).rank (π a) : ℝ) * B = (((r + 1 : ℕ) : ℝ)) * B := by
    rw [← Finset.sum_mul]
    congr 1
    have h2 : ∑ b, (base T).rank (π b) = r + 1 := cc.2.2
    exact_mod_cast h2
  have heps_inv : ∀ t : Fin cc.1 → ℝ, ‖(∏ a, eps Tw i (π a) (line B t a))⁻¹‖ ≤
      (∏ a, Ke a) * W.X i ^ (((r + 1 : ℕ) : ℝ) * B) := by
    intro t
    rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib, hXe, ← hsumr, Real.rpow_sum_of_pos hX', ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
    obtain ⟨h1, h2⟩ := heps_lb t a
    calc ‖eps Tw i (π a) (line B t a)‖⁻¹ ≤ ((Ke a)⁻¹ * Tw.X i.1 ^ (-((base T).rank (π a) * (line B t a).re)))⁻¹ :=
          inv_anti₀ h1 h2
      _ = Ke a * Tw.X i.1 ^ (((base T).rank (π a) : ℝ) * B) := by
          rw [hlineRe, mul_inv, inv_inv, Real.rpow_neg hX'.le, inv_inv]
  set Cw := (∏ a, Ke a) * CA * (∏ a, GaussianMajorantConstant cc.1 B (x a)) with hCw
  have hwt_bd : ∀ t : Fin cc.1 → ℝ, ‖wt T Tw n gc i π x (line B t)‖ ≤
      Cw * W.X i ^ (((r + 1 : ℕ) : ℝ) * B) * ∏ a, Real.exp (-(1 / 2) * t a ^ 2) := by
    intro t
    unfold wt
    rw [norm_mul, norm_mul]
    have h1 := norm_gaussian_mul_prod_le_gaussianMajorant x π B hB1 t
    have h2 := heps_inv t
    have h3 := hCAb t
    have hC0 : 0 ≤ CA := (norm_nonneg _).trans h3
    calc ‖g0 x (line B t) * ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line B t a - line B t b else 1)‖ *
          ‖(∏ a, eps Tw i (π a) (line B t a))⁻¹‖ * ‖Apm 1 (bd T Tw n gc π (line B t))‖
        ≤ (∏ a, (GaussianMajorantConstant cc.1 B (x a) * Real.exp (-(1 / 2) * t a ^ 2))) * ((∏ a, Ke a) * W.X i ^ (((r + 1 : ℕ) : ℝ) * B)) * CA := by
          have hP0 : 0 ≤ ∏ a, (GaussianMajorantConstant cc.1 B (x a) * Real.exp (-(1 / 2) * t a ^ 2)) :=
            Finset.prod_nonneg fun a _ => mul_nonneg (by unfold GaussianMajorantConstant; positivity) (Real.exp_nonneg _)
          have hKX0 : 0 ≤ (∏ a, Ke a) * W.X i ^ (((r + 1 : ℕ) : ℝ) * B) :=
            mul_nonneg (Finset.prod_nonneg fun a _ => (hKe0 a).le) (Real.rpow_nonneg hX.le _)
          exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hP0) h3 (norm_nonneg _) (mul_nonneg hP0 hKX0)
      _ = _ := by rw [Finset.prod_mul_distrib]; ring
  have hcline : ∀ a : Fin cc.1, Continuous fun t : Fin cc.1 → ℝ => line B t a := fun a => by
    simp only [line]; fun_prop
  have hwt_cont : Continuous fun t : Fin cc.1 → ℝ => wt T Tw n gc i π x (line B t) := by
    unfold wt g0
    refine (((Continuous.mul ?_ ?_).mul ?_).mul ?_).mul hCAc
    · exact continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => by
        split_ifs
        · exact (hcline a).add (hcline b)
        · exact continuous_const
    · exact (continuous_finsetSum _ fun a _ => ((hcline a).pow 2).add (continuous_const.mul (hcline a))).cexp
    · exact continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => by
        split_ifs
        · exact (hcline a).sub (hcline b)
        · exact continuous_const
    · exact (continuous_finsetProd _ fun a _ => (hKe a i).1.continuous.comp (hcline a)).inv₀ heps_ne
  have hmaj : Integrable (fun t : Fin cc.1 → ℝ => Cw * W.X i ^ (((r + 1 : ℕ) : ℝ) * B) *
      ∏ a, Real.exp (-(1 / 2) * t a ^ 2)) :=
    (Integrable.fintype_prod (f := fun _ τ => Real.exp (-(1 / 2) * τ ^ 2)) (μ := fun _ => volume)
      (fun _ => gauss_int)).const_mul _
  have hwti : Integrable fun t : Fin cc.1 → ℝ => wt T Tw n gc i π x (line B t) :=
    hmaj.mono' hwt_cont.aestronglyMeasurable (Eventually.of_forall hwt_bd)
  have hwtint : ∫ t, ‖wt T Tw n gc i π x (line B t)‖ ≤
      Cw * (∫ τ : ℝ, Real.exp (-(1 / 2) * τ ^ 2)) ^ (cc.1 : ℕ) * W.X i ^ (((r + 1 : ℕ) : ℝ) * B) := by
    refine (integral_mono hwti.norm hmaj hwt_bd).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (fun _ τ => Real.exp (-(1 / 2) * τ ^ 2)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hrkπ' : ∀ a, (base T).rank (π' a) ≤ R := by
    intro a
    have h1 : (base T).rank (π' a) ≤ ∑ b, (base T).rank (π' b) :=
      Finset.single_le_sum (f := fun b => (base T).rank (π' b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  have hd' : ∀ a p, ‖W.dat (π' a) p‖ ≤ Kp * (nm p : ℝ) ^ (-th R) := fun a => hdat _ (hrkπ' a)
  have hd'' : ∀ a p, ‖W.dat ((base T).star (π' a)) p‖ ≤ Kp * (nm p : ℝ) ^ (-th R) := fun a => by
    refine hdat _ ?_
    show (base T).rank (conjugateDualForm (π' a)) ≤ R
    rw [(hB41b (π' a)).2.1]; exact hrkπ' a
  set ρ : Fin (m' + cc.1) → Form k := Fin.append (fun a => conjugateDualForm (π' a)) π with hρ
  have hrρ : ∑ j, (base T).rank (ρ j) ≤ 2 * R := by
    rw [hρ, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have e : ∑ a, (base T).rank (conjugateDualForm (π' a)) = ∑ a, (base T).rank (π' a) :=
      Finset.sum_congr rfl fun a _ => (hB41b (π' a)).2.1
    have h2 : ∑ b, (base T).rank (π b) = r + 1 := cc.2.2
    rw [e]
    omega
  obtain ⟨g1, hg1, hg1b⟩ := hK₁ i 1 le_rfl 1 (one_mem_lengthFiltration W i) m' (m' + cc.1) π' ρ hπ' hrρ
  have hex1 : ∃ G, IsMean W (th R) i 1 π' ρ G := ⟨g1, hg1⟩
  set G1 := hex1.choose with hyp167
  have hG1 : IsMean W (th R) i 1 π' ρ G1 := hex1.choose_spec
  have hG1b : ∀ (σ' : ℝ) z, 0 ≤ σ' → σ' ≤ σ + 1 → Reg (th R) σ' z → ‖G1 z‖ ≤ K₄ := by
    intro σ' z h0 h1 hz
    rw [continuation_unique_on_region (th R) G1 g1 hG1.1 hg1.1 (fun z hz => (hG1.2 z hz).trans (hg1.2 z hz).symm) z ⟨σ', h0, hz⟩]
    have := hg1b σ' z h0 h1 hz
    rwa [Real.one_rpow, mul_one] at this
  have eG : ContinuedDifferenceMean T Tw n gc R i 1 π' ρ = G1 := funext fun z => by
    unfold ContinuedDifferenceMean; exact dif_pos hex1
  have hθ8 : θ < th R / 8 := by linarith
  have hregv : ∀ v : Fin cc.1 → ℂ, (∀ a, 0 < (v a).re) → Reg (th R) σ (s, Fin.append (-s) v) :=
    fun v hv => reg_v (th R) σ θ hϑ hθ8 hσ0 s hs v hv
  set J := JdW W π' s with hJ
  set uP : (base T).P → ℝ := fun p => ((cc.1 : ℕ) * Kp) * (2 * m' * Kp) * (nm p : ℝ) ^ (-1 - th R / 2) with huP
  have hN' : Summable fun p : (base T).P => (nm p : ℝ) ^ (-1 - th R / 2) := by
    have := hMo.2.2.1 (1 + th R / 2) (by linarith)
    refine this.congr fun p => ?_
    congr 1; ring
  have huPs : Summable uP := hN'.mul_left _
  have hsabs : ∀ j, |(s j).re| ≤ σ + θ := fun j => by
    have := abs_le.1 (hs j); rw [abs_le]; constructor <;> linarith
  have hDline : ∀ t : Fin cc.1 → ℝ, ‖D (bdW W π (line B t)) J‖ ≤ Real.exp (∑' p, uP p) := fun t =>
    norm_pairFactor_le_exp_tsum _ _ uP huPs fun p => pair_le W π π' Kp (th R) B (σ + θ) hKp0 hd hd' hd'' (by linarith) _
      (fun a => by simp [line]) s hsabs p (hnm p) (hbar p)
  have hDcont : Continuous fun t : Fin cc.1 → ℝ => D (bdW W π (line B t)) J := by
    have := D_cont (Z := Fin cc.1 → ℝ) (U := Set.univ) (fun t => bdW W π (line B t)) (fun _ => J)
      (fun p => ((bdW_line_cont W π B p (hnm p)).mul continuous_const).continuousOn) uP huPs
      (fun p t _ => pair_le W π π' Kp (th R) B (σ + θ) hKp0 hd hd' hd'' (by linarith) _
        (fun a => by simp [line]) s hsabs p (hnm p) (hbar p))
    exact continuousOn_univ.1 this
  have hpt_cont : ∀ {Z : Type} [TopologicalSpace Z] (v : Z → Fin cc.1 → ℂ), Continuous v →
      Continuous fun z => ((s, Fin.append (-s) (v z)) : (Fin m' → ℂ) × (Fin (m' + cc.1) → ℂ)) := by
    intro Z _ v hv
    refine continuous_const.prodMk (continuous_pi fun j => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact continuous_const
    · simp only [Fin.append_right]; exact (continuous_apply j).comp hv
  have hlinev : ∀ t : Fin cc.1 → ℝ, ∀ a, 0 < (line B t a).re := fun t a => by simp [line]; linarith
  have hGcont : Continuous fun t : Fin cc.1 → ℝ => G1 (s, Fin.append (-s) (line B t)) :=
    hG1.1.continuousOn.comp_continuous (hpt_cont (fun t => line B t) (continuous_pi hcline))
      (fun t => ⟨σ, hσ0, hregv _ (hlinev t)⟩)
  have hGb : ∀ t : Fin cc.1 → ℝ, ‖G1 (s, Fin.append (-s) (line B t))‖ ≤ K₄ := fun t =>
    hG1b σ _ hσ0 (by linarith) (hregv _ (hlinev t))
  have hK₄0 : 0 ≤ K₄ := (norm_nonneg _).trans (hGb 0)
  have hDG : ∀ t : Fin cc.1 → ℝ, ‖D (bdW W π (line B t)) J * G1 (s, Fin.append (-s) (line B t))‖ ≤
      Real.exp (∑' p, uP p) * K₄ := fun t =>
    (norm_mul_le _ _).trans (mul_le_mul (hDline t) (hGb t) (norm_nonneg _) (Real.exp_nonneg _))
  have hPhi : Integrable fun t => TestMeanIntegrand T Tw n gc R i π x π' s (line B t) := by
    have e : (fun t => TestMeanIntegrand T Tw n gc R i π x π' s (line B t)) = fun t =>
        wt T Tw n gc i π x (line B t) * (D (bdW W π (line B t)) J * G1 (s, Fin.append (-s) (line B t))) := by
      funext t; unfold TestMeanIntegrand; rw [eG, mul_assoc]; rfl
    rw [e]
    exact hwti.mul_bdd (hDcont.mul hGcont).aestronglyMeasurable (Eventually.of_forall hDG)
  have hY0 : (0 : ℝ) < Y := by linarith
  have hr2 : ∑ a, (base T).rank (conjugateDualForm (π' a)) ≤ 2 * R := by
    have e : ∑ a, (base T).rank (conjugateDualForm (π' a)) = ∑ a, (base T).rank (π' a) :=
      Finset.sum_congr rfl fun a _ => (hB41b (π' a)).2.1
    rw [e]; omega
  have hl : 1 ≤ Real.exp 1 * Y := by
    have := Real.add_one_le_exp 1
    nlinarith
  have hcut : ∀ t : Fin cc.1 → ℝ, ∃ Gc, IsMean W (th R) i (cut (QuadraticExpSeries fun p g => W.x i p g) (bdW W π (line B t)) Y) π'
      (fun a => (base T).star (π' a)) Gc := by
    intro t
    have hbS : ∀ p, pl p ∈ W.S → bdW W π (line B t) p = 0 := by
      intro p hp
      simp [bdW, sh, TowerWithFamilies.dat, off, hp]
    have hf := ArtinGaloisProofs.A6Wick.cut_mem W i hT.1.1 hT.1.2.1 hT.1.2.2.1 hW3 hPl hY0 (bdW W π (line B t)) hbS
    obtain ⟨gcut, hgcut, -⟩ := hK₁ i (Real.exp 1 * Y) hl _ hf m' m' π' (fun a => conjugateDualForm (π' a)) hπ' hr2
    exact ⟨gcut, hgcut⟩
  set F : (Fin cc.1 → ℝ) → ℝ → ℂ := fun t τ =>
    VerticalLineIntegrand Y (bdW W π (line B t)) J (fun w => G1 (s, Fin.append (-s) (fun a => line B t a + w)))
      (-((B - σ - θ - 1 + th R / 2 : ℝ) : ℂ) + τ * I) / (-((B - σ - θ - 1 + th R / 2 : ℝ) : ℂ) + τ * I) with hF
  have hcore : ∀ t : Fin cc.1 → ℝ,
      ContinuedCutSeriesMean T Tw n gc R i π π' s Y (line B t) - D (bdW W π (line B t)) J * G1 (s, Fin.append (-s) (line B t)) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ τ, F t τ ∧
      ‖ContinuedCutSeriesMean T Tw n gc R i π π' s Y (line B t) - D (bdW W π (line B t)) J * G1 (s, Fin.append (-s) (line B t))‖ ≤
        Cst (B := base T) cc.1 m' Kp K₄ (th R) σ θ B * Y ^ (-(B - σ - θ - 1 + th R / 2)) := by
    intro t
    have e1 : ContinuedCutSeriesMean T Tw n gc R i π π' s Y (line B t) = (hcut t).choose (s, -s) := by
      unfold ContinuedCutSeriesMean ContinuedMean
      exact dif_pos (hcut t)
    rw [e1]
    exact core W hW3 hPl i (th R) hϑ (th_le_one R) (consts_theta_le_th_rank R) π π' Kp hKp0 hd hd' hd'' σ θ B hθ0 hθ hθσ hB
      hY G1 hG1 K₄ hG1b s hs (line B t) (fun a => by simp [line]) (hcut t).choose (hcut t).choose_spec
  set δ := B - σ - θ - 1 + th R / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
  have cw : Continuous fun z : (Fin cc.1 → ℝ) × ℝ => (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I) := by fun_prop
  have hw0 : ∀ z : (Fin cc.1 → ℝ) × ℝ, (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I) ≠ 0 := fun z h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hvre : ∀ z : (Fin cc.1 → ℝ) × ℝ, ∀ a, (line B z.1 a + (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I)).re = B - δ := fun z a => by
    simp [line]; ring
  have hFc : Continuous (Function.uncurry F) := by
    have hv : Continuous fun z : (Fin cc.1 → ℝ) × ℝ => fun a => line B z.1 a + (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I) :=
      continuous_pi fun a => ((hcline a).comp continuous_fst).add cw
    have hG : Continuous fun z : (Fin cc.1 → ℝ) × ℝ =>
        G1 (s, Fin.append (-s) (fun a => line B z.1 a + (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I))) :=
      hG1.1.continuousOn.comp_continuous (hpt_cont _ hv)
        (fun z => ⟨σ, hσ0, hregv _ (fun a => by rw [hvre, hδ]; linarith [th_le_one R])⟩)
    have hD : Continuous fun z : (Fin cc.1 → ℝ) × ℝ =>
        D (sh (bdW W π (line B z.1)) (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I)) J := by
      have := D_cont (Z := (Fin cc.1 → ℝ) × ℝ) (U := Set.univ)
        (fun z => sh (bdW W π (line B z.1)) (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I)) (fun _ => J)
        (fun p => by
          have h0 : ((nm p : ℕ) : ℂ) ≠ 0 := by
            have := hnm p; norm_cast; intro h; rw [h] at this; norm_num at this
          simp only [sh]
          exact (((bdW_line_cont W π B p (hnm p)).comp continuous_fst).mul
            (Continuous.const_cpow cw.neg (Or.inl h0))).mul continuous_const |>.continuousOn) uP huPs
        (fun p z _ => by
          rw [bdW_sh W π _ _ hnm]
          exact pair_le W π π' Kp (th R) (B - δ) (σ + θ) hKp0 hd hd' hd'' (by rw [hδ]; linarith) _
            (fun a => by rw [hvre]) s hsabs p (hnm p) (hbar p))
      exact continuousOn_univ.1 this
    show Continuous fun z : (Fin cc.1 → ℝ) × ℝ => (Y : ℂ) ^ (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I) *
        KernelEntireNumerator (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I) * D (sh (bdW W π (line B z.1)) (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I)) J *
        G1 (s, Fin.append (-s) (fun a => line B z.1 a + (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I))) /
        (-((δ : ℝ) : ℂ) + (z.2 : ℂ) * I)
    exact ((((Continuous.const_cpow cw (Or.inl hYc)).mul (differentiable_Gk.continuous.comp cw)).mul hD).mul hG).div cw hw0
  have hIm : StronglyMeasurable fun t : Fin cc.1 → ℝ => ∫ τ, F t τ := hFc.stronglyMeasurable.integral_prod_right
  have eC : (fun t => ContinuedCutSeriesMean T Tw n gc R i π π' s Y (line B t)) = fun t =>
      D (bdW W π (line B t)) J * G1 (s, Fin.append (-s) (line B t)) + (2 * Real.pi : ℂ)⁻¹ * ∫ τ, F t τ := by
    funext t
    rw [← (hcore t).1]; ring
  have hCm : AEStronglyMeasurable (fun t => ContinuedCutSeriesMean T Tw n gc R i π π' s Y (line B t)) := by
    rw [eC]
    exact ((hDcont.mul hGcont).aestronglyMeasurable).add (hIm.aestronglyMeasurable.const_mul _)
  have hCb : ∀ t : Fin cc.1 → ℝ, ‖ContinuedCutSeriesMean T Tw n gc R i π π' s Y (line B t)‖ ≤
      Real.exp (∑' p, uP p) * K₄ + Cst (B := base T) cc.1 m' Kp K₄ (th R) σ θ B * Y ^ (-(B - σ - θ - 1 + th R / 2)) := by
    intro t
    have h1 := hDG t
    have h2 := (hcore t).2
    have := norm_le_insert' (ContinuedCutSeriesMean T Tw n gc R i π π' s Y (line B t)) (D (bdW W π (line B t)) J * G1 (s, Fin.append (-s) (line B t)))
    linarith
  refine ⟨hwti.mul_bdd hCm (Eventually.of_forall hCb), hPhi, hwti, ?_⟩
  exact hwtint

end ArtinGaloisProofs.MeanTailBound
