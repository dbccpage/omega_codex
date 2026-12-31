import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeTranslation
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.ConeSections
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.Density
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.dec
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.SectionKernelFamily
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def IsGaugeBoundedFunction (c : Par K m) (W : ArchimedeanGL₃ K m → ℂ) (M : ℝ) : Prop := IsDecayAdmissible W ∧ Continuous W ∧ ∀ g, ‖W g‖ ≤ M * phI c g
def Good (ν : Measure (ArchimedeanGL₃ K m)) (c : Par K m) (f : ArchimedeanGL₃ K m → ℝ) : Prop := ∀ b, (LL K m).Test b → ∃ C : ℝ, ∀ W M, IsGaugeBoundedFunction c W M →
  ∀ g, ‖RightConvolution₃ ν (fun x => b (rI x)) W g‖ * f g ≤ C * M * phI c g
def IsMultiplierWeight (ν : Measure (ArchimedeanGL₃ K m)) (c : Par K m) (h : ArchimedeanGL₃ K m → ℝ) : Prop :=
  (∀ g, 0 ≤ h g) ∧ ∀ f, (∀ g, 0 ≤ f g) → Good ν c f → Good ν c fun g => f g * h g
variable {ν : Measure (ArchimedeanGL₃ K m)} {c : Par K m}
theorem IsMultiplierWeight.one : IsMultiplierWeight ν c fun _ => 1 :=
  ⟨fun _ => zero_le_one, fun f _ hf => by simpa using hf⟩
theorem IsMultiplierWeight.mul {h h' : ArchimedeanGL₃ K m → ℝ} (a : IsMultiplierWeight ν c h) (b : IsMultiplierWeight ν c h') : IsMultiplierWeight ν c fun g => h g * h' g :=
  ⟨fun g => mul_nonneg (a.1 g) (b.1 g), fun f f0 hf => by
    have := b.2 _ (fun g => mul_nonneg (f0 g) (a.1 g)) (a.2 f f0 hf)
    simpa only [mul_assoc] using this⟩
theorem IsMultiplierWeight.prod {ι : Type} (s : Finset ι) (h : ι → ArchimedeanGL₃ K m → ℝ) (H : ∀ i ∈ s, IsMultiplierWeight ν c (h i)) :
    IsMultiplierWeight ν c fun g => ∏ i ∈ s, h i g := by
  induction s using Finset.induction_on with
  | empty => simpa using IsMultiplierWeight.one
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (H a (Finset.mem_insert_self _ _)).mul (ih fun i hi => H i (Finset.mem_insert_of_mem hi))
theorem root_Mu {A : ArchimedeanGL₃ K m → ℝ} (hA : ∀ g, 0 ≤ A g) {C : ℝ} (C0 : 0 ≤ C)
    (hs : ∀ b, (LL K m).Test b → ∀ W, IsDecayAdmissible W → ∀ g, A g * ‖RightConvolution₃ ν (fun y => b (rI y)) W g‖ ≤
      C * ∑ e, ‖RightConvolution₃ ν (fun y => dE e b (rI y)) W g‖) : IsMultiplierWeight ν c fun g => 1 + A g := by
  refine ⟨fun g => by linarith [hA g], fun f f0 hf b hb => ?_⟩
  obtain ⟨C₁, h₁⟩ := hf b hb
  choose D hD using fun e => hf (dE e b) (test_dE hb e)
  refine ⟨C₁ + C * ∑ e, D e, fun W M hW g => ?_⟩
  have s := hs b hb W hW.1 g
  set R := ‖RightConvolution₃ ν (fun y => b (rI y)) W g‖
  have e1 : R * (f g * (1 + A g)) = R * f g + f g * (A g * R) := by ring
  have e2 : f g * (A g * R) ≤ C * ∑ e, D e * M * phI c g := by
    calc f g * (A g * R) ≤ f g * (C * ∑ e, ‖RightConvolution₃ ν (fun y => dE e b (rI y)) W g‖) := mul_le_mul_of_nonneg_left s (f0 g)
      _ = C * ∑ e, ‖RightConvolution₃ ν (fun y => dE e b (rI y)) W g‖ * f g := by
        rw [← Finset.sum_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hD e W M hW g) C0
  have e3 : C * ∑ e, D e * M * phI c g = (C * ∑ e, D e) * M * phI c g := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have e4 := h₁ W M hW g
  rw [e1, add_mul, add_mul]
  linarith
theorem iwasawa_positive_diagonal₂ (g : ArchimedeanGL₃ K m) : ∃ (β : ArchimedeanGL₃ K m) (k : ArchimedeanMaximalCompact K m), β * kI k = g ∧ (∀ w, (β.1 w).val.BlockTriangular id) ∧
    (∀ w, (β.2 w).val.BlockTriangular id) ∧ (∀ w a, (β.1 w).val a a = LocalHarmonicAnalysis.Lr.dI (g.1 w) a) ∧
    ∀ w a, (β.2 w).val a a = (LocalHarmonicAnalysis.Lr.dI (g.2 w) a : ℂ) := by
  choose b k hk hb e hd using fun w => LocalHarmonicAnalysis.Lr.B.exists_iwasawa_diag_eq_dI (g.1 w)
  choose b' k' hk' hb' e' hd' using fun w => LocalHarmonicAnalysis.Lr.B.exists_iwasawa_diag_eq_dI (g.2 w)
  refine ⟨(b, b'), (fun w => ⟨k w, hk w⟩, fun w => ⟨k' w, hk' w⟩), ?_, hb, hb', fun w a => ?_, fun w a => ?_⟩
  · exact Prod.ext (funext fun w => (e w).symm) (funext fun w => (e' w).symm)
  · simpa using hd w a
  · simpa using hd' w a
theorem iwasawaDiagonal_div_nonneg_real (g : ArchimedeanGL₃ K m) (w) (i j : Fin m) : 0 ≤ LocalHarmonicAnalysis.Lr.dI (g.1 w) i / LocalHarmonicAnalysis.Lr.dI (g.1 w) j :=
  (div_pos (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _) (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _)).le
theorem iwasawaDiagonal_div_nonneg_complex (g : ArchimedeanGL₃ K m) (w) (i j : Fin m) : 0 ≤ LocalHarmonicAnalysis.Lr.dI (g.2 w) i / LocalHarmonicAnalysis.Lr.dI (g.2 w) j :=
  (div_pos (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _) (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _)).le
theorem ne_of_succ {i j : Fin m} (hij : j.val = i.val + 1) : i ≠ j := fun e => by
  rw [e] at hij
  omega
theorem root_R [ν.IsHaarMeasure] (w : RP K) {i j : Fin m} (hij : j.val = i.val + 1) :
    IsMultiplierWeight ν c fun g => 1 + LocalHarmonicAnalysis.Lr.dI (g.1 w) i / LocalHarmonicAnalysis.Lr.dI (g.1 w) j := by
  obtain ⟨Kb, hK⟩ := ArchimedeanWhittakerTheory.ArchimedeanHeightBounds.exists_ht_kI_bound (K := K) (m := m)
  have hne := ne_of_succ hij
  obtain ⟨C, C0, h⟩ := step_of (ν := ν) (a := fun g => LocalHarmonicAnalysis.Lr.dI (g.1 w) i / LocalHarmonicAnalysis.Lr.dI (g.1 w) j) (fun g => iwasawaDiagonal_div_nonneg_real g w i j)
    (RealPlaceMatrixUnit w i j) (XR_mul_self_eq_zero w hne) (c := 1) (Kb := Kb) one_pos fun g => by
      obtain ⟨β, k, e, h1, h2, h3, h4⟩ := iwasawa_positive_diagonal₂ g
      refine ⟨β, kI k, _, e, hK k, ?_, fun s => cb_conj_exp_realPlaceMatrixUnit β w hij (fun a => LocalHarmonicAnalysis.Lr.dI (g.1 w) a) (h1 w) (h3 w) hne s⟩
      have := iwasawaDiagonal_div_nonneg_real g w i j
      rw [abs_neg, abs_of_nonneg (by positivity), one_mul]
      nlinarith [Real.pi_gt_three]
  refine root_Mu (fun g => iwasawaDiagonal_div_nonneg_real g w i j) (C := C * ht (1 : ArchimedeanGL₃ K m) ^ 2) (mul_nonneg C0 (by positivity)) fun b hb W hW g => ?_
  simpa only [mul_one] using h b hb W hW g 1
theorem root_C [ν.IsHaarMeasure] (w : CP K) {i j : Fin m} (hij : j.val = i.val + 1) :
    IsMultiplierWeight ν c fun g => 1 + LocalHarmonicAnalysis.Lr.dI (g.2 w) i / LocalHarmonicAnalysis.Lr.dI (g.2 w) j := by
  obtain ⟨Kb, hK⟩ := ArchimedeanWhittakerTheory.ArchimedeanHeightBounds.exists_ht_kI_bound (K := K) (m := m)
  have hne := ne_of_succ hij
  obtain ⟨C, C0, h⟩ := step_of (ν := ν) (a := fun g => LocalHarmonicAnalysis.Lr.dI (g.2 w) i / LocalHarmonicAnalysis.Lr.dI (g.2 w) j) (fun g => iwasawaDiagonal_div_nonneg_complex g w i j)
    (ComplexPlaceMatrixUnit w i j) (XC_mul_self_eq_zero w hne) (c := 1) (Kb := Kb) one_pos fun g => by
      obtain ⟨β, k, e, h1, h2, h3, h4⟩ := iwasawa_positive_diagonal₂ g
      refine ⟨β, kI k, _, e, hK k, ?_, fun s => cb_conj_exp_XC β w hij (fun a => LocalHarmonicAnalysis.Lr.dI (g.2 w) a) (h2 w) (h4 w) hne s⟩
      have := iwasawaDiagonal_div_nonneg_complex g w i j
      rw [abs_neg, abs_of_nonneg (by positivity), one_mul]
      nlinarith [Real.pi_gt_three]
  refine root_Mu (fun g => iwasawaDiagonal_div_nonneg_complex g w i j) (C := C * ht (1 : ArchimedeanGL₃ K m) ^ 2) (mul_nonneg C0 (by positivity)) fun b hb W hW g => ?_
  simpa only [mul_one] using h b hb W hW g 1
theorem Mu_rts_of_isHaarMeasure [ν.IsHaarMeasure] : IsMultiplierWeight ν c (simpleRootProduct : ArchimedeanGL₃ K m → ℝ) := by
  refine IsMultiplierWeight.prod Finset.univ (fun i g => _) fun i _ => IsMultiplierWeight.prod Finset.univ (fun j g => _) fun j _ => ?_
  by_cases h : j.val = i.val + 1
  · simp only [if_pos h]
    exact (IsMultiplierWeight.prod Finset.univ (fun w g => _) fun w _ => root_R w h).mul (IsMultiplierWeight.prod Finset.univ (fun w g => _) fun w _ => root_C w h)
  · simp only [if_neg h]
    exact IsMultiplierWeight.one
theorem good_simpleRootSize_pow [ν.IsHaarMeasure] (N : ℕ) : Good ν c fun g : ArchimedeanGL₃ K m => simpleRootProduct g ^ N := by
  induction N with
  | zero =>
    intro b hb
    obtain ⟨C, h⟩ := rk_base ν c hb
    exact ⟨C, fun W M hW g => by simpa using h W M hW.2.1 hW.2.2 g⟩
  | succ N ih =>
    have := (Mu_rts_of_isHaarMeasure (ν := ν) (c := c)).2 _ (fun g => pow_nonneg ((Mu_rts_of_isHaarMeasure (ν := ν) (c := c)).1 g) N) ih
    simpa only [pow_succ] using this
theorem ad_of {W : ArchimedeanGL₃ K m → ℂ} {M : ℝ} (hc : Continuous W) (hn : IsArchimedeanUnipotentEquivariant false W) (hb : ∀ g, ‖W g‖ ≤ M * phI c g) : IsGaugeBoundedFunction c W M := by
  obtain ⟨C, r, C0, h⟩ := archimedeanGauge_le_height_pow c
  have M0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 1)) (archimedeanGauge_pos₂ c 1)
  refine ⟨⟨hc.measurable, ⟨M * C, r, fun g => ?_⟩, hn⟩, hc, hb⟩
  rw [mul_assoc]
  exact (hb g).trans (mul_le_mul_of_nonneg_left (h g) M0)
theorem test_conj {a : ArchimedeanMatrixAlgebra₂ K m → ℂ} (ha : (LL K m).Test a) : (LL K m).Test fun M => conj (a M) :=
  ⟨Complex.conjCLE.contDiff.comp ha.1, ha.2.comp_left (g := fun z : ℂ => conj z) (map_zero _)⟩
theorem ne_conj {W : ArchimedeanGL₃ K m → ℂ} (hn : IsArchimedeanUnipotentEquivariant true W) : IsArchimedeanUnipotentEquivariant false fun g => conj (W g) := fun u hu g => by
  simp only [hn u hu g, cb, Bool.false_eq_true, if_false, if_true, map_mul]
theorem rk_conj (a W : ArchimedeanGL₃ K m → ℂ) (g) : RightConvolution₃ ν (fun x => conj (a x)) (fun g => conj (W g)) g = conj (RightConvolution₃ ν a W g) := by
  unfold RightConvolution₃
  rw [← integral_conj]
  exact integral_congr_ae (.of_forall fun x => by simp [map_mul])
theorem decay : ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.Dec := by
  intro K _ _ m ν a b c N hν ha
  cases b with
  | false =>
    obtain ⟨C, h⟩ := good_simpleRootSize_pow (ν := ν) (c := c) N a ha
    exact ⟨C, fun W M hc hn hb g => h W M (ad_of hc hn hb) g⟩
  | true =>
    obtain ⟨C, h⟩ := good_simpleRootSize_pow (ν := ν) (c := c) N _ (test_conj ha)
    refine ⟨C, fun W M hc hn hb g => ?_⟩
    have := h (fun g => conj (W g)) M (ad_of (Complex.continuous_conj.comp hc) (ne_conj hn)
      fun g => by simpa using hb g) g
    rwa [rk_conj (fun x => a (rI x)) W, Complex.norm_conj] at this
end ArchimedeanWhittakerTheory.dec
