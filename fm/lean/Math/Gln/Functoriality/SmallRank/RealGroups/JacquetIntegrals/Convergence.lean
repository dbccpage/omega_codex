import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.TorusScaling
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Injectivity
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.AJac0
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
open AutomorphicRepresentationsGL.BadulescuRenardClassification (iwasawa_decomposition₂)
open ArchimedeanWhittakerTheory (ArchimedeanAntidiagonal)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.Lr (ph MaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

abbrev Sg (K : Type) [Field K] [NumberField K] (m : ℕ) := (RP K → Fin m → ℝ) × (CP K → Fin m → ℝ)
def ArchimedeanLocalProduct (σ : Sg K m) (g : ArchimedeanGL₃ K m) : ℝ := (∏ w, ph (σ.1 w) (g.1 w)) * ∏ w, ph (σ.2 w) (g.2 w)
def rv (σ : Sg K m) : Sg K m := (fun w i => σ.1 w i.rev, fun w i => σ.2 w i.rev)
def TT (σ : Sg K m) : ℝ := (∏ w, LocalUnipotentIntegral (volume : Measure ℝ) (σ.1 w)) * ∏ w, LocalUnipotentIntegral (volume : Measure ℂ) (σ.2 w)
theorem Ps_pos (σ : Sg K m) (g : ArchimedeanGL₃ K m) : 0 < ArchimedeanLocalProduct σ g :=
  mul_pos (Finset.prod_pos fun w _ => LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _) (Finset.prod_pos fun w _ => LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _)
theorem Ps_cont (σ : Sg K m) : Continuous (ArchimedeanLocalProduct σ : ArchimedeanGL₃ K m → ℝ) := by
  unfold ArchimedeanLocalProduct
  refine Continuous.mul (continuous_finsetProd _ fun w _ => ?_) (continuous_finsetProd _ fun w _ => ?_)
  · exact (LocalHarmonicAnalysis.Lr.L.continuous_ph LocalHarmonicAnalysis.Lr.ext _).comp ((continuous_apply w).comp continuous_fst)
  · exact (LocalHarmonicAnalysis.Lr.L.continuous_ph LocalHarmonicAnalysis.Lr.ext _).comp ((continuous_apply w).comp continuous_snd)
theorem Ps_K (σ : Sg K m) (x κ : ArchimedeanGL₃ K m) (h1 : ∀ w, κ.1 w ∈ MaximalCompactGL ℝ m) (h2 : ∀ w, κ.2 w ∈ MaximalCompactGL ℂ m) : ArchimedeanLocalProduct σ (x * κ) = ArchimedeanLocalProduct σ x := by
  unfold ArchimedeanLocalProduct
  congr 1
  · exact Finset.prod_congr rfl fun w _ => LocalHarmonicAnalysis.Lr.L.ph_mul_maximalCompact LocalHarmonicAnalysis.Lr.ext _ _ (h1 w)
  · exact Finset.prod_congr rfl fun w _ => LocalHarmonicAnalysis.Lr.L.ph_mul_maximalCompact LocalHarmonicAnalysis.Lr.ext _ _ (h2 w)
theorem Ps_N (σ : Sg K m) {u : ArchimedeanGL₃ K m} (hu : IsArchimedeanUnitriangular u) (x : ArchimedeanGL₃ K m) : ArchimedeanLocalProduct σ (u * x) = ArchimedeanLocalProduct σ x := by
  unfold ArchimedeanLocalProduct
  congr 1
  · exact Finset.prod_congr rfl fun w _ => ph_unipotent_mul _ (hu.1 w) _
  · exact Finset.prod_congr rfl fun w _ => ph_unipotent_mul _ (hu.2 w) _
theorem prodInt {φ₁ : RP K → (AboveDiagonalIndex₃ m → ℝ) → ℝ} {φ₂ : CP K → (AboveDiagonalIndex₃ m → ℂ) → ℝ} (h1 : ∀ w, Integrable (φ₁ w) (pv volume))
    (h2 : ∀ w, Integrable (φ₂ w) (pv volume)) :
    Integrable (fun Y : ArchimedeanUnipotentCoordinates K m => (∏ w, φ₁ w (Y.1 w)) * ∏ w, φ₂ w (Y.2 w)) ∧
      ∫ Y : ArchimedeanUnipotentCoordinates K m, (∏ w, φ₁ w (Y.1 w)) * ∏ w, φ₂ w (Y.2 w) =
        (∏ w, ∫ y, φ₁ w y ∂(pv volume)) * ∏ w, ∫ y, φ₂ w y ∂(pv volume) := by
  have a1 : Integrable (fun Y : RP K → AboveDiagonalIndex₃ m → ℝ => ∏ w, φ₁ w (Y w)) := by
    rw [volume_pi]; exact Integrable.fintype_prod_dep h1
  have a2 : Integrable (fun Y : CP K → AboveDiagonalIndex₃ m → ℂ => ∏ w, φ₂ w (Y w)) := by
    rw [volume_pi]; exact Integrable.fintype_prod_dep h2
  constructor
  · rw [Measure.volume_eq_prod]; exact a1.mul_prod a2
  · have b1 : ∫ Y : RP K → AboveDiagonalIndex₃ m → ℝ, ∏ w, φ₁ w (Y w) = ∏ w, ∫ y, φ₁ w y ∂(pv volume) := by
      rw [volume_pi]; exact integral_fintype_prod_eq_prod (fun w => φ₁ w)
    have b2 : ∫ Y : CP K → AboveDiagonalIndex₃ m → ℂ, ∏ w, φ₂ w (Y w) = ∏ w, ∫ y, φ₂ w y ∂(pv volume) := by
      rw [volume_pi]; exact integral_fintype_prod_eq_prod (fun w => φ₂ w)
    rw [Measure.volume_eq_prod, integral_prod_mul (fun Y : RP K → AboveDiagonalIndex₃ m → ℝ => ∏ w, φ₁ w (Y w)) (fun Y : CP K → AboveDiagonalIndex₃ m → ℂ => ∏ w, φ₂ w (Y w)), b1, b2]
theorem fst_mul_mul_apply (a b c : ArchimedeanGL₃ K m) (w) : (a * b * c).1 w = a.1 w * b.1 w * c.1 w := rfl
theorem snd_mul_mul_apply (a b c : ArchimedeanGL₃ K m) (w) : (a * b * c).2 w = a.2 w * b.2 w * c.2 w := rfl
theorem J1 (w) : (ArchimedeanAntidiagonal K m).1 w = SymplecticTransfer.Jn m ℝ := SymplecticTransfer.map_antidiagonalMatrix _
theorem J2 (w) : (ArchimedeanAntidiagonal K m).2 w = SymplecticTransfer.Jn m ℂ := SymplecticTransfer.map_antidiagonalMatrix _
def dG (t₁ : RP K → Fin m → ℝ) (t₂ : CP K → Fin m → ℂ) (h₁ : ∀ w a, t₁ w a ≠ 0) (h₂ : ∀ w a, t₂ w a ≠ 0) : ArchimedeanGL₃ K m :=
  (fun w => dg (t₁ w) (h₁ w), fun w => dg (t₂ w) (h₂ w))
theorem uY1 (Y : ArchimedeanUnipotentCoordinates K m) (w) : (unipotentOfCoordinates₃ Y).1 w = uG (Y.1 w) := rfl
theorem uY2 (Y : ArchimedeanUnipotentCoordinates K m) (w) : (unipotentOfCoordinates₃ Y).2 w = uG (Y.2 w) := rfl
theorem dG1 (t₁ t₂ h₁ h₂) (w) : (dG (K := K) (m := m) t₁ t₂ h₁ h₂).1 w = dg (t₁ w) (h₁ w) := rfl
theorem dG2 (t₁ t₂ h₁ h₂) (w) : (dG (K := K) (m := m) t₁ t₂ h₁ h₂).2 w = dg (t₂ w) (h₂ w) := rfl
theorem integral_archimedeanLocalProduct_dG (σ : Sg K m) (s₁ : ∀ w, StrictAnti (σ.1 w)) (s₂ : ∀ w, StrictAnti (σ.2 w)) (t₁ t₂ h₁ h₂) :
    Integrable (fun Y : ArchimedeanUnipotentCoordinates K m => ArchimedeanLocalProduct σ (ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * dG t₁ t₂ h₁ h₂)) ∧
      ∫ Y : ArchimedeanUnipotentCoordinates K m, ArchimedeanLocalProduct σ (ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * dG t₁ t₂ h₁ h₂) = ArchimedeanLocalProduct (rv σ) (dG t₁ t₂ h₁ h₂) * TT σ := by
  have e : ∀ Y : ArchimedeanUnipotentCoordinates K m, ArchimedeanLocalProduct σ (ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * dG t₁ t₂ h₁ h₂) =
      (∏ w, ph (σ.1 w) (SymplecticTransfer.Jn m ℝ * uG (Y.1 w) * dg (t₁ w) (h₁ w))) * ∏ w, ph (σ.2 w) (SymplecticTransfer.Jn m ℂ * uG (Y.2 w) * dg (t₂ w) (h₂ w)) := fun Y => by
    have A1 : ∀ w, (ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * dG t₁ t₂ h₁ h₂).1 w = SymplecticTransfer.Jn m ℝ * uG (Y.1 w) * dg (t₁ w) (h₁ w) := fun w => by
      rw [fst_mul_mul_apply, J1 w, uY1, dG1]
    have A2 : ∀ w, (ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * dG t₁ t₂ h₁ h₂).2 w = SymplecticTransfer.Jn m ℂ * uG (Y.2 w) * dg (t₂ w) (h₂ w) := fun w => by
      rw [snd_mul_mul_apply, J2 w, uY2, dG2]
    rw [ArchimedeanLocalProduct]
    simp only [A1, A2]
  have T1 := fun w => tor volume hNR (s₁ w) (t₁ w) (h₁ w)
  have T2 := fun w => tor volume hNC (s₂ w) (t₂ w) (h₂ w)
  obtain ⟨i, q⟩ := prodInt (K := K) (fun w => (T1 w).1) (fun w => (T2 w).1)
  simp only [e]
  refine ⟨i, q.trans ?_⟩
  simp only [fun w => (T1 w).2, fun w => (T2 w).2, Finset.prod_mul_distrib]
  unfold ArchimedeanLocalProduct rv TT dG
  ring
theorem main (σ : Sg K m) (s₁ : ∀ w, StrictAnti (σ.1 w)) (s₂ : ∀ w, StrictAnti (σ.2 w)) (g : ArchimedeanGL₃ K m) :
    Integrable (fun u : ArchUnipotent K m => ArchimedeanLocalProduct σ (ArchimedeanAntidiagonal K m * u.1 * g)) (lY K m) ∧
      ∫ u : ArchUnipotent K m, ArchimedeanLocalProduct σ (ArchimedeanAntidiagonal K m * u.1 * g) ∂lY K m = ArchimedeanLocalProduct (rv σ) g * TT σ := by
  choose u1 t1 h1 k1 hu1 hk1 e1 using fun w => ldec (g.1 w)
  choose u2 t2 h2 k2 hu2 hk2 e2 using fun w => ldec (g.2 w)
  let u₀ : ArchimedeanGL₃ K m := (u1, u2)
  let κ : ArchimedeanGL₃ K m := (k1, k2)
  let d : ArchimedeanGL₃ K m := dG t1 t2 h1 h2
  have hu : IsArchimedeanUnitriangular u₀ := ⟨hu1, hu2⟩
  have eg : g = u₀ * d * κ := Prod.ext (funext e1) (funext e2)
  let v : ArchUnipotent K m := ⟨u₀, L1.mem_archimedeanUnipotent_iff.2 hu⟩
  have := L1.archimedeanUnipotent_haar_isMulRightInvariant (lY K m)
  have : MeasurableMul (ArchUnipotent K m) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
  let F : ArchUnipotent K m → ℝ := fun u => ArchimedeanLocalProduct σ (ArchimedeanAntidiagonal K m * u.1 * d)
  obtain ⟨i, q⟩ := integral_archimedeanLocalProduct_dG σ s₁ s₂ t1 t2 h1 h2
  have iF : Integrable F (lY K m) := (integrable_unipotentCoordinateMeasure_iff F).2 i
  have qF : ∫ u, F u ∂lY K m = ArchimedeanLocalProduct (rv σ) d * TT σ := by rw [integral_unipotentCoordinateMeasure]; exact q
  have e : ∀ u : ArchUnipotent K m, ArchimedeanLocalProduct σ (ArchimedeanAntidiagonal K m * u.1 * g) = F (u * v) := fun u => by
    show _ = ArchimedeanLocalProduct σ (ArchimedeanAntidiagonal K m * (u.1 * u₀) * d)
    rw [eg, ← mul_assoc, Ps_K σ _ κ hk1 hk2]
    simp only [mul_assoc]
  simp only [e]
  refine ⟨iF.comp_mul_right v, ?_⟩
  rw [integral_mul_right_eq_self F v, qF, eg, Ps_K _ _ κ hk1 hk2, Ps_N _ hu]
theorem sect_le {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {μ : ArchimedeanWhittakerTheory.Par K m} {f : ArchimedeanGL₃ K m → ℂ} (hf : ArchimedeanWhittakerTheory.Sect e l μ f) {M : ℝ}
    (hM : ∀ κ, ‖f (ArchimedeanWhittakerTheory.kI κ)‖ ≤ M) (g : ArchimedeanGL₃ K m) :
    ‖f g‖ ≤ M * ArchimedeanLocalProduct (fun w i => (μ.1 w i).re, fun w i => (μ.2 w i).re) g := by
  choose b1 k1 hk1 hb1 e1 using fun w => iwasawa_decomposition₂ (g.1 w)
  choose b2 k2 hk2 hb2 e2 using fun w => iwasawa_decomposition₂ (g.2 w)
  have eg : g = ((b1, b2) : ArchimedeanGL₃ K m) * (k1, k2) := Prod.ext (funext e1) (funext e2)
  have hB : ArchimedeanWhittakerTheory.InArchimedeanBorel ((b1, b2) : ArchimedeanGL₃ K m) := ⟨hb1, hb2⟩
  have := hf.2 _ (k1, k2) hB
  rw [← eg] at this
  have p1 : ∀ w, ‖AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chR (e w i) (μ.1 w i)) (b1 w)‖ = ph (fun i => (μ.1 w i).re) (g.1 w) := fun w => by
    rw [e1 w]; exact norm_cB_eq_ph_mul (nmR _ _) (hb1 w) (hk1 w)
  have p2 : ∀ w, ‖AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chC (l w i) (μ.2 w i)) (b2 w)‖ = ph (fun i => (μ.2 w i).re) (g.2 w) := fun w => by
    rw [e2 w]; exact norm_cB_eq_ph_mul (nmC _ _) (hb2 w) (hk2 w)
  rw [this, norm_mul, ArchimedeanWhittakerTheory.cBI, norm_mul, norm_prod, norm_prod]
  simp only [p1, p2]
  have hk : ‖f ((k1, k2) : ArchimedeanGL₃ K m)‖ ≤ M := hM (fun w => ⟨k1 w, hk1 w⟩, fun w => ⟨k2 w, hk2 w⟩)
  have pp := (Ps_pos (K := K) (m := m) (fun w i => (μ.1 w i).re, fun w i => (μ.2 w i).re) g).le
  rw [ArchimedeanLocalProduct] at pp ⊢
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hk pp
end UnitaryWhittaker.AJac0
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0
open ArchimedeanWhittakerTheory (ArchimedeanAntidiagonal)
open LocalHarmonicAnalysis.Lr (ph)
theorem AJac0.st0 {m : ℕ} (i : Fin m) : ArchimedeanWhittakerTheory.R.st (0 : Fin m → ℕ) i = i := by
  unfold ArchimedeanWhittakerTheory.R.st
  rw [dif_neg]
  rintro ⟨j, -, h⟩
  simp at h
theorem jac0_holds : ArchimedeanWhittakerTheory.R.JacquetGindikinKarpelevichOpenCone := by
  intro K _ _ m lN hlN μ₀ hμ₀
  have hc : ∀ i j : Fin m, i < j → (∀ w, (μ₀.1 w j).re < (μ₀.1 w i).re) ∧ ∀ w, (μ₀.2 w j).re < (μ₀.2 w i).re := fun i j hij => by
    have := hμ₀ i j hij
    refine ⟨fun w => ?_, this.2⟩
    have h := this.1 w (by simpa [AJac0.st0] using hij.ne)
    simpa [ArchimedeanWhittakerTheory.R.cn, AJac0.st0] using h
  choose ε₁ p₁ C₁ n₁ using fun w => near (volume : Measure ℝ) (σ₀ := fun i => (μ₀.1 w i).re) (fun i j hij => (hc i j hij).1 w)
  choose ε₂ p₂ C₂ n₂ using fun w => near (volume : Measure ℂ) (σ₀ := fun i => (μ₀.2 w i).re) (fun i j hij => (hc i j hij).2 w)
  obtain ⟨c, c0, rfl⟩ := haar_eq lN
  have ev : ∀ᶠ μ : ArchimedeanWhittakerTheory.Par K m in 𝓝 μ₀, (∀ w i, |(μ.1 w i).re - (μ₀.1 w i).re| ≤ ε₁ w) ∧
      ∀ w i, |(μ.2 w i).re - (μ₀.2 w i).re| ≤ ε₂ w := by
    refine Filter.Eventually.and (Filter.eventually_all.2 fun w => Filter.eventually_all.2 fun i => ?_)
      (Filter.eventually_all.2 fun w => Filter.eventually_all.2 fun i => ?_)
    · have cf : Continuous fun μ : ArchimedeanWhittakerTheory.Par K m => |(μ.1 w i).re - (μ₀.1 w i).re| :=
        continuous_abs.comp ((Complex.continuous_re.comp ((continuous_apply i).comp ((continuous_apply w).comp continuous_fst))).sub continuous_const)
      have h2 : ∀ᶠ μ : ArchimedeanWhittakerTheory.Par K m in 𝓝 μ₀, |(μ.1 w i).re - (μ₀.1 w i).re| < ε₁ w :=
        (isOpen_lt cf continuous_const).mem_nhds (show |(μ₀.1 w i).re - (μ₀.1 w i).re| < ε₁ w by simpa using p₁ w)
      exact h2.mono fun μ h => h.le
    · have cf : Continuous fun μ : ArchimedeanWhittakerTheory.Par K m => |(μ.2 w i).re - (μ₀.2 w i).re| :=
        continuous_abs.comp ((Complex.continuous_re.comp ((continuous_apply i).comp ((continuous_apply w).comp continuous_snd))).sub continuous_const)
      have h2 : ∀ᶠ μ : ArchimedeanWhittakerTheory.Par K m in 𝓝 μ₀, |(μ.2 w i).re - (μ₀.2 w i).re| < ε₂ w :=
        (isOpen_lt cf continuous_const).mem_nhds (show |(μ₀.2 w i).re - (μ₀.2 w i).re| < ε₂ w by simpa using p₂ w)
      exact h2.mono fun μ h => h.le
  refine ⟨c * ((∏ w, C₁ w) * ∏ w, C₂ w), ?_⟩
  filter_upwards [ev] with μ hμ e l f M hf hM g
  let σ : Sg K m := (fun w i => (μ.1 w i).re, fun w i => (μ.2 w i).re)
  have s₁ : ∀ w, StrictAnti (σ.1 w) := fun w => (n₁ w _ (hμ.1 w)).1
  have s₂ : ∀ w, StrictAnti (σ.2 w) := fun w => (n₂ w _ (hμ.2 w)).1
  obtain ⟨i, q⟩ := main σ s₁ s₂ g
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM (fun _ => 1, fun _ => 1))
  have b : ∀ u : ArchUnipotent K m, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ≤ M * ArchimedeanLocalProduct σ (ArchimedeanAntidiagonal K m * u.1 * g) := fun u => sect_le hf hM _
  have cf : Continuous fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g) :=
    hf.1.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have I : Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) (lY K m) :=
    (i.const_mul M).mono' cf.aestronglyMeasurable (.of_forall b)
  refine ⟨I.smul_measure_nnreal, ?_⟩
  rw [integral_smul_nnreal_measure]
  have a : ∫ u : ArchUnipotent K m, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lY K m ≤ M * (ArchimedeanLocalProduct (rv σ) g * TT σ) := by
    rw [← q, ← integral_const_mul]
    exact integral_mono I.norm (i.const_mul M) b
  have T : TT σ ≤ (∏ w, C₁ w) * ∏ w, C₂ w := by
    have d1 : ∀ w, 0 ≤ C₁ w := fun w => (Ik_nonneg _ _).trans (n₁ w (fun i => (μ₀.1 w i).re) (fun i => by simpa using (p₁ w).le)).2
    have d2 : ∀ w, 0 ≤ C₂ w := fun w => (Ik_nonneg _ _).trans (n₂ w (fun i => (μ₀.2 w i).re) (fun i => by simpa using (p₂ w).le)).2
    exact mul_le_mul (Finset.prod_le_prod₀ (fun w _ => Ik_nonneg _ _) fun w _ => (n₁ w _ (hμ.1 w)).2)
      (Finset.prod_le_prod₀ (fun w _ => Ik_nonneg _ _) fun w _ => (n₂ w _ (hμ.2 w)).2)
      (Finset.prod_nonneg fun w _ => Ik_nonneg _ _) (Finset.prod_nonneg fun w _ => d1 w)
  have P := (Ps_pos (rv σ) g).le
  have e : ArchimedeanWhittakerTheory.R.phI μ g = ArchimedeanLocalProduct (rv σ) g := rfl
  rw [e, NNReal.smul_def, smul_eq_mul]
  have c1 : (0 : ℝ) ≤ c := c.2
  calc (c : ℝ) * _ ≤ c * (M * (ArchimedeanLocalProduct (rv σ) g * ((∏ w, C₁ w) * ∏ w, C₂ w))) :=
        mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left T P) M0)) c1
    _ = _ := by ring
end UnitaryWhittaker
end
end
