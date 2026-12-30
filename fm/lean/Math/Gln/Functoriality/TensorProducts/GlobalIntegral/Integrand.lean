import Gln.Functoriality.TensorProducts.Padding.Main
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.LocalIntegralHolomorphy
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegralsInCone
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.GlobalIntegrand
open AutomorphicRepresentationsGL RankinSelbergTheory
open SymplecticTransfer (rt)
open CyclicBaseChange.I.ArchimedeanProductHolomorphy (diff_int)
variable {𝕜 : Type} [RCLike 𝕜]
theorem continuous_det_local {m : ℕ} : Continuous fun t : LocalHarmonicAnalysis.Lr.G 𝕜 m => ArchimedeanWhittakerTheory.GodementSections.dt t := Continuous.matrix_det Units.continuous_val
theorem differentiableOn_rankinSelberg (G : GT2) {n m : ℕ} (h : m < n) {α α' : ℝ} (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W : LocalHarmonicAnalysis.Lr.G 𝕜 n → ℂ} {w : LocalHarmonicAnalysis.Lr.G 𝕜 m → ℂ}
    (hW : ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge true α W) (hw : ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge false α' w) :
    DifferentiableOn ℂ (fun s => PsiM h.le s W w) {s | α + α' < s.re} := by
  let L : LocalHarmonicAnalysis.Lr.G 𝕜 m → ℝ := fun t => LocalHarmonicAnalysis.Lr.dk 𝕜 * Real.log ‖ArchimedeanWhittakerTheory.GodementSections.dt t‖
  let e : ℝ := ((n : ℝ) - m) / 2
  let F : LocalHarmonicAnalysis.Lr.G 𝕜 m → ℂ := fun t => W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t) * w t * (Real.exp (-e * L t) : ℝ)
  have d0 : ∀ t : LocalHarmonicAnalysis.Lr.G 𝕜 m, 0 < ‖ArchimedeanWhittakerTheory.GodementSections.dt t‖ := fun t => norm_pos_iff.2 (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.glDet_ne_zero₃ t)
  have cL : Continuous L := continuous_const.mul ((continuous_norm.comp continuous_det_local).log fun t => (d0 t).ne')
  have cF : Continuous F := ((hW.cont.comp (PaddedIntegralBounds.emb_cont h.le)).mul hw.cont).mul
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul cL)))
  have hab : ∀ t (s : ℂ), ArchimedeanWhittakerTheory.GodementSections.ab (ArchimedeanWhittakerTheory.GodementSections.dt t) (s - ((n : ℂ) - m) / 2) = (Real.exp (-e * L t) : ℝ) * Complex.exp (s * L t) := fun t s => by
    rw [ArchimedeanWhittakerTheory.GodementSections.ab, Complex.cpow_def_of_ne_zero (by exact_mod_cast (d0 t).ne'), ← Complex.ofReal_log (norm_nonneg _),
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [L, e]
    push_cast; ring
  have hP : (fun s => PsiM h.le s W w) = fun s : ℂ => ∫ t, F t * Complex.exp (s * L t) ∂ArchimedeanWhittakerTheory.GodementSections.νS 𝕜 m := funext fun s =>
    integral_congr_ae (.of_forall fun t => by simp only [F, hab]; ring)
  have iA : ∀ a : ℝ, α + α' < a → Integrable (fun t => ‖F t‖ * Real.exp (a * L t)) (ArchimedeanWhittakerTheory.GodementSections.νS 𝕜 m) := fun a ha => by
    have ε0 : 0 < (a - α - α') / 3 := by linarith
    generalize hε : (a - α - α') / 3 = ε at ε0
    obtain ⟨N, i⟩ := (G 𝕜).2 m n h (α + ε) (α' + ε) a (by linarith) (by linarith) (by linarith)
    obtain ⟨C, hC⟩ := hW.bd ε ε0 N
    obtain ⟨C', hC'⟩ := hw.bd ε ε0 0
    refine (i.const_mul (C * C')).mono' ((cF.norm.mul (Real.continuous_exp.comp (continuous_const.mul cL))).aestronglyMeasurable)
      (.of_forall fun t => ?_)
    have e1 : ‖F t‖ * Real.exp (a * L t) = ‖W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t)‖ * ‖w t‖ * ‖ArchimedeanWhittakerTheory.GodementSections.dt t‖ ^ (LocalHarmonicAnalysis.Lr.dk 𝕜 * (a - ((n : ℝ) - m) / 2)) := by
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.rpow_def_of_pos (d0 t), mul_assoc, ← Real.exp_add]
      congr 2
      simp only [L, e]; ring
    rw [Real.norm_of_nonneg (by positivity), e1]
    have := mul_le_mul (hC (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t)) (hC' t) (norm_nonneg _) ((norm_nonneg _).trans (hC _))
    calc _ ≤ C * ArchimedeanWhittakerTheory.GodementSections.gg (α + ε) N (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t) * (C' * ArchimedeanWhittakerTheory.GodementSections.gg (α' + ε) 0 t) * ‖ArchimedeanWhittakerTheory.GodementSections.dt t‖ ^ (LocalHarmonicAnalysis.Lr.dk 𝕜 * (a - ((n : ℝ) - m) / 2)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  rw [hP]
  intro s₀ hs
  have hs' : α + α' < s₀.re := hs
  have D := diff_int (ArchimedeanWhittakerTheory.GodementSections.νS 𝕜 m) F L (a := (α + α' + s₀.re) / 2) (b := s₀.re + 1) cF.aestronglyMeasurable cL.measurable
    (iA _ (by linarith)) (iA _ (by linarith))
  have o : {s : ℂ | (α + α' + s₀.re) / 2 < s.re ∧ s.re < s₀.re + 1} ∈ 𝓝 s₀ :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
      ⟨by show _ < s₀.re; linarith, by show s₀.re < _; linarith⟩
  exact ((D s₀ (mem_of_mem_nhds o)).differentiableAt o).differentiableWithinAt
end FontaineMazurTheory.Z.GlobalIntegrand
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.GlobalIntegrand
open AutomorphicRepresentationsGL RankinSelbergTheory LocalIntegrandEulerProduct ArchimedeanUnfolding₂
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open SymplecticTransfer (rt)
open CyclicBaseChange.I.ArchimedeanProductHolomorphy (global_integral_eq_arch_mul_prod sum_fin)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem unipotentCharacter_eq_prod₂ (b : Bool) (u : ArchimedeanGL₃ K n) :
    cb b u = (∏ w, ArchimedeanWhittakerTheory.GodementSections.ps b (SymplecticTransfer.supA (u.1 w).val)) * ∏ w, ArchimedeanWhittakerTheory.GodementSections.ps b (SymplecticTransfer.supA (u.2 w).val) := by
  have h := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.chi_prod u
  cases b
  · have c : ∀ {𝕜 : Type} [RCLike 𝕜] (z : 𝕜), conj (ArchimedeanWhittakerTheory.GodementSections.ps true z) = ArchimedeanWhittakerTheory.GodementSections.ps false z := fun z => by
      simp only [ArchimedeanWhittakerTheory.GodementSections.ps, ← Complex.exp_conj, if_true, Bool.false_eq_true, if_false, map_mul, Complex.conj_ofReal, Complex.conj_I,
        map_one, map_ofNat]
      congr 1; ring
    have := congrArg conj h
    simpa only [Complex.conj_conj, map_mul, map_prod, c] using this
  · simpa [cb] using h
theorem continuous_pur {W : RP K → LocalHarmonicAnalysis.Lr.G ℝ n → ℂ} {W' : CP K → LocalHarmonicAnalysis.Lr.G ℂ n → ℂ} (h : ∀ v, Continuous (W v)) (h' : ∀ v, Continuous (W' v)) :
    Continuous (archimedeanPureTensor W W' : ArchimedeanGL₃ K n → ℂ) :=
  (continuous_finsetProd _ fun v _ => (h v).comp ((continuous_apply v).comp continuous_fst)).mul
    (continuous_finsetProd _ fun v _ => (h' v).comp ((continuous_apply v).comp continuous_snd))
theorem pur_mul_left_of_inN {b} {w : RP K → LocalHarmonicAnalysis.Lr.G ℝ n → ℂ} {w' : CP K → LocalHarmonicAnalysis.Lr.G ℂ n → ℂ} (h : ∀ v, ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant b (w v)) (h' : ∀ v, ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant b (w' v))
    (u) (hu : IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K n) : archimedeanPureTensor w w' (u * g) = cb b u * archimedeanPureTensor w w' g := by
  simp only [archimedeanPureTensor, unipotentCharacter_eq_prod₂, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  rw [Finset.prod_congr rfl fun v _ => h v _ (hu.1 v) _, Finset.prod_congr rfl fun v _ => h' v _ (hu.2 v) _,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring
def GlobalZetaIntegrand₂ {𝕜 : Type} [RCLike 𝕜] (h : m ≤ n) (s : ℂ) (W : LocalHarmonicAnalysis.Lr.G 𝕜 n → ℂ) (w : LocalHarmonicAnalysis.Lr.G 𝕜 m → ℂ) (t : LocalHarmonicAnalysis.Lr.G 𝕜 m) : ℂ :=
  W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t) * w t * ArchimedeanWhittakerTheory.GodementSections.ab (ArchimedeanWhittakerTheory.GodementSections.dt t) (s - ((n : ℂ) - m) / 2)
theorem continuous_Gf_and_left_invariant {𝕜 : Type} [RCLike 𝕜] (h : m ≤ n) (s : ℂ) {W : LocalHarmonicAnalysis.Lr.G 𝕜 n → ℂ} {w : LocalHarmonicAnalysis.Lr.G 𝕜 m → ℂ}
    (hW : Continuous W ∧ ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant true W) (hw : Continuous w ∧ ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant false w) :
    Continuous (GlobalZetaIntegrand₂ h s W w) ∧ ∀ u, SymplecticTransfer.UniT u → ∀ g, GlobalZetaIntegrand₂ h s W w (u * g) = GlobalZetaIntegrand₂ h s W w g := by
  refine ⟨((hW.1.comp (PaddedIntegralBounds.emb_cont h)).mul hw.1).mul (ArchimedeanWhittakerTheory.GaugeTorusIntegral.ab_cont _), fun u hu g => ?_⟩
  have e1 := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ps_not true (SymplecticTransfer.supA u.val)
  have e2 : SymplecticTransfer.supA (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h u).val = SymplecticTransfer.supA u.val := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup _ _
  simp only [GlobalZetaIntegrand₂]
  rw [map_mul, hW.2 _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hu), hw.2 _ hu, e2, ArchimedeanWhittakerTheory.GodementGaugeCalculus.dt_mul_left_of_uniT hu]
  simp only [Bool.not_true] at e1
  linear_combination (W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h g) * w g * ArchimedeanWhittakerTheory.GodementSections.ab (ArchimedeanWhittakerTheory.GodementSections.dt g) (s - ((n : ℂ) - m) / 2)) * e1
theorem integral_archIntegrand_pure_eq_prod (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (h : m < n) {ν : Measure (ArchimedeanGL₃ K m)} (hν : IsSec ν) : ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ (W : RP K → LocalHarmonicAnalysis.Lr.G ℝ n → ℂ) (W' : CP K → LocalHarmonicAnalysis.Lr.G ℂ n → ℂ) (w : RP K → LocalHarmonicAnalysis.Lr.G ℝ m → ℂ) (w' : CP K → LocalHarmonicAnalysis.Lr.G ℂ m → ℂ) (s : ℂ),
      (∀ v, Continuous (W v) ∧ ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant true (W v)) → (∀ v, Continuous (W' v) ∧ ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant true (W' v)) →
      (∀ v, Continuous (w v) ∧ ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant false (w v)) → (∀ v, Continuous (w' v) ∧ ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant false (w' v)) →
      ∫ y, ArchimedeanUnfolding₂.ArchimedeanIntegrand h.le (archimedeanPureTensor W W') (archimedeanPureTensor w w') s y ∂ν = κ * ((∏ v, PsiM h.le s (W v) (w v)) * ∏ v, PsiM h.le s (W' v) (w' v)) := by
  obtain ⟨sf, μ, l, hμ, hl, q⟩ := id hν
  obtain ⟨κ, k0, hk⟩ := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison.key hI inferInstance ν μ l hμ q
  have s₁ := (ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison.loc (𝕜 := ℝ) (n := m) hI (volume : Measure (ArchimedeanWhittakerTheory.Jac.AboveDiagonalIndex₃ m → ℝ))).1
  have s₂ := (ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison.loc (𝕜 := ℂ) (n := m) hI (volume : Measure (ArchimedeanWhittakerTheory.Jac.AboveDiagonalIndex₃ m → ℂ))).1
  refine ⟨((κ : ℝ) : ℂ), by exact_mod_cast k0, fun W W' w w' s hW hW' hw hw' => ?_⟩
  have g1 := fun v => continuous_Gf_and_left_invariant h.le s (hW v) (hw v)
  have g2 := fun v => continuous_Gf_and_left_invariant h.le s (hW' v) (hw' v)
  have e : ∀ y : ArchimedeanGL₃ K m, ArchimedeanUnfolding₂.ArchimedeanIntegrand h.le (archimedeanPureTensor W W') (archimedeanPureTensor w w') s y =
      (∏ v, GlobalZetaIntegrand₂ h.le s (W v) (w v) (y.1 v)) * ∏ v, GlobalZetaIntegrand₂ h.le s (W' v) (w' v) (y.2 v) := fun y => by
    simp only [ArchimedeanUnfolding₂.ArchimedeanIntegrand, archimedeanPureTensor, LocalIntegrandEulerProduct.archimedeanEmbedding_fst, LocalIntegrandEulerProduct.archimedeanEmbedding_snd, ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ad_prod, Finset.prod_mul_distrib, GlobalZetaIntegrand₂]
    ring
  have i1 := (hk _ (continuous_pur (fun v => (g1 v).1) fun v => (g2 v).1) fun u hu g => by
    simp only [archimedeanPureTensor, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, fun v => (g1 v).2 _ (hu.1 v), fun v => (g2 v).2 _ (hu.2 v)]).1
  simp only [e]
  refine i1.trans ?_
  rw [Complex.real_smul]
  congr 1
  have e4 := integral_prod_mul (μ := Measure.pi fun _ : RP K => ArchimedeanWhittakerTheory.GodementSections.νS ℝ m) (ν := Measure.pi fun _ : CP K => ArchimedeanWhittakerTheory.GodementSections.νS ℂ m)
    (fun x : RP K → LocalHarmonicAnalysis.Lr.G ℝ m => ∏ v, GlobalZetaIntegrand₂ h.le s (W v) (w v) (x v)) (fun x : CP K → LocalHarmonicAnalysis.Lr.G ℂ m => ∏ v, GlobalZetaIntegrand₂ h.le s (W' v) (w' v) (x v))
  have a1 := integral_fintype_prod_eq_prod (μ := fun _ : RP K => ArchimedeanWhittakerTheory.GodementSections.νS ℝ m) fun v => GlobalZetaIntegrand₂ h.le s (W v) (w v)
  have a2 := integral_fintype_prod_eq_prod (μ := fun _ : CP K => ArchimedeanWhittakerTheory.GodementSections.νS ℂ m) fun v => GlobalZetaIntegrand₂ h.le s (W' v) (w' v)
  exact e4.trans (by rw [a1, a2]; rfl)
def hP (x : ArchimedeanGL₃ K m) : ℝ := (∏ v, hM (x.1 v)) * ∏ v, hM (x.2 v)
theorem p1 (x : ArchimedeanGL₃ K m) : 1 ≤ ∏ v, hM (x.1 v) := PaddedIntegralBounds.op _ _ fun v => PaddedIntegralBounds.hM_ge _
theorem p2 (x : ArchimedeanGL₃ K m) : 1 ≤ ∏ v, hM (x.2 v) := PaddedIntegralBounds.op _ _ fun v => PaddedIntegralBounds.hM_ge _
theorem one_le_P (x : ArchimedeanGL₃ K m) : 1 ≤ hP x := one_le_mul_of_one_le_of_one_le (p1 x) (p2 x)
theorem nrm_le {𝕜 : Type} [RCLike 𝕜] (g : LocalHarmonicAnalysis.Lr.G 𝕜 m) : ‖g.val‖ ≤ hM g ∧ ‖g⁻¹.val‖ ≤ hM g := by
  have a := GaugeComparison.op_le g.val
  have b := GaugeComparison.op_le g⁻¹.val
  have := PaddedIntegralBounds.sum_norm_entries_nonneg₂ g.val
  have := PaddedIntegralBounds.sum_norm_entries_nonneg₂ g⁻¹.val
  simp only [hM]
  constructor <;> linarith
theorem norm_matrix_le_productHeight (x : ArchimedeanGL₃ K m) : ‖rI x‖ ≤ hP x ∧ ‖rI x⁻¹‖ ≤ hP x := by
  have P0 : 0 ≤ hP x := zero_le_one.trans (one_le_P x)
  have a : ∀ v, hM (x.1 v) ≤ hP x := fun v => (PaddedIntegralBounds.sp (fun v => hM (x.1 v)) (fun v => PaddedIntegralBounds.hM_ge _) v).trans
    (le_mul_of_one_le_right (zero_le_one.trans (p1 x)) (p2 x))
  have b : ∀ v, hM (x.2 v) ≤ hP x := fun v => (PaddedIntegralBounds.sp (fun v => hM (x.2 v)) (fun v => PaddedIntegralBounds.hM_ge _) v).trans
    (le_mul_of_one_le_left (zero_le_one.trans (p2 x)) (p1 x))
  exact ⟨max_le ((pi_norm_le_iff_of_nonneg P0).2 fun v => (nrm_le (x.1 v)).1.trans (a v))
      ((pi_norm_le_iff_of_nonneg P0).2 fun v => (nrm_le (x.2 v)).1.trans (b v)),
    max_le ((pi_norm_le_iff_of_nonneg P0).2 fun v => (nrm_le (x.1 v)).2.trans (a v))
      ((pi_norm_le_iff_of_nonneg P0).2 fun v => (nrm_le (x.2 v)).2.trans (b v))⟩
def xh (x : ArchimedeanGL₃ K m) : G K m := (x, 1)
theorem continuous_archInclusion : Continuous (xh : ArchimedeanGL₃ K m → G K m) := continuous_id.prodMk continuous_const
theorem fix_x {φ : G K m → ℂ} {U : Subgroup (GF K m)} (h : Fix U φ) (x : ArchimedeanGL₃ K m) : Fix U (SymplecticTransfer.rt (xh x) φ) := fun u hu g => by
  show φ (g * (1, u) * xh x) = φ (g * xh x)
  rw [show g * (1, u) * xh x = g * xh x * (1, u) from Prod.ext (by simp [xh]) (by simp [xh])]
  exact h u hu _
theorem term (hI : GlobalIntegralEntire) (hn : 0 < n) (hnm : n < m) {μ : Measure (G K n)} {D} (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain n μ D)
    {φ : G K m → ℂ} {φ' : G K n → ℂ} (hφ : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) (au : Au φ') (mg : ∃ r B, HasModerateGrowth₃ r B φ') (R : ℝ) : ∃ (C : ℝ) (r : ℕ), ∀ x : ArchimedeanGL₃ K m,
      Differentiable ℂ (GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D (SymplecticTransfer.rt (xh x) φ) φ') ∧ ∀ s : ℂ, ‖s‖ ≤ R →
        ‖GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D (SymplecticTransfer.rt (xh x) φ) φ' s‖ ≤ C * hP x ^ r := by
  obtain ⟨U, Uo, Uf⟩ := hφ.lev
  obtain ⟨r, B', mg⟩ := mg
  obtain ⟨k, C, hC⟩ := hI K n m hnm true U μ D r (-R) R hn Uo hμ hD
  obtain ⟨B, hB⟩ := hφ.bd k
  refine ⟨C * B * B', 2 * k, fun x => ?_⟩
  have P1 := one_le_P x
  have hD' : ‖rI (xh x).1⁻¹‖ * ‖rI (xh x).1‖ ≤ hP x ^ 2 := by
    obtain ⟨a, b⟩ := norm_matrix_le_productHeight x
    rw [pow_two]
    exact mul_le_mul b a (norm_nonneg _) (zero_le_one.trans P1)
  have := hC _ _ φ' B' (L2.smoothCuspidal_rightTranslate hφ (xh x)) (fix_x Uf x) (A1.sem_rt_mul_pow hφ.sm hB (xh x) (one_le_pow₀ P1) hD') au mg
  refine ⟨this.1, fun s hs => ?_⟩
  have hr := (Complex.abs_re_le_norm s).trans hs
  have := (this.2 s (neg_le_of_abs_le hr) (le_of_abs_le hr)).1
  rw [pow_mul]
  calc _ ≤ _ := this
    _ = _ := by ring
theorem term_meas {μ : Measure (G K n)} [SFinite μ] (hnm : n ≤ m) (D) {φ φ' : _ → ℂ} (hφ : Continuous φ) (h' : Continuous φ') (s : ℂ) :
    Measurable fun x : ArchimedeanGL₃ K m => GlobalRankinSelbergIntegral₂ hnm (χb K true) μ D (SymplecticTransfer.rt (xh x) φ) φ' s := by
  have e : ∀ (y : G K m) (h : G K n), PartialWhittakerCoefficient (χb K true) (n + 1) (SymplecticTransfer.rt y φ) (em hnm h) = PartialWhittakerCoefficient (χb K true) (n + 1) φ (em hnm h * y) :=
    fun y h => by simp only [PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc]
  simp only [GlobalRankinSelbergIntegral₂, e]
  have c : Continuous fun p : ArchimedeanGL₃ K m × G K n => PartialWhittakerCoefficient (χb K true) (n + 1) φ (em hnm p.2 * xh p.1) * φ' p.2 *
      ((ad p.2 : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2) :=
    (((A1.continuous_partialWhittakerCoefficient (L2.ps_χb true) hφ _).comp (((C2.em_cont hnm).comp continuous_snd).mul (continuous_archInclusion.comp continuous_fst))).mul
      (h'.comp continuous_snd)).mul ((continuous_ofReal_cpow_of_pos ad_cont (fun _ => ad_pos _) _).comp continuous_snd)
  exact (c.stronglyMeasurable.integral_prod_right' (ν := μ.restrict D)).measurable
theorem whittakerFunction_rightTranslate_pure {φ : RankinSelbergTheory.G K n → ℂ} {W : RP K → LocalHarmonicAnalysis.Lr.G ℝ n → ℂ} {W' : CP K → LocalHarmonicAnalysis.Lr.G ℂ n → ℂ} {Wf}
    (e : PartialWhittakerCoefficient (χb K true) 1 φ = pW (archimedeanPureTensor W W') Wf) (x : ArchimedeanGL₃ K n) :
    PartialWhittakerCoefficient (χb K true) 1 (rt (xh x) φ) = pW (archimedeanPureTensor (fun v => rt (x.1 v) (W v)) fun v => rt (x.2 v) (W' v)) Wf := funext fun g => by
  have e1 : PartialWhittakerCoefficient (χb K true) 1 (rt (xh x) φ) g = PartialWhittakerCoefficient (χb K true) 1 φ (g * xh x) := by simp only [PartialWhittakerCoefficient, rt, mul_assoc]
  rw [e1, e]
  show archimedeanPureTensor W W' (g.1 * x) * ∏ᶠ v, Wf v (cp v (g.2 * 1)) = _
  rw [mul_one]
  rfl
theorem globalIntegral_of_iwasawa (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (G : GT2) : GlobalIntegralTranslates := by
  intro k _ n m h a π f α α' W W' w w' hm ua uπ hf a0 a0' hW hW' fW fw
  obtain ⟨P, Pd, ε, J', df, lf⟩ := hf
  have J := C4.areFiniteLocalFactors_iff_isLocalFactorData.1 J'
  have hn : 0 < n := by omega
  obtain ⟨D⟩ := C4.exDat Main.facEx HeckeEigenvalueBound.crude_holds₂ hn hm ua uπ
  obtain ⟨E, hE⟩ := (D.ep hn hm J).1
  let μ : Measure (RankinSelbergTheory.G k m) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨Dm, hDm⟩ := (L2.exists_fundamentalDomain_holds k m μ hμ).1 m
  obtain ⟨ν, hν⟩ := (L1.sec k m).1
  obtain ⟨c, c0, Kc⟩ := global_integral_eq_arch_mul_prod Eu.euler hm h D.g hν hμ hDm
  obtain ⟨κ, κ0, hκ⟩ := integral_archIntegrand_pure_eq_prod hI h hν
  obtain ⟨ι, _, Y, Yok, YS, Ysum⟩ := sum_fin (ok := C4.okJ a π) (Z := fun v x => PsiJ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) 0 x.1 x.2) (S := D.S)
    (x0 := fun v => (D.W v, D.W' v)) hE (fun v => by
      obtain ⟨ι, _, W, W', a, b⟩ := sum_zetaIntegral_lFactor_of_lt (D.g v) h (C4.le_lt h (J v))
      exact ⟨ι, inferInstance, fun i => (W i, W' i), a, b.mono fun s h => h.1⟩) (fun v hv => ⟨(D.w v hv).1, (D.w' v hv).1⟩)
    ((D.valJ hn hm J h).mono fun s h v hv => (h v hv).1)
  have A1 := fun i => D.adm (W := fun v => (Y i v).1) (fun v => (Yok i v).1) fun v hv => congrArg Prod.fst (YS i v hv)
  have A2 := fun i => D.adm' (W := fun v => (Y i v).2) (fun v => (Yok i v).2) fun v hv => congrArg Prod.snd (YS i v hv)
  choose φ φS φe using fun i => smoothWhittakerFactorisation_of_fac fW _ (A1 i)
  choose φ' Φ using fun i => aut_of (m := n) Core0.cuspidalUnfolding_holds hm (fun p => (D.g' p).inv) (smoothWhittakerFactorisation_of_fac fw) (A2 i)
  have hw := fun v => (hW v).2
  have hw' := fun v => (hW' v).2
  have wc : Continuous (archimedeanPureTensor w w' : ArchimedeanGL₃ k m → ℂ) := continuous_pur (fun v => (hw v).cont) fun v => (hw' v).cont
  have wN := pur_mul_left_of_inN (fun v => (hw v).ne) fun v => (hw' v).ne
  have cc : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  refine ⟨fun x s => ∑ i, GlobalRankinSelbergIntegral₂ h.le (χb k true) μ Dm (rt (xh x) (φ i)) (φ' i) s, (c : ℂ) * κ, mul_ne_zero cc κ0, fun s => ?_, fun R => ?_, fun x => ?_⟩
  · exact Finset.measurable_sum _ fun i _ => term_meas h.le Dm (φS i).cont (Φ i).au.cont s
  · choose C r T using fun i => term Core0.globalIntegralEntire₂ hm h hμ hDm (φS i) (Φ i).au (Φ i).mg R
    refine ⟨∑ i, |C i|, Finset.univ.sup r, fun x s hs => ?_⟩
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ((T i x).2 s hs).trans ?_
    have P1 := one_le_P x
    exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ P1 (Finset.le_sup (Finset.mem_univ i)))
      (pow_nonneg (zero_le_one.trans P1) _) (abs_nonneg _)
  · have d1 : ∀ i, Differentiable ℂ (GlobalRankinSelbergIntegral₂ h.le (χb k true) μ Dm (rt (xh x) (φ i)) (φ' i)) := fun i =>
      let ⟨_, _, T⟩ := term Core0.globalIntegralEntire₂ hm h hμ hDm (φS i) (Φ i).au (Φ i).mg 0
      (T x).1
    have dI : Differentiable ℂ fun s => ∑ i, GlobalRankinSelbergIntegral₂ h.le (χb k true) μ Dm (rt (xh x) (φ i)) (φ' i) s := by fun_prop
    refine ⟨dI, ?_⟩
    have hWt : ∀ v, ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge true α (rt (x.1 v) (W v)) := fun v => ((ArchimedeanWhittakerTheory.GodementSections.whB ℝ _).2.2.2 _ _ _ a0 (hW v).1).2 (x.1 v)
    have hWt' : ∀ v, ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge true α (rt (x.2 v) (W' v)) := fun v => ((ArchimedeanWhittakerTheory.GodementSections.whB ℂ _).2.2.2 _ _ _ a0 (hW' v).1).2 (x.2 v)
    have far := Ysum (fun i => GlobalRankinSelbergIntegral₂ h.le (χb k true) μ Dm (rt (xh x) (φ i)) (φ' i))
      (fun s => (c : ℂ) * ∫ y, ArchimedeanIntegrand h.le (archimedeanPureTensor (fun v => rt (x.1 v) (W v)) fun v => rt (x.2 v) (W' v)) (archimedeanPureTensor w w') s y ∂ν) fun i =>
      Kc (archimedeanPureTensor (fun v => rt (x.1 v) (W v)) fun v => rt (x.2 v) (W' v)) (archimedeanPureTensor w w') _ (L2.smoothCuspidal_rightTranslate (φS i) (xh x)) wc wN _ (φ' i) _ (A1 i) (whittakerFunction_rightTranslate_pure (φe i) x) (Φ i)
    have far2 : ∀ᶠ s in lR, ∑ i, GlobalRankinSelbergIntegral₂ h.le (χb k true) μ Dm (rt (xh x) (φ i)) (φ' i) s =
        (c : ℂ) * κ * f s *
        ((∏ v, PsiM h.le s (rt (x.1 v) (W v)) (w v)) * ∏ v, PsiM h.le s (rt (x.2 v) (W' v)) (w' v)) := by
      filter_upwards [far, C4.eventually_eq_of_isFinitePart hE lf] with s e1 e2
      rw [e1, e2, hκ _ _ _ _ s (fun v => ⟨(hWt v).cont, (hWt v).ne⟩) (fun v => ⟨(hWt' v).cont, (hWt' v).ne⟩)
        (fun v => ⟨(hw v).cont, (hw v).ne⟩) fun v => ⟨(hw' v).cont, (hw' v).ne⟩, Pi.one_apply]
      ring
    have oU : IsOpen {s : ℂ | α + α' < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have dg : DifferentiableOn ℂ (fun s => (c : ℂ) * κ * f s *
        ((∏ v, PsiM h.le s (rt (x.1 v) (W v)) (w v)) * ∏ v, PsiM h.le s (rt (x.2 v) (W' v)) (w' v))) {s | α + α' < s.re} :=
      (df.differentiableOn.const_mul _).mul ((DifferentiableOn.fun_finset_prod fun v _ => differentiableOn_rankinSelberg G h a0 a0' (hWt v) (hw v)).mul
        (DifferentiableOn.fun_finset_prod fun v _ => differentiableOn_rankinSelberg G h a0 a0' (hWt' v) (hw' v)))
    obtain ⟨x₀, hx₀⟩ := ev_lR.1 far2
    have zr : (((max x₀ (α + α') + 1 : ℝ)) : ℂ).re = max x₀ (α + α') + 1 := Complex.ofReal_re _
    have hz : (((max x₀ (α + α') + 1 : ℝ)) : ℂ) ∈ {s : ℂ | α + α' < s.re} := by
      show _ < (((max x₀ (α + α') + 1 : ℝ)) : ℂ).re
      rw [zr]; linarith [le_max_right x₀ (α + α')]
    have ev : (fun s => ∑ i, GlobalRankinSelbergIntegral₂ h.le (χb k true) μ Dm (rt (xh x) (φ i)) (φ' i) s) =ᶠ[𝓝 (((max x₀ (α + α') + 1 : ℝ)) : ℂ)]
        fun s => (c : ℂ) * κ * f s *
        ((∏ v, PsiM h.le s (rt (x.1 v) (W v)) (w v)) * ∏ v, PsiM h.le s (rt (x.2 v) (W' v)) (w' v)) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show x₀ < (((max x₀ (α + α') + 1 : ℝ)) : ℂ).re by rw [zr]; linarith [le_max_left x₀ (α + α')])] with s hs using hx₀ s hs
    have := (dI.differentiableOn.analyticOnNhd oU).eqOn_of_preconnected_of_eventuallyEq (dg.analyticOnNhd oU)
      (convex_halfSpace_re_gt _).isPreconnected hz ev
    exact fun s hs => this hs
end FontaineMazurTheory.Z.GlobalIntegrand
theorem FontaineMazurTheory.Z.globalIntegral_holds : FontaineMazurTheory.Z.GlobalIntegralTranslates := FontaineMazurTheory.Z.GlobalIntegrand.globalIntegral_of_iwasawa (by open ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections in exact iwasawaMeasureFormula_holds) FontaineMazurTheory.Z.gt2
end
end
