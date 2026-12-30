import Gln.Functoriality.TensorProducts.Statements.AnalyticLocalTheorem
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.IntegralRepresentationProducts
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.LocalIntegralHolomorphy
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.Q
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open UnitaryWhittaker.ArchimedeanZetaAssembly (IsEntireGluing)
open CyclicBaseChange.I.ComplexArchimedeanExponents (id_two id_ent)
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ} {Y : Type} [TopologicalSpace Y]
def DeterminantMellinTransform (c : ℝ) (P : Fn 𝕜 n) (s : ℂ) : ℂ := ∫ h, P h * ab (dt h) (s - c) ∂νS 𝕜 n
structure IsDominatedFamily (P : Y → Fn 𝕜 n) : Prop where
  cont : Continuous (Function.uncurry P)
  bd : ∀ S : Set Y, IsCompact S → ∃ x : ℝ, 0 ≤ x ∧ ∀ σ, x < σ → ∃ D : G 𝕜 n → ℝ,
    Integrable (fun h => D h * ‖dt h‖ ^ (dk 𝕜 * σ)) (νS 𝕜 n) ∧ ∀ y ∈ S, ∀ h, ‖P y h‖ ≤ D h
structure IsMellinFamily (Z : Y → ℂ → ℂ) : Prop where
  h : ∀ S : Set Y, IsCompact S → ∃ x : ℝ, 0 ≤ x ∧ (∀ y ∈ S, DifferentiableOn ℂ (Z y) {s | x < s.re}) ∧
    ContinuousOn (Function.uncurry Z) (S ×ˢ {s | x < s.re}) ∧ ∀ X, x < X → ∃ B : ℝ, ∀ y ∈ S, ∀ s : ℂ, s.re = X → ‖Z y s‖ ≤ B
structure IsExponentialTypeFamily (a : Y → ℂ → ℂ) : Prop where
  cont : Continuous (Function.uncurry a)
  ent : ∀ y, Differentiable ℂ (a y)
  gr : ∀ S : Set Y, IsCompact S → ∀ R : ℝ, ∃ C : ℝ, ∀ y ∈ S, ∀ s : ℂ, |s.re| ≤ R → ‖a y s‖ ≤ C * Real.exp (C * |s.im|)
theorem dpos (h : G 𝕜 n) : 0 < ‖dt h‖ := norm_pos_iff.2 (EuclideanFourierIntegrals.glDet_ne_zero h)
theorem psiA_eq_determinantMellinTransform (s : ℂ) (W : Fn 𝕜 (n + 1)) (w : Fn 𝕜 n) : AdjacentRankRankinSelbergIntegral s W w = DeterminantMellinTransform (1 / 2) (fun h => W (em h) * w h) s := by
  simp [AdjacentRankRankinSelbergIntegral, DeterminantMellinTransform]
theorem psiB_eq_determinantMellinTransform (s : ℂ) (W w : Fn 𝕜 n) (Θ : (Fin n → 𝕜) → ℂ) : EqualRankRankinSelbergIntegral s W w Θ = DeterminantMellinTransform 0 (fun h => W h * w h * Θ (lr h)) s := by
  simp [EqualRankRankinSelbergIntegral, DeterminantMellinTransform]
theorem ab_exp (h : G 𝕜 n) (s : ℂ) : ab (dt h) s = Complex.exp (s * ((dk 𝕜 * Real.log ‖dt h‖ : ℝ) : ℂ)) := by
  have hp := dpos h
  rw [ab, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le]
  congr 1; push_cast; ring
theorem ab_c2 : Continuous fun p : G 𝕜 n × ℂ => ab (dt p.1) p.2 := by
  simp only [ab_exp]
  refine Complex.continuous_exp.comp (continuous_snd.mul (Complex.continuous_ofReal.comp (continuous_const.mul ?_)))
  exact ((EuclideanFourierIntegrals.continuous_glDet.comp continuous_fst).norm).log fun p => (dpos p.1).ne'
theorem ab_d (h : G 𝕜 n) : Differentiable ℂ (ab (dt h)) := by
  have : ab (dt h) = fun s => Complex.exp (s * ((dk 𝕜 * Real.log ‖dt h‖ : ℝ) : ℂ)) := funext (ab_exp h)
  rw [this]; fun_prop
theorem norm_det_rpow_le_add (h : G 𝕜 n) {a b r : ℝ} (h1 : a ≤ r) (h2 : r ≤ b) :
    ‖dt h‖ ^ (dk 𝕜 * r) ≤ ‖dt h‖ ^ (dk 𝕜 * a) + ‖dt h‖ ^ (dk 𝕜 * b) := by
  have hp := dpos h
  have d0 : (0 : ℝ) ≤ dk 𝕜 := Nat.cast_nonneg _
  rcases le_total 1 ‖dt h‖ with e | e
  · have := Real.rpow_le_rpow_of_exponent_le e (mul_le_mul_of_nonneg_left h2 d0)
    have := Real.rpow_nonneg hp.le (dk 𝕜 * a); linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hp e (mul_le_mul_of_nonneg_left h1 d0)
    have := Real.rpow_nonneg hp.le (dk 𝕜 * b); linarith
theorem IsDominatedFamily.maj {P : Y → Fn 𝕜 n} (hP : IsDominatedFamily P) (c : ℝ) {S : Set Y} (hS : IsCompact S) : ∃ x : ℝ, 0 ≤ x ∧ ∀ a b, x < a → a ≤ b →
    ∃ M : G 𝕜 n → ℝ, Integrable M (νS 𝕜 n) ∧ ∀ y ∈ S, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ∀ h, ‖P y h * ab (dt h) (s - c)‖ ≤ M h := by
  obtain ⟨x, x0, H⟩ := hP.bd S hS
  refine ⟨x + |c|, by positivity, fun a b ha hab => ?_⟩
  have c1 := le_abs_self c
  obtain ⟨D, iD, bD⟩ := H (a - c) (by linarith)
  obtain ⟨D', iD', bD'⟩ := H (b - c) (by linarith)
  refine ⟨_, iD.add iD', fun y hy s h1 h2 h => ?_⟩
  rw [norm_mul, EuclideanFourierIntegrals.ab_nrm (EuclideanFourierIntegrals.glDet_ne_zero h)]
  have e : (s - c).re = s.re - c := by simp
  rw [e]
  have := norm_det_rpow_le_add h (a := a - c) (b := b - c) (r := s.re - c) (by linarith) (by linarith)
  have p1 := Real.rpow_nonneg (dpos h).le (dk 𝕜 * (a - c))
  have p2 := Real.rpow_nonneg (dpos h).le (dk 𝕜 * (b - c))
  calc _ ≤ ‖P y h‖ * (‖dt h‖ ^ (dk 𝕜 * (a - c)) + ‖dt h‖ ^ (dk 𝕜 * (b - c))) := by gcongr
    _ = ‖P y h‖ * ‖dt h‖ ^ (dk 𝕜 * (a - c)) + ‖P y h‖ * ‖dt h‖ ^ (dk 𝕜 * (b - c)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (bD y hy h) p1) (mul_le_mul_of_nonneg_right (bD' y hy h) p2)
theorem IsDominatedFamily.c1 {P : Y → Fn 𝕜 n} (hP : IsDominatedFamily P) (y) : Continuous (P y) := hP.cont.comp (Continuous.prodMk_right y)
theorem IsDominatedFamily.c2 {P : Y → Fn 𝕜 n} (hP : IsDominatedFamily P) (c : ℝ) (y) (s : ℂ) : Continuous fun h => P y h * ab (dt h) (s - c) :=
  (hP.c1 y).mul (ab_c2.comp (continuous_id.prodMk continuous_const))
theorem IsDominatedFamily.zf [FirstCountableTopology Y] {P : Y → Fn 𝕜 n} (hP : IsDominatedFamily P) (c : ℝ) : IsMellinFamily fun y => DeterminantMellinTransform c (P y) := ⟨fun S hS => by
  obtain ⟨x, x0, H⟩ := hP.maj c hS
  refine ⟨x, x0, fun y hy s hs => ?_, fun p hp => ?_, fun X hX => ?_⟩
  · have hs' : x < s.re := hs
    obtain ⟨M, iM, bM⟩ := H ((x + s.re) / 2) (s.re + 1) (by linarith) (by linarith)
    have e : ∀ (z : ℂ) h, P y h * ab (dt h) (z - c) =
        (P y h * ab (dt h) (-c)) * Complex.exp (z * ((dk 𝕜 * Real.log ‖dt h‖ : ℝ) : ℂ)) := fun z h => by
      rw [← ab_exp, mul_assoc, ← EuclideanFourierIntegrals.ab_add (EuclideanFourierIntegrals.glDet_ne_zero h)]; congr 2; ring
    have mF : Continuous fun h => P y h * ab (dt h) (-c) := (hP.c1 y).mul (ab_c2.comp (continuous_id.prodMk continuous_const))
    have mL : Continuous fun h : G 𝕜 n => dk 𝕜 * Real.log ‖dt h‖ := continuous_const.mul (EuclideanFourierIntegrals.continuous_glDet.norm.log fun p => (dpos p).ne')
    have ii : ∀ r : ℝ, (x + s.re) / 2 ≤ r → r ≤ s.re + 1 →
        Integrable (fun h => ‖P y h * ab (dt h) (-c)‖ * Real.exp (r * (dk 𝕜 * Real.log ‖dt h‖))) (νS 𝕜 n) := fun r h1 h2 => by
      refine iM.mono' (mF.norm.mul (Real.continuous_exp.comp (continuous_const.mul mL))).measurable.aestronglyMeasurable
        (.of_forall fun h => ?_)
      have := bM y hy r (by simpa using h1) (by simpa using h2) h
      rw [e, norm_mul, Complex.norm_exp] at this
      rw [Real.norm_of_nonneg (by positivity)]
      convert this using 3
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have d := CyclicBaseChange.I.ArchimedeanProductHolomorphy.diff_int (νS 𝕜 n) _ _ mF.measurable.aestronglyMeasurable mL.measurable (ii _ le_rfl (by linarith))
      (ii _ (by linarith) le_rfl)
    have o : IsOpen {z : ℂ | (x + s.re) / 2 < z.re ∧ z.re < s.re + 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    have d2 := d.differentiableAt (o.mem_nhds (show (x + s.re) / 2 < s.re ∧ s.re < s.re + 1 from ⟨by linarith, by linarith⟩))
    have e2 : DeterminantMellinTransform c (P y) = fun z => ∫ h, (P y h * ab (dt h) (-c)) * Complex.exp (z * ((dk 𝕜 * Real.log ‖dt h‖ : ℝ) : ℂ)) ∂νS 𝕜 n :=
      funext fun z => by simp only [DeterminantMellinTransform, e]
    show DifferentiableWithinAt ℂ (DeterminantMellinTransform c (P y)) _ s
    rw [e2]; exact d2.differentiableWithinAt
  · have hs' : x < p.2.re := hp.2
    obtain ⟨M, iM, bM⟩ := H ((x + p.2.re) / 2) (p.2.re + 1) (by linarith) (by linarith)
    refine continuousWithinAt_of_dominated (F := fun (q : Y × ℂ) h => P q.1 h * ab (dt h) (q.2 - c)) (bound := M)
      (.of_forall fun q => (hP.c2 c q.1 q.2).measurable.aestronglyMeasurable) ?_ iM (.of_forall fun h => ?_)
    · have o : ∀ᶠ q : Y × ℂ in 𝓝 p, q.2.re ∈ Ioo ((x + p.2.re) / 2) (p.2.re + 1) :=
        (Complex.continuous_re.comp continuous_snd).continuousAt.eventually (Ioo_mem_nhds (by show _ < p.2.re; linarith) (by show p.2.re < _; linarith))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds o] with q h1 h2
      exact .of_forall (bM q.1 h1.1 q.2 h2.1.le h2.2.le)
    · exact ((hP.cont.comp (continuous_fst.prodMk continuous_const)).mul
        (ab_c2.comp (continuous_const.prodMk (continuous_snd.sub continuous_const)))).continuousWithinAt
  · obtain ⟨M, iM, bM⟩ := H X X hX le_rfl
    exact ⟨∫ h, M h ∂νS 𝕜 n, fun y hy s hs => norm_integral_le_of_norm_le iM (.of_forall (bM y hy s hs.ge hs.le))⟩⟩
theorem IsDominatedFamily.fubini_mellinTransform_integral_comm [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y] {P : Y → Fn 𝕜 n} (hP : IsDominatedFamily P) (c : ℝ)
    (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] [SFinite ν] {S : Set Y} (hS : IsCompact S) : ∃ x : ℝ, ∀ s : ℂ, x < s.re →
    ∀ κ : Y → ℂ, Continuous κ → (∀ y, κ y ≠ 0 → y ∈ S) →
      DeterminantMellinTransform c (fun h => ∫ y, κ y * P y h ∂ν) s = ∫ y, κ y * DeterminantMellinTransform c (P y) s ∂ν := by
  have := (iwasawaMeasureFormula_holds 𝕜 n).1
  obtain ⟨x, x0, H⟩ := hP.maj c hS
  refine ⟨x, fun s hs κ kc ks => ?_⟩
  obtain ⟨M, iM, bM⟩ := H s.re s.re hs le_rfl
  have hk : HasCompactSupport κ := HasCompactSupport.intro hS fun y hy => by_contra fun h => hy (ks y h)
  have ik : Integrable (fun y => ‖κ y‖) ν := (kc.integrable_of_hasCompactSupport hk).norm
  have I : Integrable (Function.uncurry fun (h : G 𝕜 n) (y : Y) => κ y * (P y h * ab (dt h) (s - c))) ((νS 𝕜 n).prod ν) := by
    refine (iM.mul_prod ik).mono' (((kc.comp continuous_snd).mul ((hP.cont.comp continuous_swap).mul
      (ab_c2.comp (continuous_fst.prodMk continuous_const)))).measurable.aestronglyMeasurable) (.of_forall fun q => ?_)
    show ‖κ q.2 * (P q.2 q.1 * _)‖ ≤ M q.1 * ‖κ q.2‖
    by_cases h0 : κ q.2 = 0
    · simp [h0]
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (bM _ (ks _ h0) s le_rfl le_rfl _) (norm_nonneg _)
  simp only [DeterminantMellinTransform, ← integral_mul_const, ← integral_const_mul, mul_assoc]
  exact integral_integral_swap I
theorem dmA {b b' : Bool} {V : Y → Fn 𝕜 (n + 1)} {v : Y → Fn 𝕜 n} (hV : Fam b V) (hv : Fam b' v) :
    IsDominatedFamily fun y h => V y (em h) * v y h := ⟨(hV.cont.comp (continuous_fst.prodMk (GaugeIntegrability₃.em_cont.comp continuous_snd))).mul hv.cont,
  fun S hS => by
  obtain ⟨β, b0, H⟩ := hV.bd S hS
  obtain ⟨β', b0', H'⟩ := hv.bd S hS
  refine ⟨β + β', by positivity, fun σ hσ => ?_⟩
  obtain ⟨N, i1, -⟩ := (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds 𝕜 n β β' (σ + 1 / 2) b0 b0').1 (by linarith)
  obtain ⟨A, bA⟩ := H N
  obtain ⟨A', bA'⟩ := H' 0
  refine ⟨fun h => (A * gg β N (em h)) * (A' * gg β' 0 h), (i1.const_mul (A * A')).congr (.of_forall fun h => ?_), fun y hy h => ?_⟩
  · simp only [add_sub_cancel_right]; ring
  · rw [norm_mul]
    exact mul_le_mul (bA y hy _) (bA' y hy _) (norm_nonneg _) ((norm_nonneg _).trans (bA y hy _))⟩
theorem dmB {b b' : Bool} {V v : Y → Fn 𝕜 n} (hV : Fam b V) (hv : Fam b' v) (Θ : SchwartzMap (Fin n → 𝕜) ℂ) :
    IsDominatedFamily fun y h => V y h * v y h * Θ (lr h) := ⟨(hV.cont.mul hv.cont).mul (Θ.continuous.comp (EuclideanFourierIntegrals.lr_c.comp continuous_snd)),
  fun S hS => by
  obtain ⟨β, b0, H⟩ := hV.bd S hS
  obtain ⟨β', b0', H'⟩ := hv.bd S hS
  refine ⟨β + β', by positivity, fun σ hσ => ?_⟩
  obtain ⟨N, -, i1⟩ := (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds 𝕜 n β β' σ b0 b0').1 hσ
  obtain ⟨A, bA⟩ := H N
  obtain ⟨A', bA'⟩ := H' 0
  obtain ⟨C, C0, bC⟩ := (SchwartzFiniteDifferences₂.isContinuousRapidlyDecreasing_schwartz Θ).2 N
  refine ⟨fun h => (A * gg β N h) * (A' * gg β' 0 h) * (C * SchwartzFiniteDifferences₂.ph0 N (lr h)), (i1.const_mul (A * A' * C)).congr (.of_forall fun h => ?_),
    fun y hy h => ?_⟩
  · simp only [SchwartzFiniteDifferences₂.ph0]; ring
  · rw [norm_mul, norm_mul]
    have p1 := (norm_nonneg _).trans (bA y hy h)
    have p2 := (norm_nonneg _).trans (bA' y hy h)
    exact mul_le_mul (mul_le_mul (bA y hy _) (bA' y hy _) (norm_nonneg _) p1) (bC _) (norm_nonneg _) (mul_nonneg p1 p2)⟩
theorem zfA [FirstCountableTopology Y] {b b' : Bool} {V : Y → Fn 𝕜 (n + 1)} {v : Y → Fn 𝕜 n} (hV : Fam b V) (hv : Fam b' v) :
    IsMellinFamily fun y s => AdjacentRankRankinSelbergIntegral s (V y) (v y) := by
  simp only [psiA_eq_determinantMellinTransform]; exact (dmA hV hv).zf _
theorem zfB [FirstCountableTopology Y] {b b' : Bool} {V v : Y → Fn 𝕜 n} (hV : Fam b V) (hv : Fam b' v) (Θ : SchwartzMap (Fin n → 𝕜) ℂ) :
    IsMellinFamily fun y s => EqualRankRankinSelbergIntegral s (V y) (v y) Θ := by
  simp only [psiB_eq_determinantMellinTransform]; exact (dmB hV hv Θ).zf _
theorem ex_mono {z C C' y : ℝ} (h : z ≤ C * Real.exp (C * y)) (hy : 0 ≤ y) (h1 : |C| ≤ C') : z ≤ C' * Real.exp (C' * y) := by
  have := le_abs_self C
  have := abs_nonneg C
  have e := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (show C ≤ C' by linarith) hy)
  have p := Real.exp_pos (C * y)
  calc z ≤ C' * Real.exp (C * y) := h.trans (by gcongr; linarith)
    _ ≤ _ := by gcongr; linarith
theorem continuous_continuation_family (hG : ContinuationParameterContinuity) [LocallyCompactSpace Y] {Z Zd a b E : Y → ℂ → ℂ} (hZ : IsMellinFamily Z) (hZd : IsMellinFamily Zd) (ha : IsExponentialTypeFamily a) (hb : IsExponentialTypeFamily b)
    (hE : ∀ y, ∃ x, IsEntireGluing x (fun s => Z y s * a y s) (fun s => Zd y (1 - s) * b y s) (E y)) :
    Continuous (Function.uncurry E) ∧ ∀ S : Set Y, IsCompact S → ∃ x : ℝ, ∀ y ∈ S, ∀ s : ℂ, x < s.re → E y s = Z y s * a y s := by
  have key : ∀ S : Set Y, IsCompact S → ContinuousOn (Function.uncurry E) (S ×ˢ univ) ∧
      ∃ x : ℝ, ∀ y ∈ S, ∀ s : ℂ, x < s.re → E y s = Z y s * a y s := fun S hS => by
    obtain ⟨x₁, p1, d1, c1, b1⟩ := hZ.h S hS
    obtain ⟨x₂, p2, d2, c2, b2⟩ := hZd.h S hS
    have eg : ∀ y ∈ S, IsEntireGluing (x₁ + x₂) (fun s => Z y s * a y s) (fun s => Zd y (1 - s) * b y s) (E y) := fun y hy => by
      obtain ⟨x, e1, e2, e3⟩ := hE y
      refine ⟨e1, fun s => ⟨fun hs => ?_, fun hs => ?_⟩, e3⟩
      · exact (id_two (F := fun s => Z y s * a y s) (b := x) ((d1 y hy).mul (ha.ent y).differentiableOn) e1
          (fun s hs => ((e2 s).1 hs).symm) s (by linarith)).symm
      · have r : Differentiable ℂ fun s : ℂ => 1 - s := by fun_prop
        have := id_two (F := fun s => Zd y s * b y (1 - s)) (g := fun s => E y (1 - s)) (b := x + 1)
          ((d2 y hy).mul ((hb.ent y).comp r).differentiableOn) (e1.comp r) (fun s hs => by
            have := (e2 (1 - s)).2 (by simp only [Complex.sub_re, Complex.one_re]; linarith)
            simpa using this.symm) (1 - s) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
        simpa using this.symm
    have mk : Continuous fun p : S × ℂ => ((p.1.1, p.2) : Y × ℂ) := by fun_prop
    have mk' : Continuous fun p : S × ℂ => ((p.1.1, 1 - p.2) : Y × ℂ) := by fun_prop
    have g := hG S (x₁ + x₂) (fun y s => Z y s * a y s) (fun y s => Zd y (1 - s) * b y s) (fun y => E y) (fun y => eg y y.2)
      ((c1.comp mk.continuousOn fun p hp => ⟨p.1.2, by have : x₁ + x₂ < p.2.re := hp; show x₁ < p.2.re; linarith⟩).mul
        (ha.cont.comp mk).continuousOn)
      ((c2.comp mk'.continuousOn fun p hp => ⟨p.1.2, by
        have : p.2.re < -(x₁ + x₂) := hp
        show x₂ < (1 - p.2).re
        simp only [Complex.sub_re, Complex.one_re]; linarith⟩).mul (hb.cont.comp mk).continuousOn) (fun X hX y₀ => by
      obtain ⟨B1, h1⟩ := b1 X (by linarith)
      obtain ⟨B2, h2⟩ := b2 (1 + X) (by linarith)
      obtain ⟨C1, g1⟩ := ha.gr S hS |X|
      obtain ⟨C2, g2⟩ := hb.gr S hS |X|
      refine ⟨abs (B1 * |C1| + |C1|) + abs (B2 * |C2| + |C2|), .of_forall fun y s hs => ⟨?_, ?_⟩⟩
      · exact ex_mono (UnitaryWhittaker.ArchimedeanZetaAssembly.bd_mul (h1 y y.2 s hs) (g1 y y.2 s (by rw [hs])) (abs_nonneg _)) (abs_nonneg _)
          (le_add_of_nonneg_right (abs_nonneg _))
      · have := g2 y y.2 (-s) (by simp [hs])
        rw [Complex.neg_im, abs_neg] at this
        exact ex_mono (UnitaryWhittaker.ArchimedeanZetaAssembly.bd_mul (h2 y y.2 (1 - -s) (by simp [hs])) this (abs_nonneg _)) (abs_nonneg _)
          (le_add_of_nonneg_left (abs_nonneg _)))
    refine ⟨continuousOn_iff_continuous_restrict.2 ?_, x₁ + x₂, fun y hy s hs => ((eg y hy).2.1 s).1 hs⟩
    exact g.comp (f := fun p : (S ×ˢ (univ : Set ℂ) : Set (Y × ℂ)) => ((⟨p.1.1, p.2.1⟩, p.1.2) : S × ℂ))
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val))
  refine ⟨continuous_iff_continuousAt.2 fun p => ?_, fun S hS => (key S hS).2⟩
  obtain ⟨S, hS, hn⟩ := exists_compact_mem_nhds p.1
  exact (key S hS).1.continuousAt (prod_mem_nhds hn univ_mem)
end FontaineMazurTheory.Z.Q
