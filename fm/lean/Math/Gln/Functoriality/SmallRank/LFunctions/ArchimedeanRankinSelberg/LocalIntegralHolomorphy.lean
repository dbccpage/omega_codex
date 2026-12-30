import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.QuotientMeasures
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.ArchimedeanWhittaker
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeBound
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalIntegrands
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ArchimedeanProductHolomorphy
open AutomorphicRepresentationsGL RankinSelbergTheory
open SymplecticTransfer (rt)
theorem exp_le {a b τ y : ℝ} (h1 : a ≤ τ) (h2 : τ ≤ b) : Real.exp (τ * y) ≤ Real.exp (a * y) + Real.exp (b * y) := by
  rcases le_total 0 y with h | h
  · have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h2 h); linarith [Real.exp_pos (a * y)]
  · have := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right h1 h); linarith [Real.exp_pos (b * y)]
theorem abs_le_exp {δ y : ℝ} (h : 0 < δ) : |y| ≤ (Real.exp (δ * y) + Real.exp (-δ * y)) / δ := by
  rw [le_div_iff₀ h]
  rcases le_total 0 y with a | a
  · rw [abs_of_nonneg a]
    linarith [Real.add_one_le_exp (δ * y), Real.exp_pos (-δ * y)]
  · rw [abs_of_nonpos a]
    linarith [Real.add_one_le_exp (-δ * y), Real.exp_pos (δ * y)]
theorem diff_int {X : Type} [MeasurableSpace X] (ν : Measure X) (F : X → ℂ) (L : X → ℝ) {a b : ℝ}
    (mF : AEStronglyMeasurable F ν) (mL : Measurable L) (ia : Integrable (fun x => ‖F x‖ * Real.exp (a * L x)) ν)
    (ib : Integrable (fun x => ‖F x‖ * Real.exp (b * L x)) ν) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ x, F x * Complex.exp (s * L x) ∂ν) {s | a < s.re ∧ s.re < b} := by
  rintro s₀ ⟨ha, hb⟩
  have δ0 : 0 < min (s₀.re - a) (b - s₀.re) / 2 := half_pos (lt_min (sub_pos.2 ha) (sub_pos.2 hb))
  have d1 : 2 * (min (s₀.re - a) (b - s₀.re) / 2) ≤ s₀.re - a := by linarith [min_le_left (s₀.re - a) (b - s₀.re)]
  have d2 : 2 * (min (s₀.re - a) (b - s₀.re) / 2) ≤ b - s₀.re := by linarith [min_le_right (s₀.re - a) (b - s₀.re)]
  generalize min (s₀.re - a) (b - s₀.re) / 2 = δ at δ0 d1 d2
  have mc : Measurable fun x => (L x : ℂ) := Complex.measurable_ofReal.comp mL
  have mE : ∀ s : ℂ, AEStronglyMeasurable (fun x => Complex.exp (s * L x)) ν := fun s =>
    (Complex.measurable_exp.comp (measurable_const.mul mc)).aestronglyMeasurable
  have G : Integrable (fun x => ‖F x‖ * Real.exp (a * L x) + ‖F x‖ * Real.exp (b * L x)) ν := ia.add ib
  have nE : ∀ (s : ℂ) x, ‖Complex.exp (s * L x)‖ = Real.exp (s.re * L x) := fun s x => by
    rw [Complex.norm_exp]; simp
  have iF : Integrable (fun x => F x * Complex.exp (s₀ * L x)) ν := G.mono' (mF.mul (mE s₀)) (.of_forall fun x => by
    rw [norm_mul, nE, ← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_le (by linarith) (by linarith)) (norm_nonneg _))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x => F x * Complex.exp (s * L x))
    (F' := fun s x => F x * (L x * Complex.exp (s * L x)))
    (bound := fun x => 2 / δ * (‖F x‖ * Real.exp (a * L x) + ‖F x‖ * Real.exp (b * L x)))
    (Metric.ball_mem_nhds s₀ δ0) (.of_forall fun s => mF.mul (mE s)) iF
    (mF.mul (mc.aestronglyMeasurable.mul (mE s₀))) (.of_forall fun x s hs => ?_) (G.const_mul _)
    (.of_forall fun x s _ => ?_)).2.differentiableAt.differentiableWithinAt
  · have hr : |s.re - s₀.re| < δ := by
      have := Complex.abs_re_le_norm (s - s₀)
      rw [Complex.sub_re] at this
      exact this.trans_lt (by simpa [dist_eq_norm] using hs)
    obtain ⟨r1, r2⟩ := abs_lt.1 hr
    rw [norm_mul, norm_mul, nE, Complex.norm_real, Real.norm_eq_abs, ← mul_add]
    rw [show 2 / δ * (‖F x‖ * (Real.exp (a * L x) + Real.exp (b * L x))) =
      ‖F x‖ * (2 / δ * (Real.exp (a * L x) + Real.exp (b * L x))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have e1 := exp_le (a := a) (b := b) (τ := s.re + δ) (y := L x) (by linarith) (by linarith)
    have e2 := exp_le (a := a) (b := b) (τ := s.re - δ) (y := L x) (by linarith) (by linarith)
    calc |L x| * Real.exp (s.re * L x) ≤ (Real.exp (δ * L x) + Real.exp (-δ * L x)) / δ * Real.exp (s.re * L x) :=
          mul_le_mul_of_nonneg_right (abs_le_exp δ0) (Real.exp_pos _).le
      _ = (Real.exp ((s.re + δ) * L x) + Real.exp ((s.re - δ) * L x)) / δ := by
          rw [div_mul_eq_mul_div, add_mul, ← Real.exp_add, ← Real.exp_add]; congr 3 <;> ring
      _ ≤ 2 / δ * (Real.exp (a * L x) + Real.exp (b * L x)) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) δ0.le
  · have := (((hasDerivAt_id s).mul_const (L x : ℂ)).cexp).const_mul (F x)
    exact (show HasDerivAt (fun y => F x * Complex.exp (y * L x)) _ s from this).congr_deriv (by simp only [id, one_mul]; ring)
theorem continuous_det_complexGL {m : ℕ} : Continuous fun t : Gc m => ArchimedeanWhittakerTheory.GodementSections.dt t := Continuous.matrix_det Units.continuous_val
theorem differentiableOn_local_rankinSelberg_integral (G : GT2) {n m : ℕ} (h : m < n) {α α' : ℝ} (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W : Fn n} {w : Fn m}
    (hW : ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge true α W) (hw : ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge false α' w) :
    DifferentiableOn ℂ (fun s => PsiM h.le s W w) {s | α + α' < s.re} := by
  let L : Gc m → ℝ := fun t => 2 * Real.log ‖ArchimedeanWhittakerTheory.GodementSections.dt t‖
  let e : ℝ := ((n : ℝ) - m) / 2
  let F : Gc m → ℂ := fun t => W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t) * w t * (Real.exp (-e * L t) : ℝ)
  have d0 : ∀ t : Gc m, 0 < ‖ArchimedeanWhittakerTheory.GodementSections.dt t‖ := fun t => norm_pos_iff.2 (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.glDet_ne_zero₃ t)
  have cL : Continuous L := continuous_const.mul ((continuous_norm.comp continuous_det_complexGL).log fun t => (d0 t).ne')
  have cF : Continuous F := ((hW.cont.comp (RankinSelbergTheory.PoleAnalysis.emb_cont' h.le)).mul hw.cont).mul
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul cL)))
  have hab : ∀ t (s : ℂ), ArchimedeanWhittakerTheory.GodementSections.ab (ArchimedeanWhittakerTheory.GodementSections.dt t) (s - ((n : ℂ) - m) / 2) = (Real.exp (-e * L t) : ℝ) * Complex.exp (s * L t) := fun t s => by
    rw [ArchimedeanWhittakerTheory.GodementSections.ab, Complex.cpow_def_of_ne_zero (by exact_mod_cast (d0 t).ne'), ← Complex.ofReal_log (norm_nonneg _),
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [L, e, LocalHarmonicAnalysis.Lr.dk, Module.finrank_self, Complex.finrank_real_complex]
    push_cast; ring
  have hP : (fun s => PsiM h.le s W w) = fun s : ℂ => ∫ t, F t * Complex.exp (s * L t) ∂ArchimedeanWhittakerTheory.GodementSections.νS ℂ m := funext fun s =>
    integral_congr_ae (.of_forall fun t => by simp only [F, hab]; ring)
  have iA : ∀ a : ℝ, α + α' < a → Integrable (fun t => ‖F t‖ * Real.exp (a * L t)) (ArchimedeanWhittakerTheory.GodementSections.νS ℂ m) := fun a ha => by
    have ε0 : 0 < (a - α - α') / 3 := by linarith
    generalize hε : (a - α - α') / 3 = ε at ε0
    obtain ⟨N, i, -⟩ := G.2 m n h (α + ε) (α' + ε) a (by linarith) (by linarith) (by linarith)
    obtain ⟨C, hC⟩ := hW.bd ε ε0 N
    obtain ⟨C', hC'⟩ := hw.bd ε ε0 0
    refine (i.const_mul (C * C')).mono' ((cF.norm.mul (Real.continuous_exp.comp (continuous_const.mul cL))).aestronglyMeasurable)
      (.of_forall fun t => ?_)
    have e1 : ‖F t‖ * Real.exp (a * L t) = ‖W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t)‖ * ‖w t‖ * ‖ArchimedeanWhittakerTheory.GodementSections.dt t‖ ^ (2 * (a - ((n : ℝ) - m) / 2)) := by
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.rpow_def_of_pos (d0 t), mul_assoc, ← Real.exp_add]
      congr 2
      simp only [L, e]; ring
    rw [Real.norm_of_nonneg (by positivity), e1]
    have := mul_le_mul (hC (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t)) (hC' t) (norm_nonneg _) ((norm_nonneg _).trans (hC _))
    calc _ ≤ C * ArchimedeanWhittakerTheory.GodementSections.gg (α + ε) N (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t) * (C' * ArchimedeanWhittakerTheory.GodementSections.gg (α' + ε) 0 t) * ‖ArchimedeanWhittakerTheory.GodementSections.dt t‖ ^ (2 * (a - ((n : ℝ) - m) / 2)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  rw [hP]
  intro s₀ hs
  have hs' : α + α' < s₀.re := hs
  have D := diff_int (ArchimedeanWhittakerTheory.GodementSections.νS ℂ m) F L (a := (α + α' + s₀.re) / 2) (b := s₀.re + 1) cF.aestronglyMeasurable cL.measurable
    (iA _ (by linarith)) (iA _ (by linarith))
  have o : {s : ℂ | (α + α' + s₀.re) / 2 < s.re ∧ s.re < s₀.re + 1} ∈ 𝓝 s₀ :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
      ⟨by show _ < s₀.re; linarith, by show s₀.re < _; linarith⟩
  exact ((D s₀ (mem_of_mem_nhds o)).differentiableAt o).differentiableWithinAt
abbrev Gc' (m : ℕ) := LocalHarmonicAnalysis.Lr.G ℝ m
theorem c1_ps {m' : ℕ} (b : Bool) (u : Gc m') : RankinSelbergTheory.c1 b u = ArchimedeanWhittakerTheory.GodementSections.ps b (SymplecticTransfer.supA u.val) := by
  simp only [RankinSelbergTheory.c1, ArchimedeanWhittakerTheory.GodementSections.ps, LocalHarmonicAnalysis.Lr.dk, Complex.finrank_real_complex]
  push_cast; simp
theorem ab_sq (x : ℂ) (hx : x ≠ 0) (z : ℂ) : (((‖x‖ ^ 2 : ℝ)) : ℂ) ^ z = ArchimedeanWhittakerTheory.GodementSections.ab x z := by
  have p : (0 : ℝ) < ‖x‖ := norm_pos_iff.2 hx
  have p' : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [ArchimedeanWhittakerTheory.GodementSections.ab, Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos p 2).ne'), Complex.cpow_def_of_ne_zero p',
    ← Complex.ofReal_log (pow_pos p 2).le, ← Complex.ofReal_log p.le, Real.log_pow]
  simp only [LocalHarmonicAnalysis.Lr.dk, Complex.finrank_real_complex]
  push_cast; ring
theorem archimedean_integral_eq_prod_local_integrals {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n m : ℕ} (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (h : m < n)
    {ν : Measure (ArchimedeanGL₃ K m)} (hν : IsSec ν) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (W : CP K → Fn n) (w : CP K → Fn m) (s : ℂ),
      (∀ v, Continuous (W v) ∧ ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant true (W v)) → (∀ v, Continuous (w v) ∧ ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant false (w v)) →
      ∫ y, ArchimedeanUnfolding₂.ArchimedeanIntegrand h.le (prW W) (prW w) s y ∂ν = κ * ∏ v, PsiM h.le s (W v) (w v) := by
  have : IsEmpty (RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨sf, μ, l, hμ, hl, q⟩ := id hν
  obtain ⟨κ, k0, hk⟩ := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison.key hI inferInstance ν μ l hμ q
  have s₁ := (ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison.loc (𝕜 := ℝ) (n := m) hI (volume : Measure (ArchimedeanWhittakerTheory.Jac.AboveDiagonalIndex₃ m → ℝ))).1
  have s₂ := (ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison.loc (𝕜 := ℂ) (n := m) hI (volume : Measure (ArchimedeanWhittakerTheory.Jac.AboveDiagonalIndex₃ m → ℂ))).1
  refine ⟨((κ : ℝ) : ℂ), by exact_mod_cast k0, fun W w s hW hw => ?_⟩
  let Gf : CP K → Gc m → ℂ := fun v t => W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t) * w v t * ArchimedeanWhittakerTheory.GodementSections.ab (ArchimedeanWhittakerTheory.GodementSections.dt t) (s - ((n : ℂ) - m) / 2)
  have e : ∀ y : ArchimedeanGL₃ K m, ArchimedeanUnfolding₂.ArchimedeanIntegrand h.le (prW W) (prW w) s y = ∏ v, Gf v (y.2 v) := fun y => by
    simp only [ArchimedeanUnfolding₂.ArchimedeanIntegrand, prW, LocalIntegrandEulerProduct.archimedeanEmbedding_snd, ArchimedeanUnfolding₂.adI_cpow_eq_prod_norm_det_sq_cpow, Finset.prod_mul_distrib, Gf]
    congr 1
    exact Finset.prod_congr rfl fun v _ => ab_sq _ (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.glDet_ne_zero₃ _) _
  have cG : ∀ v, Continuous (Gf v) := fun v => (((hW v).1.comp (RankinSelbergTheory.PoleAnalysis.emb_cont' h.le)).mul (hw v).1).mul (ArchimedeanWhittakerTheory.GaugeTorusIntegral.ab_cont _)
  have nG : ∀ v u, SymplecticTransfer.UniT u → ∀ g, Gf v (u * g) = Gf v g := fun v u hu g => by
    have e1 := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ps_not true (SymplecticTransfer.supA u.val)
    have e2 : SymplecticTransfer.supA (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le u).val = SymplecticTransfer.supA u.val := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup _ _
    simp only [Gf]
    rw [map_mul, (hW v).2 _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hu), (hw v).2 _ hu, e2]
    have e3 : ArchimedeanWhittakerTheory.GodementSections.dt (u * g) = ArchimedeanWhittakerTheory.GodementSections.dt g := by
      rw [show ArchimedeanWhittakerTheory.GodementSections.dt (u * g) = ArchimedeanWhittakerTheory.GodementSections.dt u * ArchimedeanWhittakerTheory.GodementSections.dt g from by simp [ArchimedeanWhittakerTheory.GodementSections.dt], ArchimedeanWhittakerTheory.GaugeTorusIntegral.glDet_unipotent hu, one_mul]
    rw [e3]
    simp only [Bool.not_true] at e1
    linear_combination (W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le g) * w v g * ArchimedeanWhittakerTheory.GodementSections.ab (ArchimedeanWhittakerTheory.GodementSections.dt g) (s - ((n : ℂ) - m) / 2)) * e1
  have cΦ : Continuous fun g : ArchimedeanGL₃ K m => ∏ v, Gf v (g.2 v) :=
    continuous_finsetProd _ fun v _ => (cG v).comp ((continuous_apply v).comp continuous_snd)
  have i1 := (hk _ cΦ fun u hu g => by
    have e2 : ∀ v, Gf v ((u * g).2 v) = Gf v (g.2 v) := fun v => nG v _ (hu.2 v) _
    simp only [e2]).1
  simp only [e]
  rw [i1, Complex.real_smul]
  congr 1
  have e4 := integral_prod_mul (μ := Measure.pi fun _ : RP K => ArchimedeanWhittakerTheory.GodementSections.νS ℝ m) (ν := Measure.pi fun _ : CP K => ArchimedeanWhittakerTheory.GodementSections.νS ℂ m)
    (fun _ : RP K → Gc' m => (1 : ℂ)) (fun x : CP K → Gc m => ∏ w, Gf w (x w))
  have a1 : ∫ x : RP K → Gc' m, (1 : ℂ) ∂(Measure.pi fun _ : RP K => ArchimedeanWhittakerTheory.GodementSections.νS ℝ m) = 1 := by
    rw [Measure.pi_of_empty]; simp
  have a2 := integral_fintype_prod_eq_prod (μ := fun _ : CP K => ArchimedeanWhittakerTheory.GodementSections.νS ℂ m) Gf
  simp only [one_mul] at e4
  rw [e4, a1, a2, one_mul]
  rfl
end CyclicBaseChange.I.ArchimedeanProductHolomorphy
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.ArchimedeanProductHolomorphy
open scoped Classical ComplexConjugate ComplexOrder ENNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL RankinSelbergTheory LocalIntegrandEulerProduct ArchimedeanUnfolding₂
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs)
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
theorem global_integral_eq_arch_mul_prod (hE : Euler) {π : Cusp K (Fin m)} (hn : 0 < n) (hnm : n < m) (hg : ∀ v, IsIrreducibleGeneric₂ (π.loc v) (psi v))
    {ν} (hν : IsSec ν) {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {D} (hD : IsRationalFundamentalDomain n μ D) : ∃ c : ℝ, 0 < c ∧
    ∀ w w' φ, RankinSelbergTheory.IsSmoothBoundedCuspidal φ → Continuous w' → (∀ u, IsArchimedeanUnitriangular u → ∀ g, w' (u * g) = cb false u * w' g) → ∀ W φ' W', Adm true π W →
      PartialWhittakerCoefficient (χb K true) 1 φ = pW w W → Aut' m φ' w' W' → ∀ᶠ s in lR, ∀ a, HasProd (fun v => PsiJ (psi v) 0 (W v) (W' v) s) a →
        GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D φ φ' s = c * (∫ x, ArchimedeanIntegrand hnm.le w w' s x ∂ν) * a := by
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨c, c0, hEc⟩ := euler_ex hE hμ hDN hν
  refine ⟨c, c0, fun w w' φ hφ wc' wN' W φ' W' hW e₄ hA => ?_⟩
  have D₀ : LocalFamilyData psi 0 W W' := ⟨by omega, fun v => ⟨_, hg v, by simpa [ψb] using hW.1 v⟩, hA.cont, hA.eqv, hA.ae,
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram, eventually_isSphericalEquivariant_of_admissible hW⟩
  obtain ⟨x₁, hx₁⟩ := hA.u1 hnm μ D DN hμ hD hDN φ hφ
  refine ev_lR.2 ⟨x₁, fun s hs => ?_⟩
  obtain ⟨hi, he1⟩ := hx₁ s hs
  have key : ∀ h, PartialWhittakerCoefficient (χb K true) 1 φ (em hnm.le h) * PartialWhittakerCoefficient (χb K !true) 1 φ' h * ((ad h : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2) =
      pW (ArchimedeanIntegrand hnm.le w w' s) (LocalIntegrand 0 W W' s) h := fun h => by
    refine Eq.trans ?_ (D₀.global_integrand_eq_pureTensor_localIntegrand s (fun x => w (archimedeanEmbedding hnm.le x)) w' h)
    rw [Bool.not_true, hA.wk, e₄, pW, pW, RankinSelbergTheory.RootExchange₂.fst_em, finprod_em_eq_finprod_XF_zero D₀ hnm.le h]
  have hc : (∀ v, LocalIntegrand 0 W W' s v ≠ 0) → Continuous (ArchimedeanIntegrand hnm.le w w' s) ∧
      ∀ u, IsArchimedeanUnitriangular u → ∀ g, ArchimedeanIntegrand hnm.le w w' s (u * g) = ArchimedeanIntegrand hnm.le w w' s g := fun hne => by
    obtain ⟨ac, aN⟩ := continuous_equivariant_comp_archimedeanEmbedding hφ e₄ hnm.le (ne_pt D₀ hnm.le hW.2 hne)
    refine ⟨(ac.mul wc').mul (cpow_cont _), fun u hu x => ?_⟩
    simp only [ArchimedeanIntegrand, archimedeanAbsDet_unipotent_mul hu]
    rw [aN u hu, wN' u hu]
    linear_combination (w (archimedeanEmbedding hnm.le x) * w' x * ((adI x : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2)) * archimedeanCharacter_true_mul_false u
  have hi' := hi.congr (ae_of_all _ key)
  exact fun a ha => he1.trans (by rw [integral_congr_ae (ae_of_all _ key), D₀.euler' hEc s hc hi' a ha])
open C4 in
theorem sum_fin {X : Pl K → Type} {ok : ∀ v, X v → Prop} {Z : ∀ v, X v → ℂ → ℂ} {P : Pl K → Polynomial ℂ} {E : ℂ → ℂ}
    {S : Finset (Pl K)} {x0 : ∀ v, X v} (hE : IsInverseEulerProduct P E)
    (a : ∀ v, ∃ (ι : Type) (_ : Fintype ι) (x : ι → X v), (∀ i, ok v (x i)) ∧
      ∀ᶠ s in lR, (∑ i, Z v (x i) s) * (P v).eval (Xs v s) = 1)
    (b : ∀ v ∉ S, ok v (x0 v)) (c : ∀ᶠ s in lR, ∀ v ∉ S, Z v (x0 v) s * (P v).eval (Xs v s) = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → ∀ v, X v), (∀ i v, ok v (Y i v)) ∧ (∀ i, ∀ v ∉ S, Y i v = x0 v) ∧
      ∀ (I : ι → ℂ → ℂ) (Ψ : ℂ → ℂ), (∀ i, ∀ᶠ s in lR, ∀ a, HasProd (fun v => Z v (Y i v) s) a → I i s = Ψ s * a) →
        ∀ᶠ s in lR, ∑ i, I i s = Ψ s * (E s)⁻¹ := by
  choose ι _ x a1 a2 using a
  obtain ⟨x₁, e1, e2⟩ := hE
  let W : (∀ v : S, ι v) → ∀ v, X v := fun i v => if h : v ∈ S then x v (i ⟨v, h⟩) else x0 v
  refine ⟨∀ v : S, ι v, inferInstance, W, fun i v => ?_, fun i v h => dif_neg h, fun I Ψ d3 => ?_⟩
  · simp only [W]; split_ifs with h
    exacts [a1 _ _, b v h]
  filter_upwards [eventually_all.2 d3, ev_lR.2 ⟨_, e2⟩, c, (eventually_all_finset S).2 fun v _ => a2 v] with s h1 h2 h3 h4
  have : ∀ i, I i s = Ψ s * ((E s)⁻¹ * ∏ v : S, Z v (x v (i v)) s * (P v).eval (Xs v.1 s)) := fun i => by
    rw [h1 i _ (hp_mod (S := S) (e := fun v => Z v (W i v) s * (P v).eval (Xs v s)) h2.2.2
      (fun v _ => by have := h2.2.1 v; field_simp) fun v hv => by
        simp only [W, dif_neg hv]; exact eq_inv_of_mul_eq_one_left (h3 v hv)), ← Finset.prod_coe_sort]
    simp [W]
  simp only [this, ← Finset.mul_sum]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    fun (v : S) i => Z v (x v i) s * (P v).eval (Xs v.1 s), Finset.prod_eq_one fun v _ => by
      rw [← Finset.sum_mul]; exact h4 v v.2, mul_one]
def xI (x : CP K → Gc m) : ArchimedeanGL₃ K m := (1, x)
def xh (x : CP K → Gc m) : G K m := (xI x, 1)
theorem continuous_complexPlaces_to_adelicGL : Continuous (xh : (CP K → Gc m) → G K m) :=
  (continuous_const.prodMk continuous_id).prodMk continuous_const
theorem one_le_matrixHeight (g : Gc m) : 1 ≤ hM g := by
  have a : 0 ≤ ∑ i, ∑ j, ‖g.val i j‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have b : 0 ≤ ∑ i, ∑ j, ‖g⁻¹.val i j‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  simp only [hM]; linarith
theorem one_le_P (x : CP K → Gc m) : 1 ≤ ∏ v, hM (x v) := by
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : CP K => (1 : ℝ)) (fun _ _ => zero_le_one) fun v _ => one_le_matrixHeight (x v)
theorem hM_le_prod_hM (x : CP K → Gc m) (v) : hM (x v) ≤ ∏ v, hM (x v) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine le_mul_of_one_le_right (zero_le_one.trans (one_le_matrixHeight _)) ?_
  simpa using Finset.prod_le_prod₀ (s := Finset.univ.erase v) (f := fun _ : CP K => (1 : ℝ)) (fun _ _ => zero_le_one) fun v _ => one_le_matrixHeight (x v)
theorem nrm_le (M : Matrix (Fin m) (Fin m) ℂ) : ‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖M i j‖₊) ≤ ∑ i, ∑ j, ‖M i j‖₊ :=
    Finset.sup_le fun i _ => Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖₊) (fun _ _ => bot_le) (Finset.mem_univ i)
  refine (NNReal.coe_le_coe.2 this).trans_eq ?_
  push_cast; rfl
theorem norm_le_prod_matrixHeight [IsTotallyComplex K] (x : CP K → Gc m) : ‖rI (xI x)‖ ≤ ∏ v, hM (x v) ∧ ‖rI (xI x)⁻¹‖ ≤ ∏ v, hM (x v) := by
  have : IsEmpty (RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  have P0 : 0 ≤ ∏ v, hM (x v) := zero_le_one.trans (one_le_P x)
  have a : ∀ g : ArchimedeanGL₃ K m, ‖(rI g).1‖ ≤ ∏ v, hM (x v) := fun g => (pi_norm_le_iff_of_nonneg P0).2 isEmptyElim
  have s1 : ∀ v, 0 ≤ ∑ i, ∑ j, ‖(x v).val i j‖ := fun v => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have s2 : ∀ v, 0 ≤ ∑ i, ∑ j, ‖(x v)⁻¹.val i j‖ := fun v => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max_le (a _) ((pi_norm_le_iff_of_nonneg P0).2 fun v => ?_), max_le (a _) ((pi_norm_le_iff_of_nonneg P0).2 fun v => ?_)⟩
  · refine (nrm_le _).trans (le_trans ?_ (hM_le_prod_hM x v))
    have := s2 v
    simp only [hM]; show ∑ i, ∑ j, ‖(x v).val i j‖ ≤ _; linarith
  · refine (nrm_le _).trans (le_trans ?_ (hM_le_prod_hM x v))
    have := s1 v
    simp only [hM]; show ∑ i, ∑ j, ‖(x v)⁻¹.val i j‖ ≤ _; linarith
theorem fix_x {φ : G K m → ℂ} {U : Subgroup (GF K m)} (h : Fix U φ) (x : CP K → Gc m) : Fix U (SymplecticTransfer.rt (xh x) φ) := fun u hu g => by
  show φ (g * (1, u) * xh x) = φ (g * xh x)
  rw [show g * (1, u) * xh x = g * xh x * (1, u) from Prod.ext (by simp [xh]) (by simp [xh])]
  exact h u hu _
theorem term [IsTotallyComplex K] (hI : GlobalIntegralEntire) (hn : 0 < n) (hnm : n < m) {μ : Measure (G K n)} {D} (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain n μ D)
    {φ : G K m → ℂ} {φ' : G K n → ℂ} (hφ : RankinSelbergTheory.IsSmoothBoundedCuspidal φ) (au : Au φ') (mg : ∃ r B, HasModerateGrowth₃ r B φ') (R : ℝ) : ∃ (C : ℝ) (r : ℕ), ∀ x : CP K → Gc m,
      Differentiable ℂ (GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D (SymplecticTransfer.rt (xh x) φ) φ') ∧ ∀ s : ℂ, ‖s‖ ≤ R →
        ‖GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D (SymplecticTransfer.rt (xh x) φ) φ' s‖ ≤ C * (∏ v, hM (x v)) ^ r := by
  obtain ⟨U, Uo, Uf⟩ := hφ.lev
  obtain ⟨r, B', mg⟩ := mg
  obtain ⟨k, C, hC⟩ := hI K n m hnm true U μ D r (-R) R hn Uo hμ hD
  obtain ⟨B, hB⟩ := hφ.bd k
  refine ⟨C * B * B', 2 * k, fun x => ?_⟩
  have P1 := one_le_P x
  have hD' : ‖rI (xh x).1⁻¹‖ * ‖rI (xh x).1‖ ≤ (∏ v, hM (x v)) ^ 2 := by
    obtain ⟨a, b⟩ := norm_le_prod_matrixHeight x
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
    Measurable fun x : CP K → Gc m => GlobalRankinSelbergIntegral₂ hnm (χb K true) μ D (SymplecticTransfer.rt (xh x) φ) φ' s := by
  have e : ∀ (y : G K m) (h : G K n), PartialWhittakerCoefficient (χb K true) (n + 1) (SymplecticTransfer.rt y φ) (em hnm h) = PartialWhittakerCoefficient (χb K true) (n + 1) φ (em hnm h * y) :=
    fun y h => by simp only [PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc]
  simp only [GlobalRankinSelbergIntegral₂, e]
  have c : Continuous fun p : (CP K → Gc m) × G K n => PartialWhittakerCoefficient (χb K true) (n + 1) φ (em hnm p.2 * xh p.1) * φ' p.2 *
      ((ad p.2 : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2) :=
    (((A1.continuous_partialWhittakerCoefficient (L2.ps_χb true) hφ _).comp (((C2.em_cont hnm).comp continuous_snd).mul (continuous_complexPlaces_to_adelicGL.comp continuous_fst))).mul
      (h'.comp continuous_snd)).mul ((continuous_ofReal_cpow_of_pos ad_cont (fun _ => ad_pos _) _).comp continuous_snd)
  exact (c.stronglyMeasurable.integral_prod_right' (ν := μ.restrict D)).measurable
end CyclicBaseChange.I.ArchimedeanProductHolomorphy
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
open scoped Classical ComplexConjugate ComplexOrder ENNReal
open AutomorphicRepresentationsGL RankinSelbergTheory LocalIntegrandEulerProduct ArchimedeanUnfolding₂ ArchimedeanProductHolomorphy
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open SymplecticTransfer (rt)
namespace ArchimedeanProductHolomorphy
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n m : ℕ}
theorem continuous_prod_over_places {W : CP K → Fn n} (h : ∀ v, Continuous (W v)) : Continuous (prW W : ArchimedeanGL₃ K n → ℂ) :=
  continuous_finsetProd _ fun v _ => (h v).comp ((continuous_apply v).comp continuous_snd)
theorem prod_over_places_unipotent_mul {w : CP K → Fn n} (h : ∀ v, ArchimedeanWhittakerTheory.GodementSections.IsUnipotentEquivariant false (w v)) (u) (hu : IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K n) :
    prW w (u * g) = cb false u * prW w g := by
  simp only [prW, RankinSelbergTheory.PoleAnalysis.unipotentCharacter_eq_prod, c1_ps, Prod.snd_mul, Pi.mul_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => h v _ (hu.2 v) _
theorem whittaker_rightTranslate_eq_prod {φ : RankinSelbergTheory.G K n → ℂ} {W : CP K → Fn n} {Wf} (e : PartialWhittakerCoefficient (χb K true) 1 φ = pW (prW W) Wf) (x : CP K → Gc n) :
    PartialWhittakerCoefficient (χb K true) 1 (rt (xh x) φ) = pW (prW fun v => rt (x v) (W v)) Wf := funext fun g => by
  have e1 : PartialWhittakerCoefficient (χb K true) 1 (rt (xh x) φ) g = PartialWhittakerCoefficient (χb K true) 1 φ (g * xh x) := by simp only [PartialWhittakerCoefficient, rt, mul_assoc]
  rw [e1, e]
  show prW W (g.1 * xI x) * ∏ᶠ v, Wf v (cp v (g.2 * 1)) = _
  rw [mul_one]
  rfl
end ArchimedeanProductHolomorphy
theorem globR (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (G : GT2) : GlobalIntegralDiscBound := by
  intro k _ _ n m h a π f α α' W w hm ua uπ hf a0 a0' hW fW fw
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
  obtain ⟨κ, κ0, hκ⟩ := archimedean_integral_eq_prod_local_integrals hI h hν
  obtain ⟨ι, _, Y, Yok, YS, Ysum⟩ := sum_fin (ok := C4.okJ a π) (Z := fun v x => PsiJ (psi v) 0 x.1 x.2) (S := D.S)
    (x0 := fun v => (D.W v, D.W' v)) hE (fun v => by
      obtain ⟨ι, _, W, W', a, b⟩ := sum_zetaIntegral_lFactor_of_lt (D.g v) h (C4.le_lt h (J v))
      exact ⟨ι, inferInstance, fun i => (W i, W' i), a, b.mono fun s h => h.1⟩) (fun v hv => ⟨(D.w v hv).1, (D.w' v hv).1⟩)
    ((D.valJ hn hm J h).mono fun s h v hv => (h v hv).1)
  have A1 := fun i => D.adm (W := fun v => (Y i v).1) (fun v => (Yok i v).1) fun v hv => congrArg Prod.fst (YS i v hv)
  have A2 := fun i => D.adm' (W := fun v => (Y i v).2) (fun v => (Yok i v).2) fun v hv => congrArg Prod.snd (YS i v hv)
  choose φ φS φe using fun i => smoothWhittakerFactorisation_of_fac fW _ (A1 i)
  choose φ' Φ using fun i => aut_of (m := n) Core0.cuspidalUnfolding_holds hm (fun p => (D.g' p).inv) (smoothWhittakerFactorisation_of_fac fw) (A2 i)
  have hw := fun v => (hW v).2
  have wc : Continuous (prW w : ArchimedeanGL₃ k m → ℂ) := continuous_prod_over_places fun v => (hw v).cont
  have wN := prod_over_places_unipotent_mul (fun v => (hw v).ne)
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
    have hWt : ∀ v, ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge true α (rt (x v) (W v)) := fun v => ((ArchimedeanWhittakerTheory.GodementSections.whB ℂ _).2.2.2 _ _ _ a0 (hW v).1).2 (x v)
    have far := Ysum (fun i => GlobalRankinSelbergIntegral₂ h.le (χb k true) μ Dm (rt (xh x) (φ i)) (φ' i))
      (fun s => (c : ℂ) * ∫ y, ArchimedeanIntegrand h.le (prW fun v => rt (x v) (W v)) (prW w) s y ∂ν) fun i =>
      Kc (prW fun v => rt (x v) (W v)) (prW w) _ (L2.smoothCuspidal_rightTranslate (φS i) (xh x)) wc wN _ (φ' i) _ (A1 i) (whittaker_rightTranslate_eq_prod (φe i) x) (Φ i)
    have far2 : ∀ᶠ s in lR, ∑ i, GlobalRankinSelbergIntegral₂ h.le (χb k true) μ Dm (rt (xh x) (φ i)) (φ' i) s =
        (c : ℂ) * κ * f s * ∏ v, PsiM h.le s (rt (x v) (W v)) (w v) := by
      filter_upwards [far, C4.eventually_eq_of_isFinitePart hE lf] with s e1 e2
      rw [e1, e2, hκ _ _ s (fun v => ⟨(hWt v).cont, (hWt v).ne⟩) fun v => ⟨(hw v).cont, (hw v).ne⟩, Pi.one_apply]
      ring
    have oU : IsOpen {s : ℂ | α + α' < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have dg : DifferentiableOn ℂ (fun s => (c : ℂ) * κ * f s * ∏ v, PsiM h.le s (rt (x v) (W v)) (w v)) {s | α + α' < s.re} :=
      (df.differentiableOn.const_mul _).mul (DifferentiableOn.fun_finset_prod fun v _ => differentiableOn_local_rankinSelberg_integral G h a0 a0' (hWt v) (hw v))
    obtain ⟨x₀, hx₀⟩ := ev_lR.1 far2
    have zr : (((max x₀ (α + α') + 1 : ℝ)) : ℂ).re = max x₀ (α + α') + 1 := Complex.ofReal_re _
    have hz : (((max x₀ (α + α') + 1 : ℝ)) : ℂ) ∈ {s : ℂ | α + α' < s.re} := by
      show _ < (((max x₀ (α + α') + 1 : ℝ)) : ℂ).re
      rw [zr]; linarith [le_max_right x₀ (α + α')]
    have ev : (fun s => ∑ i, GlobalRankinSelbergIntegral₂ h.le (χb k true) μ Dm (rt (xh x) (φ i)) (φ' i) s) =ᶠ[𝓝 (((max x₀ (α + α') + 1 : ℝ)) : ℂ)]
        fun s => (c : ℂ) * κ * f s * ∏ v, PsiM h.le s (rt (x v) (W v)) (w v) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show x₀ < (((max x₀ (α + α') + 1 : ℝ)) : ℂ).re by rw [zr]; linarith [le_max_left x₀ (α + α')])] with s hs using hx₀ s hs
    have := (dI.differentiableOn.analyticOnNhd oU).eqOn_of_preconnected_of_eventuallyEq (dg.analyticOnNhd oU)
      (convex_halfSpace_re_gt _).isPreconnected hz ev
    exact fun s hs => this hs
theorem globI (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (G : GT2) : GlobalIntegralForTranslates := by
  intro k _ _ n m h a π f α α' W w hm ua uπ hf a0 a0' hW fW fw
  obtain ⟨I, c, c0, mI, b, d⟩ := globR hI G k n m h a π f α α' W w hm ua uπ hf a0 a0' hW fW fw
  obtain ⟨C, r, hb⟩ := b 2
  exact ⟨I, c, C, r, c0, mI, fun x => ⟨(d x).1, fun s hs => hb x s hs, (d x).2⟩⟩
end CyclicBaseChange.I
end
end
