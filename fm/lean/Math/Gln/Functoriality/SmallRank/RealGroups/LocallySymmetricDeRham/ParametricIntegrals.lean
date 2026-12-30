import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
section
open MeasureTheory Filter Topology
open LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothParametricIntegrals
section P
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  (L : LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG G A) {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] (ν : Measure Z) (φ : G → ℂ) (c : Z → ℂ) (p : Z → G)
def intW (W : Z → ℂ) (x : G) : ℂ := ∫ z, (c z * φ (p z * x)) * W z ∂ν
def rightDerivParametricIntegral (Y : L.g) (W : Z → ℂ) (x : G) : ℂ := ∫ z, (c z * rightLieDerivative₂ L Y (fun x => φ (p z * x)) x) * W z ∂ν
structure Good (W : Z → ℂ) : Prop where
  int : Integrable W ν
  sm : IsLocallySmoothRestriction L (intW ν φ c p W)
  dr : ∀ Y x, rightLieDerivative₂ L Y (intW ν φ c p W) x = rightDerivParametricIntegral L ν φ c p Y W x
variable {L ν φ c p}
theorem integrable_mul_of_hasCompactSupport {b W : Z → ℂ} (hb : Continuous b) (cb : HasCompactSupport b) (hW : Integrable W ν) :
    Integrable (fun z => b z * W z) ν := by
  obtain ⟨M, hM⟩ := hb.bounded_above_of_compact_support cb
  refine (hW.norm.const_mul M).mono' (hb.aestronglyMeasurable.mul hW.1) (.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)
def MulCLM (c : Z → ℂ) (z : Z) : ℂ →L[ℝ] ℂ := c z • ContinuousLinearMap.id ℝ ℂ
@[simp] theorem mulCLM_apply (z : Z) (u : ℂ) : MulCLM c z u = c z * u := rfl
theorem continuous_mulCLM (hc : Continuous c) : Continuous (MulCLM c) := hc.smul continuous_const
theorem hasCompactSupport_mulCLM (cs : HasCompactSupport c) : HasCompactSupport (MulCLM c) :=
  HasCompactSupport.intro cs.isCompact fun z hz => ContinuousLinearMap.ext fun u => by
    show c z * u = 0
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
theorem wd_eq {q : Z → ℝ} (dm : Measurable fun z => ENNReal.ofReal (q z)) (h0 : ∀ z, 0 ≤ q z) (u : Z → ℂ) :
    ∫ z, MulCLM c z (u z) ∂(ν.withDensity fun z => ENNReal.ofReal (q z)) = ∫ z, (c z * u z) * (q z : ℂ) ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul dm (.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (h0 z), mulCLM_apply, Complex.real_smul]
  ring
variable (hφ : IsLocallySmoothRestriction L φ) (hc : Continuous c) (cs : HasCompactSupport c) (hp : Continuous p)
include hφ hc cs hp
theorem good_comb {W₁ W₂ : Z → ℂ} (h₁ : Good L ν φ c p W₁) (h₂ : Good L ν φ c p W₂) (k l : ℂ) :
    Good L ν φ c p fun z => k * W₁ z + l * W₂ z := by
  have b1 : ∀ x, Continuous fun z => c z * φ (p z * x) := fun x =>
    hc.mul (hφ.cont.comp (hp.mul continuous_const))
  have b2 : ∀ Y x, Continuous fun z => c z * rightLieDerivative₂ L Y (fun x => φ (p z * x)) x := fun Y x => by
    have : (fun z => c z * rightLieDerivative₂ L Y (fun x => φ (p z * x)) x) = fun z => c z * rightLieDerivative₂ L Y φ (p z * x) := by
      funext z; rw [dR_mul_left]
    rw [this]
    exact hc.mul ((hφ.smooth_rightLieDerivative Y).cont.comp (hp.mul continuous_const))
  have lin : ∀ {b : Z → ℂ}, Continuous b → HasCompactSupport b →
      ∫ z, b z * (k * W₁ z + l * W₂ z) ∂ν = k * ∫ z, b z * W₁ z ∂ν + l * ∫ z, b z * W₂ z ∂ν := fun {b} hb cb => by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((integrable_mul_of_hasCompactSupport hb cb h₁.int).const_mul k)
      ((integrable_mul_of_hasCompactSupport hb cb h₂.int).const_mul l)]
    exact integral_congr_ae (.of_forall fun z => by ring)
  have e : intW ν φ c p (fun z => k * W₁ z + l * W₂ z) = fun x => k * intW ν φ c p W₁ x + l * intW ν φ c p W₂ x := by
    funext x
    exact lin (b1 x) cs.mul_right
  refine ⟨(h₁.int.const_mul k).add (h₂.int.const_mul l), ?_, fun Y x => ?_⟩
  · rw [e]
    exact ((smooth_const_lieGroup k).mul h₁.sm).add ((smooth_const_lieGroup l).mul h₂.sm)
  · rw [e]
    have d := ((h₁.sm.hR Y x).const_mul k).add ((h₂.sm.hR Y x).const_mul l)
    have d' := d.deriv
    refine d'.trans ?_
    rw [show rightLieDerivative₂ L Y (intW ν φ c p W₁) x = _ from h₁.dr Y x, show rightLieDerivative₂ L Y (intW ν φ c p W₂) x = _ from h₂.dr Y x]
    exact (lin (b2 Y x) cs.mul_right).symm
theorem good_pos {q : Z → ℝ} (m : Measurable q) (h0 : ∀ z, 0 ≤ q z) (hi : Integrable q ν) :
    Good L ν φ c p fun z => (q z : ℂ) := by
  have dm : Measurable fun z => ENNReal.ofReal (q z) := m.ennreal_ofReal
  haveI : IsFiniteMeasure (ν.withDensity fun z => ENNReal.ofReal (q z)) := isFiniteMeasure_withDensity_ofReal hi.2
  have hB := continuous_mulCLM hc
  have cB := hasCompactSupport_mulCLM cs
  have e1 : ∀ u : Z → ℂ, ∫ z, MulCLM c z (u z) ∂(ν.withDensity fun z => ENNReal.ofReal (q z)) = ∫ z, (c z * u z) * (q z : ℂ) ∂ν :=
    fun u => wd_eq dm h0 u
  have e2 : intW ν φ c p (fun z => (q z : ℂ)) =
      fun x => ∫ z, MulCLM c z (φ (p z * x * 1)) ∂(ν.withDensity fun z => ENNReal.ofReal (q z)) := by
    funext x
    rw [e1]
    simp only [intW, mul_one]
  refine ⟨hi.ofReal, ?_, fun Y x => ?_⟩
  · rw [e2]
    exact IsLocallySmoothRestriction.par (ν.withDensity fun z => ENNReal.ofReal (q z)) hφ hB cB hp continuous_const
  · rw [e2, IsLocallySmoothRestriction.par_R (ν.withDensity fun z => ENNReal.ofReal (q z)) hφ hB cB hp continuous_const Y x, e1]
    simp only [rightDerivParametricIntegral, mul_one]
theorem good_all {W : Z → ℂ} (m : Measurable W) (hW : Integrable W ν) : Good L ν φ c p W := by
  have mr : Measurable fun z => (W z).re := Complex.measurable_re.comp m
  have mi : Measurable fun z => (W z).im := Complex.measurable_im.comp m
  have ir : Integrable (fun z => (W z).re) ν := hW.re
  have ii : Integrable (fun z => (W z).im) ν := hW.im
  have g1 := good_pos (L := L) (φ := φ) (c := c) (p := p) hφ hc cs hp (mr.max measurable_const) (fun z => le_max_right _ _) ir.pos_part
  have g2 := good_pos (L := L) (φ := φ) (c := c) (p := p) hφ hc cs hp (mr.neg.max measurable_const) (fun z => le_max_right _ _) ir.neg_part
  have g3 := good_pos (L := L) (φ := φ) (c := c) (p := p) hφ hc cs hp (mi.max measurable_const) (fun z => le_max_right _ _) ii.pos_part
  have g4 := good_pos (L := L) (φ := φ) (c := c) (p := p) hφ hc cs hp (mi.neg.max measurable_const) (fun z => le_max_right _ _) ii.neg_part
  have g5 := good_comb hφ hc cs hp (good_comb hφ hc cs hp g1 g2 1 (-1)) (good_comb hφ hc cs hp g3 g4 1 (-1)) 1 Complex.I
  have e : (fun z => (1 : ℂ) * ((1 : ℂ) * ((max (W z).re 0 : ℝ) : ℂ) + (-1) * ((max (-(W z).re) 0 : ℝ) : ℂ)) +
      Complex.I * ((1 : ℂ) * ((max (W z).im 0 : ℝ) : ℂ) + (-1) * ((max (-(W z).im) 0 : ℝ) : ℂ))) = W := by
    funext z
    have a1 : ((max (W z).re 0 : ℝ) : ℂ) - ((max (-(W z).re) 0 : ℝ) : ℂ) = ((W z).re : ℂ) := by
      exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (max_zero_sub_max_neg_zero_eq_self (W z).re)
    have a2 : ((max (W z).im 0 : ℝ) : ℂ) - ((max (-(W z).im) 0 : ℝ) : ℂ) = ((W z).im : ℂ) := by
      exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (max_zero_sub_max_neg_zero_eq_self (W z).im)
    conv_rhs => rw [← Complex.re_add_im (W z), ← a1, ← a2]
    ring
  convert g5 using 1
  exact e.symm
end P
end SmoothParametricIntegrals
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothParametricIntegrals
section W
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)
abbrev hSig : ClosedInv g.Γ g.𝒩 g.μ g.D (C2S g.Γ g.μ g.D g.𝒩) := cuspidalL2Space_closed_invariant g.hD
abbrev hSig0 : ClosedInv g.Γ ∅ g.μ g.D (C2S g.Γ g.μ g.D ∅) := cuspidalL2Space_closed_invariant g.hD
def absCuspForm (φ : C2S g.Γ g.μ g.D g.𝒩) : C2S g.Γ g.μ g.D ∅ :=
  ⟨fun y => (‖φ.1 y‖ : ℂ), Complex.continuous_ofReal.comp φ.2.1.norm, fun γ h x => by simp only [φ.2.2.1 γ h x],
    φ.2.2.2.1.norm.ofReal, fun _ h => h.elim⟩
theorem norm_absCuspForm (φ : C2S g.Γ g.μ g.D g.𝒩) : ‖jH (hSig0 g) (absCuspForm g φ)‖ = ‖jH (hSig g) φ‖ := by
  rw [norm_hilbertEmbedding, norm_hilbertEmbedding, eLpNorm_congr_norm_ae (g := φ.1) (absCuspForm g φ).2.2.2.1.aestronglyMeasurable φ.2.2.2.1.aestronglyMeasurable
    (.of_forall fun y => by simp [absCuspForm])]
theorem inner_toL2_eq_setIntegral {𝒩' : Set (Subgroup g.H)} (ψ φ : C2S g.Γ g.μ g.D 𝒩') :
    ⟪jH (cuspidalL2Space_closed_invariant g.hD) ψ, jH (cuspidalL2Space_closed_invariant g.hD) φ⟫_ℂ = ∫ y in g.D, φ.1 y * conj (ψ.1 y) ∂g.μ :=
  (inner_hilbertEmbedding (cuspidalL2Space_closed_invariant g.hD) φ _).trans (integral_congr_ae (by filter_upwards [jH_ae_eq_restrict (cuspidalL2Space_closed_invariant g.hD) ψ] with y hy; rw [hy]))
theorem int_bound (ψ φ : C2S g.Γ g.μ g.D g.𝒩) (j : g.H) :
    ∫ y in g.D, ‖φ.1 (y * j)‖ * ‖ψ.1 y‖ ∂g.μ ≤ ‖jH (hSig g) φ‖ * ‖jH (hSig g) ψ‖ := by
  have e := inner_toL2_eq_setIntegral g (absCuspForm g ψ) (rtL (hSig0 g) j (absCuspForm g φ))
  have n := norm_inner_le_norm (𝕜 := ℂ) (jH (hSig0 g) (absCuspForm g ψ)) (jH (hSig0 g) (rtL (hSig0 g) j (absCuspForm g φ)))
  rw [norm_hilbertEmbedding_rightTranslate (hSig0 g) g.hD, norm_absCuspForm, norm_absCuspForm] at n
  have e2 : ∫ y in g.D, (rtL (hSig0 g) j (absCuspForm g φ)).1 y * conj ((absCuspForm g ψ).1 y) ∂g.μ =
      ((∫ y in g.D, ‖φ.1 (y * j)‖ * ‖ψ.1 y‖ ∂g.μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show (‖φ.1 (y * j)‖ : ℂ) * conj (‖ψ.1 y‖ : ℂ) = _
    simp
  rw [e, e2, Complex.norm_real] at n
  exact (le_abs_self _).trans (by simpa [mul_comm] using n)
theorem j1_cont : Continuous g.j1 := g.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
theorem e_j1 (x : g.H) (z : G) : g.e (x * g.j1 z) = ((g.e x).1 * z, (g.e x).2) := by
  rw [map_mul]
  show g.e x * g.e (g.e.symm (z, 1)) = _
  rw [g.e.apply_symm_apply]
  exact Prod.ext rfl (mul_one _)
theorem integrable_smul_translate {a : G → ℂ} (ha : Continuous a) (hc : HasCompactSupport a) (v : g.π.E) :
    Integrable (fun z => a z • g.π1.ρ z v) g.μG :=
  have := g.hG
  (ha.smul (g.π1.cont v)).integrable_of_hasCompactSupport hc.smul_right
theorem translate_toL2_eq_toL2_rightTranslate (z : G) (φ : C2S g.Γ g.μ g.D g.𝒩) :
    g.π1.ρ z (jH (hSig g) φ) = jH (hSig g) (EisensteinContinuation.N.rtL (hSig g) (g.j1 z) φ) := EisensteinContinuation.N.π0_j (hSig g) g.hD _ _
theorem inner_integratedOperator_eq_integral {b : G → ℂ} (hb : Continuous b) (cb : HasCompactSupport b) (ψ φ : C2S g.Γ g.μ g.D g.𝒩) :
    ⟪jH (hSig g) ψ, opI g b (jH (hSig g) φ)⟫_ℂ =
      ∫ x in g.D, (∫ z, b z * φ.1 (x * g.j1 z) ∂g.μG) * conj (ψ.1 x) ∂g.μ ∧
    Integrable (fun x => (∫ z, b z * φ.1 (x * g.j1 z) ∂g.μG) * conj (ψ.1 x)) (g.μ.restrict g.D) := by
  have := g.hG
  have hj := j1_cont g
  set F : G → g.H → ℂ := fun z x => b z * (φ.1 (x * g.j1 z) * conj (ψ.1 x)) with hFd
  have cφ := φ.2.1
  have cψ := ψ.2.1
  have hm : AEStronglyMeasurable (Function.uncurry F) (g.μG.prod (g.μ.restrict g.D)) := by
    refine Continuous.aestronglyMeasurable ?_
    exact (hb.comp continuous_fst).mul ((cφ.comp (continuous_snd.mul (hj.comp continuous_fst))).mul
      (Complex.continuous_conj.comp (cψ.comp continuous_snd)))
  have i1 : ∀ z, Integrable (F z) (g.μ.restrict g.D) := fun z =>
    (((EisensteinContinuation.N.rtL (hSig g) (g.j1 z) φ).2.2.2.1).integrable_mul ψ.2.2.2.1.star).const_mul (b z)
  have hF : Integrable (Function.uncurry F) (g.μG.prod (g.μ.restrict g.D)) := by
    refine (integrable_prod_iff hm).2 ⟨.of_forall i1, ?_⟩
    refine Integrable.mono' ((hb.norm.integrable_of_hasCompactSupport cb.norm).mul_const
      (‖jH (hSig g) φ‖ * ‖jH (hSig g) ψ‖)) hm.norm.integral_prod_right' (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have e : ∀ x, ‖Function.uncurry F (z, x)‖ = ‖b z‖ * (‖φ.1 (x * g.j1 z)‖ * ‖ψ.1 x‖) := fun x => by
      simp [F, Function.uncurry]
    simp only [e, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (int_bound g ψ φ _) (norm_nonneg _)
  have e1 : ∀ z, ⟪jH (hSig g) ψ, b z • g.π1.ρ z (jH (hSig g) φ)⟫_ℂ = ∫ x in g.D, F z x ∂g.μ := fun z => by
    rw [inner_smul_right, translate_toL2_eq_toL2_rightTranslate, inner_toL2_eq_setIntegral, ← integral_const_mul]
    rfl
  have e2 : ∀ x, ∫ z, F z x ∂g.μG = (∫ z, b z * φ.1 (x * g.j1 z) ∂g.μG) * conj (ψ.1 x) := fun x => by
    rw [← integral_mul_const]; simp only [F, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [opI, ← integral_inner (integrable_smul_translate g hb cb _)]
    simp only [e1]
    rw [integral_integral_swap hF]
    simp only [e2]
  · exact hF.integral_prod_right.congr (.of_forall fun x => e2 x)
theorem integral_dR_mul_eq_neg (μ : Measure G) [IsTwoSidedHaarMeasure μ] {a u : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) (hu : IsLocallySmoothRestriction S.toLG u) (Z) :
    ∫ z, rightLieDerivative₂ S.toLG Z a z * u z ∂μ = -∫ z, a z * rightLieDerivative₂ S.toLG Z u z ∂μ := by
  have hf : IsLocallySmoothRestriction S.toLG fun z => a z * u z := ha.mul hu
  have z0 := EulerPoincareKernelHomotopy.int_R S μ Z (f := fun z => a z * u z) (fun z => by
    obtain ⟨F, h1, h2⟩ := hf z; exact ⟨F, h1.contDiffAt, h2⟩) ca.isCompact
    (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
  have e : ∀ z, (EulerPoincareKernelHomotopy.RightTranslationFlow S Z).D (fun z => a z * u z) z = rightLieDerivative₂ S.toLG Z a z * u z + a z * rightLieDerivative₂ S.toLG Z u z := fun z => by
    show deriv (fun t => a (z * S.ex Z t) * u (z * S.ex Z t)) 0 = _
    have h0 : z * S.toLG.ex Z 0 = z := by rw [S.toLG.ex_zero, mul_one]
    have h := (ha.hR Z z).mul (hu.hR Z z)
    simp only [h0] at h
    exact h.deriv
  simp only [e] at z0
  have i1 : Integrable (fun z => rightLieDerivative₂ S.toLG Z a z * u z) μ :=
    ((ha.smooth_rightLieDerivative Z).cont.mul hu.cont).integrable_of_hasCompactSupport (cs_R ca Z).mul_right
  have i2 : Integrable (fun z => a z * rightLieDerivative₂ S.toLG Z u z) μ :=
    (ha.cont.mul (hu.smooth_rightLieDerivative Z).cont).integrable_of_hasCompactSupport ca.mul_right
  rw [integral_add i1 i2] at z0
  exact eq_neg_of_add_eq_zero_left z0
theorem dExt_comp {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) (y : G × Gf) (w : G) (P : Finset ι) :
    ∑ i, ∑ Q, eps ℂ i P Q * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) Q) w = dExt S c (y.1 * w, y.2) P := by
  have hU : IsLocallySmoothRestriction S.toLG fun z => c (y.1 * z, y.2) := (hc y.2).shL y.1
  have e : ∀ Z Q, rightLieDerivative₂ S.toLG Z (fun z => c (y.1 * z, y.2) Q) w = dRight S Z c (y.1 * w, y.2) Q := fun Z Q => by
    have h1 := (hasDerivAt_pi.1 (hU.hR Z w) Q).deriv
    have h2 : dRight S Z c (y.1 * w, y.2) = rightLieDerivative₂ S.toLG Z (fun z => c (y.1 * z, y.2)) w := by
      simp only [dRight, rightLieDerivative₂, mul_assoc]
    rw [h2]
    simpa [rightLieDerivative₂, mul_assoc] using h1
  simp only [e, dExt, Finset.sum_apply, Matrix.mulVec, dotProduct]
theorem sum_zero (μ : Measure G) [IsTwoSidedHaarMeasure μ] {c : Frm G Gf ι} (hc : IsSmoothForm₂ S c) (hd : dExt S c = 0) {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a)
    (ca : HasCompactSupport a) (y : G × Gf) (P : Finset ι) :
    ∑ i, ∑ Q, eps ℂ i P Q * ∫ z, rightLieDerivative₂ S.toLG (S.Y i) a z * c (y.1 * z, y.2) Q ∂μ = 0 := by
  have hU : IsLocallySmoothRestriction S.toLG fun z => c (y.1 * z, y.2) := (hc y.2).shL y.1
  have hQ := fun Q => hU.app Q
  simp only [fun i Q => integral_dR_mul_eq_neg S μ ha ca (hQ Q) (S.Y i)]
  have i1 : ∀ i Q, Integrable (fun z => a z * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) Q) z) μ := fun i Q =>
    (ha.cont.mul ((hQ Q).smooth_rightLieDerivative _).cont).integrable_of_hasCompactSupport ca.mul_right
  simp only [mul_neg, Finset.sum_neg_distrib, neg_eq_zero, ← integral_const_mul]
  have e1 : ∀ i, ∑ Q, ∫ z, eps ℂ i P Q * (a z * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) Q) z) ∂μ =
      ∫ z, ∑ Q, eps ℂ i P Q * (a z * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) Q) z) ∂μ := fun i =>
    (integral_finsetSum _ fun Q _ => (i1 i Q).const_mul _).symm
  simp only [e1]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun Q _ => (i1 i Q).const_mul _]
  have e2 : ∀ z, ∑ i, ∑ Q, eps ℂ i P Q * (a z * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) Q) z) = 0 := fun z => by
    have h := dExt_comp S hc y z P
    rw [hd] at h
    have : ∑ i, ∑ Q, eps ℂ i P Q * (a z * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) Q) z) =
        a z * ∑ i, ∑ Q, eps ℂ i P Q * rightLieDerivative₂ S.toLG (S.Y i) (fun z => c (y.1 * z, y.2) Q) z := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun Q _ => by ring
    rw [this, h]; simp
  simp only [e2, integral_zero]
theorem weak_core {c : Frm G Gf ι} {v : Finset ι → g.π.E} (hc : IsSmoothForm₂ S c) (hd : dExt S c = 0)
    (hv : ∀ P, Repr g (v P) fun x => c x P) {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) :
    dW S g a v = 0 := by
  have := g.hG
  choose φ h1 h2 using hv
  have hb : ∀ i, Continuous (frameRightDeriv S i a) := fun i => (ha.smooth_rightLieDerivative (S.Y i)).cont
  have cb : ∀ i, HasCompactSupport (frameRightDeriv S i a) := fun i => cs_R ca (S.Y i)
  funext P
  have key : ∀ ψ : C2S g.Γ g.μ g.D g.𝒩, ⟪jH (hSig g) ψ, dW S g a v P⟫_ℂ = 0 := fun ψ => by
    have e : ∀ i Q, ⟪jH (hSig g) ψ, opI g (frameRightDeriv S i a) (v Q)⟫_ℂ = _ := fun i Q =>
      (h1 Q ▸ (inner_integratedOperator_eq_integral g (hb i) (cb i) ψ (φ Q)).1)
    have ii : ∀ i Q, Integrable _ _ := fun i Q => (inner_integratedOperator_eq_integral g (hb i) (cb i) ψ (φ Q)).2
    simp only [dW, inner_neg_right, inner_sum, inner_smul_right, e, neg_eq_zero, ← integral_const_mul]
    have e1 : ∀ i, ∑ Q, ∫ x in g.D, eps ℂ i P Q * ((∫ z, frameRightDeriv S i a z * (φ Q).1 (x * g.j1 z) ∂g.μG) * conj (ψ.1 x)) ∂g.μ =
        ∫ x in g.D, ∑ Q, eps ℂ i P Q * ((∫ z, frameRightDeriv S i a z * (φ Q).1 (x * g.j1 z) ∂g.μG) * conj (ψ.1 x)) ∂g.μ := fun i =>
      (integral_finsetSum _ fun Q _ => (ii i Q).const_mul _).symm
    simp only [e1]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun Q _ => (ii i Q).const_mul _]
    have e2 : ∀ x, ∑ i, ∑ Q, eps ℂ i P Q * ((∫ z, frameRightDeriv S i a z * (φ Q).1 (x * g.j1 z) ∂g.μG) * conj (ψ.1 x)) = 0 := fun x => by
      have h := sum_zero S g.μG hc hd ha ca (g.e x) P
      have : ∀ i Q, ∫ z, frameRightDeriv S i a z * (φ Q).1 (x * g.j1 z) ∂g.μG =
          ∫ z, rightLieDerivative₂ S.toLG (S.Y i) a z * c ((g.e x).1 * z, (g.e x).2) Q ∂g.μG := fun i Q =>
        integral_congr_ae (.of_forall fun z => by
          show frameRightDeriv S i a z * (φ Q).1 (x * g.j1 z) = rightLieDerivative₂ S.toLG (S.Y i) a z * _
          rw [h2, e_j1]; rfl)
      simp only [this, ← mul_assoc, ← Finset.sum_mul, h, zero_mul]
    simp only [e2, integral_zero]
  have hz := (denseRange_jH (hSig g)).induction_on (p := fun u => ⟪u, dW S g a v P⟫_ℂ = 0) (dW S g a v P)
    (isClosed_eq (by fun_prop) continuous_const) key
  exact inner_self_eq_zero.1 hz
end W
end SmoothParametricIntegrals
namespace SmoothRepresentativeWeakClosed
theorem weakCl_holds : WeakCl := by
  intro hE hCa G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hLG δ _ _ _ w g s₀ M i I hw hSmt hH L c k v hc hk hB hd hv a ca ha
  exact SmoothParametricIntegrals.weak_core S g hc.2 hd hv ha ca
end SmoothRepresentativeWeakClosed
namespace SmoothParametricIntegrals
end SmoothParametricIntegrals
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothParametricIntegrals
section R1
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)
def IsRep (X : g.π.E) (F : g.H → ℂ) : Prop := ∃ φ : C2S g.Γ g.μ g.D g.𝒩, jH (hSig g) φ = X ∧ φ.1 = F
variable {g}
theorem IsRep.uniq {X : g.π.E} {F F' : g.H → ℂ} (h : IsRep g X F) (h' : IsRep g X F') : F = F' := by
  obtain ⟨φ, e, rfl⟩ := h
  obtain ⟨φ', e', rfl⟩ := h'
  exact congrArg Subtype.val (hilbertEmbedding_injective (hSig g) g.hD (e.trans e'.symm))
theorem IsRep.sum {I : Type} (s : Finset I) (c : I → ℂ) {X : I → g.π.E} {F : I → g.H → ℂ}
    (h : ∀ i ∈ s, IsRep g (X i) (F i)) : IsRep g (∑ i ∈ s, c i • X i) (fun y => ∑ i ∈ s, c i * F i y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, map_zero _, by funext y; simp⟩
  | insert i s hi ih =>
    obtain ⟨φ, e, r0⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨φ', e', r⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨c i • φ + φ', ?_, ?_⟩
    · rw [map_add, map_smul, e, e', Finset.sum_insert hi]
    · funext y
      rw [Finset.sum_insert hi, ← r0, show (∑ x ∈ s, c x * F x y) = φ'.1 y from (congrFun r y).symm]; rfl
theorem IsRep.rt {X : g.π.E} {F : g.H → ℂ} (h : IsRep g X F) (j : g.H) : IsRep g (g.π.ρ j X) fun y => F (y * j) := by
  obtain ⟨φ, rfl, rfl⟩ := h
  exact ⟨EisensteinContinuation.N.rtL (hSig g) j φ, (EisensteinContinuation.N.π0_j (hSig g) g.hD _ _).symm, rfl⟩
variable (g)
structure Cut (J : Subgroup Gf) (f : Gf → ℂ) : Prop where
  cutoffProperty : IsLocallyConstantCompactSupport₂ f
  one : ∫ k, f k ∂g.μf = 1
  sup : ∀ k, f k ≠ 0 → k ∈ J
theorem exists_cut {J : Subgroup Gf} (Jo : IsOpen (J : Set Gf)) (Jc : IsCompact (J : Set Gf)) : ∃ f, Cut g J f := by
  have := g.hf
  have Jcl : IsClosed (J : Set Gf) := J.isClosed_of_isOpen Jo
  have p : 0 < g.μf (J : Set Gf) := Jo.measure_pos _ ⟨1, J.one_mem⟩
  have q : g.μf (J : Set Gf) ≠ ⊤ := Jc.measure_lt_top.ne
  refine ⟨(J : Set Gf).indicator fun _ => (((g.μf (J : Set Gf)).toReal)⁻¹ : ℂ), ⟨?_, ?_⟩, ?_, fun k hk => ?_⟩
  · refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
    by_cases hx : x ∈ (J : Set Gf)
    · exact ⟨_, Jo, hx, fun y hy => by simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy]⟩
    · exact ⟨_, Jcl.isOpen_compl, hx, fun y hy => by simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]⟩
  · exact HasCompactSupport.intro Jc fun x hx => Set.indicator_of_notMem hx _
  · rw [integral_indicator Jc.measurableSet, setIntegral_const]
    have : (g.μf (J : Set Gf)).toReal ≠ 0 := (ENNReal.toReal_pos p.ne' q).ne'
    have t' : (((g.μf (J : Set Gf)).toReal : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this
    simp only [Measure.real, Complex.real_smul]
    exact mul_inv_cancel₀ t'
  · by_contra h
    exact hk (Set.indicator_of_notMem h _)
theorem continuous_tensor_testFunction {a : G → ℂ} {f : Gf → ℂ} (ha : Continuous a) (hf : Continuous f) : Continuous (g.tensorTestFunction₂ a f) :=
  (ha.comp (continuous_fst.comp g.e.continuous)).mul (hf.comp (continuous_snd.comp g.e.continuous))
theorem hasCompactSupport_ten {a : G → ℂ} {f : Gf → ℂ} (ca : HasCompactSupport a) (cf : HasCompactSupport f) :
    HasCompactSupport (g.tensorTestFunction₂ a f) :=
  HasCompactSupport.intro ((ca.isCompact.prod cf.isCompact).image g.e.symm.continuous) fun x hx => by
    by_contra h
    have h' : a (g.e x).1 * f (g.e x).2 ≠ 0 := h
    exact hx ⟨g.e x, ⟨subset_tsupport _ (left_ne_zero_of_mul h'), subset_tsupport _ (right_ne_zero_of_mul h')⟩,
      g.e.symm_apply_apply x⟩
def ConvolutionEval (a : G → ℂ) (f : Gf → ℂ) (y : g.H) : g.π.E →L[ℂ] ℂ :=
  if h : Continuous (g.tensorTestFunction₂ a f) ∧ HasCompactSupport (g.tensorTestFunction₂ a f) then ev (hSig g) h.1 h.2 y else 0
theorem convolutionEval_eq_ev {a : G → ℂ} {f : Gf → ℂ} (hα : Continuous (g.tensorTestFunction₂ a f)) (hs : HasCompactSupport (g.tensorTestFunction₂ a f)) (y : g.H) :
    ConvolutionEval g a f y = ev (hSig g) hα hs y := dif_pos ⟨hα, hs⟩
theorem split_int {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {a : G → ℂ} {f : Gf → ℂ}
    (ha : Continuous a) (ca : HasCompactSupport a) (hf : Continuous f) (cf : HasCompactSupport f)
    (h1 : ∫ k, f k ∂g.μf = 1) {B : g.H → V} {C : G → V} (hC : Continuous C)
    (e : ∀ z k, f k ≠ 0 → B (g.e.symm (z, k)) = C z) : ∫ x, g.tensorTestFunction₂ a f x • B x ∂g.μ = ∫ z, a z • C z ∂g.μG := by
  have := g.hG
  have := g.hf
  set Fn : G × Gf → V := fun p => f p.2 • (a p.1 • C p.1) with hFn
  have e1 : ∀ x, g.tensorTestFunction₂ a f x • B x = Fn (g.e x) := fun x => by
    by_cases h : f (g.e x).2 = 0
    · simp [Glob.tensorTestFunction₂, Fn, h]
    · have h2 := e (g.e x).1 (g.e x).2 h
      rw [Prod.mk.eta, g.e.symm_apply_apply] at h2
      simp only [Fn, Glob.tensorTestFunction₂, h2, smul_smul, mul_comm]
  have hFc : Continuous Fn := (hf.comp continuous_snd).smul ((ha.comp continuous_fst).smul (hC.comp continuous_fst))
  have hFs : HasCompactSupport Fn := HasCompactSupport.intro (ca.isCompact.prod cf.isCompact) fun p hp => by
    by_contra h
    have h' : f p.2 ≠ 0 ∧ a p.1 ≠ 0 := by
      constructor
      · intro z; exact h (by simp [Fn, z])
      · intro z; exact h (by simp [Fn, z])
    exact hp ⟨subset_tsupport _ h'.2, subset_tsupport _ h'.1⟩
  have hFi : Integrable Fn (g.μG.prod g.μf) := hFc.integrable_of_hasCompactSupport hFs
  calc ∫ x, g.tensorTestFunction₂ a f x • B x ∂g.μ = ∫ x, Fn (g.e x) ∂g.μ := by simp only [e1]
    _ = ∫ p, Fn p ∂(g.μ.map g.e) := (g.e.toHomeomorph.measurableEmbedding.integral_map Fn).symm
    _ = ∫ p, Fn p ∂(g.μG.prod g.μf) := by rw [g.prod]
    _ = ∫ z, ∫ k, Fn (z, k) ∂g.μf ∂g.μG := integral_prod _ hFi
    _ = _ := by simp only [Fn, integral_smul_const, h1, one_smul]
theorem e_symm (z : G) (k : Gf) : g.e.symm (z, k) = g.j1 z * g.j2 k := by
  apply g.e.injective
  rw [g.e.apply_symm_apply, map_mul]
  show (z, k) = g.e (g.e.symm (z, 1)) * g.e (g.e.symm (1, k))
  rw [g.e.apply_symm_apply, g.e.apply_symm_apply]
  simp
theorem isRep_integratedOperator_convolutionEval {a : G → ℂ} {f : Gf → ℂ} {J : Subgroup Gf} (ha : Continuous a) (ca : HasCompactSupport a) (hf : Cut g J f)
    {w : g.π.E} (hw : ∀ k ∈ J, g.π.ρ (g.j2 k) w = w) : IsRep g (opI g a w) fun y => ConvolutionEval g a f y w := by
  have hα := continuous_tensor_testFunction g ha hf.cutoffProperty.1.continuous
  have hs := hasCompactSupport_ten g ca hf.cutoffProperty.2
  obtain ⟨m, e⟩ := ev_mem (hSig g) g.hD g.disc hα hs w
  refine ⟨⟨_, m⟩, e.trans ?_, by funext y; rw [convolutionEval_eq_ev g hα hs]⟩
  refine split_int g ha ca hf.cutoffProperty.1.continuous hf.cutoffProperty.2 hf.one (g.π1.cont w) fun z k hk => ?_
  show g.π.ρ (g.e.symm (z, k)) w = g.π.ρ (g.j1 z) w
  rw [e_symm, g.π.mul, hw k (hf.sup k hk)]
theorem convolutionEval_jH_eq_integral {a : G → ℂ} {f : Gf → ℂ} (hα : Continuous (g.tensorTestFunction₂ a f)) (hs : HasCompactSupport (g.tensorTestFunction₂ a f)) (y : g.H)
    (φ : C2S g.Γ g.μ g.D g.𝒩) : ConvolutionEval g a f y (jH (hSig g) φ) = ∫ x, g.tensorTestFunction₂ a f x * φ.1 (y * x) ∂g.μ := by
  rw [convolutionEval_eq_ev g hα hs]
  exact ev_j (hSig g) g.hD g.disc hα hs y φ
end R1
end SmoothParametricIntegrals
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothParametricIntegrals
section R2
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (g : Glob G Gf)
theorem L1_bd {Q : Set g.H} (hQ : IsCompact Q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : C2S g.Γ g.μ g.D g.𝒩,
    ∫ x in Q, ‖φ.1 x‖ ∂g.μ ≤ C * ‖jH (hSig g) φ‖ := by
  obtain ⟨f, f1, -, f2, f3⟩ := exists_continuous_one_zero_of_isCompact hQ isClosed_empty (Set.disjoint_empty _)
  have fc : Continuous fun y => (f y : ℂ) := Complex.continuous_ofReal.comp f.continuous
  obtain ⟨C, C0, hC⟩ := conv_pt (hSig0 g) g.hD g.disc fc (f2.comp_left (g := Complex.ofReal) rfl)
    (isCompact_singleton (x := (1 : g.H)))
  refine ⟨C, C0, fun φ => ?_⟩
  have h := hC (absCuspForm g φ) 1 rfl
  have i : Integrable (fun y => f y * ‖φ.1 y‖) g.μ :=
    (f.continuous.mul φ.2.1.norm).integrable_of_hasCompactSupport f2.mul_right
  rw [norm_absCuspForm, show WhittakerL2Bounds.conv g.μ id (fun y => (f y : ℂ)) (absCuspForm g φ).1 1 = (∫ y, f y * ‖φ.1 y‖ ∂g.μ : ℝ) by
    rw [← integral_complex_ofReal]; simp [WhittakerL2Bounds.conv, absCuspForm], Complex.norm_real] at h
  refine le_trans ?_ ((le_abs_self _).trans h)
  have e : ∫ x in Q, ‖φ.1 x‖ ∂g.μ = ∫ x in Q, f x * ‖φ.1 x‖ ∂g.μ :=
    setIntegral_congr_fun hQ.measurableSet fun x hx => by simp [f1 hx]
  rw [e]
  exact setIntegral_le_integral i (.of_forall fun x => mul_nonneg (f3 x).1 (norm_nonneg _))
variable {Q : Set g.H}
theorem memLp_one_restrict_of_isCompact (hQ : IsCompact Q) (φ : C2S g.Γ g.μ g.D g.𝒩) : MemLp φ.1 1 (g.μ.restrict Q) :=
  memLp_one_iff_integrable.2 (φ.2.1.continuousOn.integrableOn_compact hQ)
def restrictToL1Compact (hQ : IsCompact Q) : C2S g.Γ g.μ g.D g.𝒩 →ₗ[ℂ] Lp ℂ 1 (g.μ.restrict Q) where
  toFun φ := (memLp_one_restrict_of_isCompact g hQ φ).toLp _
  map_add' φ ψ := MemLp.toLp_add _ _
  map_smul' c φ := MemLp.toLp_const_smul _ _
theorem restrictToL1Compact_ae_eq (hQ : IsCompact Q) (φ : C2S g.Γ g.μ g.D g.𝒩) : (restrictToL1Compact g hQ φ : g.H → ℂ) =ᵐ[g.μ.restrict Q] φ.1 :=
  MemLp.coeFn_toLp (memLp_one_restrict_of_isCompact g hQ φ)
theorem norm_restrictToL1Compact (hQ : IsCompact Q) (φ : C2S g.Γ g.μ g.D g.𝒩) : ‖restrictToL1Compact g hQ φ‖ = ∫ x in Q, ‖φ.1 x‖ ∂g.μ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae (by filter_upwards [restrictToL1Compact_ae_eq g hQ φ] with x hx; rw [hx])
def resE (hQ : IsCompact Q) : g.π.E →L[ℂ] Lp ℂ 1 (g.μ.restrict Q) := (restrictToL1Compact g hQ).extendOfNorm (jH (hSig g))
theorem resE_j (hQ : IsCompact Q) (φ : C2S g.Γ g.μ g.D g.𝒩) : resE g hQ (jH (hSig g) φ) = restrictToL1Compact g hQ φ := by
  obtain ⟨C, -, hC⟩ := L1_bd g hQ
  exact LinearMap.extendOfNorm_eq (denseRange_jH (hSig g)) ⟨C, fun φ => by rw [norm_restrictToL1Compact]; exact hC φ⟩ φ
theorem pair_int (hQ : IsCompact Q) {b : g.H → ℂ} (hb : Continuous b) (W : Lp ℂ 1 (g.μ.restrict Q)) :
    Integrable (fun h => b h * W h) (g.μ.restrict Q) := by
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn hb.continuousOn
  refine ((L1.integrable_coeFn W).norm.const_mul M).mono' (hb.aestronglyMeasurable.mul (Lp.aestronglyMeasurable W)) ?_
  refine (ae_restrict_iff' hQ.measurableSet).2 (.of_forall fun h hh => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM h hh) (norm_nonneg _)
theorem pair_cont (hQ : IsCompact Q) {b : g.H → ℂ} (hb : Continuous b) :
    Continuous fun W : Lp ℂ 1 (g.μ.restrict Q) => ∫ h in Q, b h * W h ∂g.μ := by
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn hb.continuousOn
  refine (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun W W' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (pair_int g hQ hb W) (pair_int g hQ hb W')]
  have e : ∫ h in Q, (b h * W h - b h * W' h) ∂g.μ = ∫ h in Q, b h * (W - W' : Lp ℂ 1 (g.μ.restrict Q)) h ∂g.μ :=
    integral_congr_ae (by filter_upwards [Lp.coeFn_sub W W'] with h hh; rw [hh]; simp [mul_sub])
  rw [e, L1.norm_eq_integral_norm]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [Real.coe_toNNReal', ← integral_const_mul]
  refine integral_mono_ae (pair_int g hQ hb _).norm ((L1.integrable_coeFn _).norm.const_mul _)
    ((ae_restrict_iff' hQ.measurableSet).2 (.of_forall fun h hh => ?_))
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM h hh).trans (le_max_left _ _)) (norm_nonneg _)
theorem rep_int {C N : Set G} (hC : IsCompact C) (hN : IsCompact N) {f : Gf → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (y₂ : Gf) (w : g.π.E) :
    ∃ (Q : Set g.H) (c W : g.H → ℂ), IsCompact Q ∧ Continuous c ∧ HasCompactSupport c ∧ Measurable W ∧
      Integrable W (g.μ.restrict Q) ∧ ∀ a : G → ℂ, Continuous a → (∀ z, a z ≠ 0 → z ∈ C) → ∀ x ∈ N,
        ConvolutionEval g a f (g.e.symm (x, y₂)) w = ∫ h in Q, (c h * a (x⁻¹ * (g.e h).1)) * W h ∂g.μ := by
  have cP : Continuous fun x : G => g.e.symm (x, y₂) := g.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have k1 : IsCompact (g.e.symm '' (C ×ˢ tsupport f)) := (hC.prod hf.2.isCompact).image g.e.symm.continuous
  have k2 : IsCompact (((fun x : G => g.e.symm (x, y₂)) '' N) * (g.e.symm '' (C ×ˢ tsupport f))) :=
    (hN.image cP).mul k1
  obtain ⟨κ', f1, -, f2, f3⟩ := exists_continuous_one_zero_of_isCompact k2 isClosed_empty (Set.disjoint_empty _)
  have hQ : IsCompact (tsupport κ') := f2
  have cf := hf.1.continuous
  have cE2 : Continuous fun h : g.H => (g.e h).2 := continuous_snd.comp g.e.continuous
  have cE1 : Continuous fun h : g.H => (g.e h).1 := continuous_fst.comp g.e.continuous
  set c : g.H → ℂ := fun h => (κ' h : ℂ) * f (y₂⁻¹ * (g.e h).2) with hc
  have cc : Continuous c := (Complex.continuous_ofReal.comp κ'.continuous).mul (cf.comp (continuous_const.mul cE2))
  have cs : HasCompactSupport c := HasCompactSupport.intro f2 fun h hh => by
    simp [c, image_eq_zero_of_notMem_tsupport hh]
  refine ⟨_, c, resE g hQ w, hQ, cc, cs, (Lp.stronglyMeasurable _).measurable, L1.integrable_coeFn _, fun a ha hs x hx => ?_⟩
  have hα := continuous_tensor_testFunction g ha cf
  have hs' := hasCompactSupport_ten g (HasCompactSupport.intro hC fun z hz => by_contra fun h => hz (hs z h)) hf.2
  have hb : Continuous fun h => c h * a (x⁻¹ * (g.e h).1) := cc.mul (ha.comp (continuous_const.mul cE1))
  refine (denseRange_jH (hSig g)).induction_on (p := fun w => ConvolutionEval g a f (g.e.symm (x, y₂)) w =
    ∫ h in tsupport κ', (c h * a (x⁻¹ * (g.e h).1)) * (resE g hQ w) h ∂g.μ) w
    (isClosed_eq (by fun_prop) ((pair_cont g hQ hb).comp (resE g hQ).continuous)) fun φ => ?_
  rw [convolutionEval_jH_eq_integral g hα hs', resE_j]
  set P := g.e.symm (x, y₂) with hP
  have eP : ∀ h, g.e (P⁻¹ * h) = (x⁻¹ * (g.e h).1, y₂⁻¹ * (g.e h).2) := fun h => by
    rw [map_mul, map_inv, hP, g.e.apply_symm_apply]; rfl
  have key : ∀ h, g.tensorTestFunction₂ a f (P⁻¹ * h) * φ.1 h = (c h * a (x⁻¹ * (g.e h).1)) * φ.1 h := fun h => by
    by_cases z : g.tensorTestFunction₂ a f (P⁻¹ * h) = 0
    · have : c h * a (x⁻¹ * (g.e h).1) = 0 := by
        have z' := z
        simp only [Glob.tensorTestFunction₂, eP] at z'
        simp only [c]
        rw [mul_right_comm, mul_assoc, z', mul_zero]
      rw [z, this]
    · have m : h ∈ ((fun x : G => g.e.symm (x, y₂)) '' N) * (g.e.symm '' (C ×ˢ tsupport f)) := by
        refine ⟨P, ⟨x, hx, rfl⟩, P⁻¹ * h, ⟨g.e (P⁻¹ * h), ⟨?_, ?_⟩, g.e.symm_apply_apply _⟩, by simp⟩
        · exact hs _ (left_ne_zero_of_mul z)
        · exact subset_tsupport _ (right_ne_zero_of_mul z)
      have h1 : κ' h = 1 := f1 m
      simp only [Glob.tensorTestFunction₂, eP, c, h1]
      simp [mul_comm]
  have e1 : ∫ x, g.tensorTestFunction₂ a f x * φ.1 (P * x) ∂g.μ = ∫ h, g.tensorTestFunction₂ a f (P⁻¹ * h) * φ.1 h ∂g.μ := by
    rw [← integral_mul_left_eq_self (fun h => g.tensorTestFunction₂ a f (P⁻¹ * h) * φ.1 h) P]
    simp
  rw [e1]
  simp only [key]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport κ') fun h hh => by
    simp [c, image_eq_zero_of_notMem_tsupport hh]]
  exact integral_congr_ae (by filter_upwards [restrictToL1Compact_ae_eq g hQ φ] with h hh; rw [hh])
end R2
end SmoothParametricIntegrals
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothParametricIntegrals
section R3
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)
theorem convolutionEval_eventually_eq_and_rightDeriv {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) {f : Gf → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (y₂ : Gf) (w : g.π.E)
    (x0 : G) : ∃ I : G → ℂ, IsLocallySmoothRestriction S.toLG I ∧ (∀ᶠ x in 𝓝 x0, ConvolutionEval g a f (g.e.symm (x, y₂)) w = I x) ∧
      ∀ Z, rightLieDerivative₂ S.toLG Z I x0 = -ConvolutionEval g (dL S.toLG Z a) f (g.e.symm (x0, y₂)) w := by
  obtain ⟨N, cN, hN⟩ := exists_compact_mem_nhds x0
  obtain ⟨Q, c, W, hQ, cc, cs, mW, iW, rep⟩ := rep_int g ca.isCompact cN hf y₂ w
  have hφ : IsLocallySmoothRestriction S.toLG fun u => a u⁻¹ := ha.inv
  have hp : Continuous fun h : g.H => (g.e h).1⁻¹ := (continuous_fst.comp g.e.continuous).inv
  have Gd := good_all (ν := g.μ.restrict Q) hφ cc cs hp mW iW
  refine ⟨_, Gd.sm, ?_, fun Z => ?_⟩
  · filter_upwards [hN] with x hx
    rw [rep a ha.cont (fun z hz => subset_tsupport _ hz) x hx]
    simp [intW, mul_inv_rev]
  · rw [Gd.dr, rep (dL S.toLG Z a) (ha.dL Z).cont (fun z hz => by
      by_contra h
      exact hz (dL_eq_zero_of_eventually_eq_zero (notMem_tsupport_iff_eventuallyEq.1 h) Z)) x0 (mem_of_mem_nhds hN), rightDerivParametricIntegral, ← integral_neg]
    refine integral_congr_ae (.of_forall fun h => ?_)
    have e : rightLieDerivative₂ S.toLG Z (fun x => (fun u => a u⁻¹) ((g.e h).1⁻¹ * x)) x0 = -dL S.toLG Z a (x0⁻¹ * (g.e h).1) := by
      rw [← dR_mul_left Z _ x0 (φ := fun u => a u⁻¹), dR_comp_inv]
      simp
    simp only [e]
    ring
theorem smooth_convolutionEval {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) {f : Gf → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (y₂ : Gf) (w : g.π.E) :
    IsLocallySmoothRestriction S.toLG fun x => ConvolutionEval g a f (g.e.symm (x, y₂)) w := fun x0 => by
  obtain ⟨I, h1, h2, -⟩ := convolutionEval_eventually_eq_and_rightDeriv S g ha ca hf y₂ w x0
  obtain ⟨F, a1, a2⟩ := h1 x0
  exact ⟨F, a1, by filter_upwards [h2, a2] with x b c using b.trans c⟩
theorem dR_convolutionEval_eq_neg {a : G → ℂ} (ha : IsLocallySmoothRestriction S.toLG a) (ca : HasCompactSupport a) {f : Gf → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (y₂ : Gf) (w : g.π.E)
    (Z) (x0 : G) : rightLieDerivative₂ S.toLG Z (fun x => ConvolutionEval g a f (g.e.symm (x, y₂)) w) x0 =
      -ConvolutionEval g (dL S.toLG Z a) f (g.e.symm (x0, y₂)) w := by
  obtain ⟨I, h1, h2, h3⟩ := convolutionEval_eventually_eq_and_rightDeriv S g ha ca hf y₂ w x0
  rw [← h3]
  have c : ContinuousAt (fun t => x0 * S.toLG.ex Z t) 0 := (continuous_const.mul (S.toLG.ex_cont Z)).continuousAt
  have c' : Tendsto (fun t => x0 * S.toLG.ex Z t) (𝓝 0) (𝓝 x0) := by simpa [S.toLG.ex_zero] using c.tendsto
  exact EventuallyEq.deriv_eq (c'.eventually h2)
end R3
end SmoothParametricIntegrals
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothParametricIntegrals
section R4
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)
theorem translate_integratedOperator {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) (k : G) (w : g.π.E) :
    g.π1.ρ k (opI g a w) = opI g (fun z => a (k⁻¹ * z)) w := by
  have := g.hG
  unfold opI
  rw [← integral_mul_left_eq_self (fun z => a (k⁻¹ * z) • g.π1.ρ z w) k]
  refine ((g.π1.ρ k).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (integrable_smul_translate g ha ca w)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun z => ?_)
  show g.π1.ρ k (a z • g.π1.ρ z w) = a (k⁻¹ * (k * z)) • g.π1.ρ (k * z) w
  rw [inv_mul_cancel_left, g.π1.mul]
  exact map_smul _ _ _
theorem j_comm (t : Gf) (z : G) : g.j2 t * g.j1 z = g.j1 z * g.j2 t := by
  apply g.e.injective
  rw [map_mul, map_mul]
  show g.e (g.e.symm (1, t)) * g.e (g.e.symm (z, 1)) = g.e (g.e.symm (z, 1)) * g.e (g.e.symm (1, t))
  simp only [g.e.apply_symm_apply, Prod.mk_mul_mk, one_mul, mul_one]
theorem finite_translate_integratedOperator_comm {a : G → ℂ} (ha : Continuous a) (ca : HasCompactSupport a) (t : Gf) (w : g.π.E) :
    g.π.ρ (g.j2 t) (opI g a w) = opI g a (g.π.ρ (g.j2 t) w) := by
  unfold opI
  refine ((g.π.ρ (g.j2 t)).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (integrable_smul_translate g ha ca w)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun z => ?_)
  show g.π.ρ (g.j2 t) (a z • g.π.ρ (g.j1 z) w) = a z • g.π.ρ (g.j1 z) (g.π.ρ (g.j2 t) w)
  rw [map_smul, ← g.π.mul, ← g.π.mul, j_comm]
theorem integratedOperator_smul (a : G → ℂ) (s : ℂ) (w : g.π.E) : opI g a (s • w) = s • opI g a w := by
  unfold opI
  rw [← integral_smul]
  exact integral_congr_ae (.of_forall fun z => by simp only [map_smul, smul_comm (a z) s])
theorem sum_smul_integratedOperator {I : Type} (s : Finset I) (c : I → ℂ) {b : I → G → ℂ} (hb : ∀ i, Continuous (b i))
    (cb : ∀ i, HasCompactSupport (b i)) (w : g.π.E) :
    ∑ i ∈ s, c i • opI g (b i) w = opI g (fun z => ∑ i ∈ s, c i * b i z) w := by
  unfold opI
  simp only [← integral_smul]
  have ii : ∀ i, Integrable (fun z => c i • (b i z • g.π1.ρ z w)) g.μG := fun i => (integrable_smul_translate g (hb i) (cb i) w).smul (c i)
  rw [← integral_finsetSum _ fun i _ => ii i]
  exact integral_congr_ae (.of_forall fun z => by simp only [Finset.sum_smul, mul_smul])
theorem convolutionEval_toL2_eq_integral {a : G → ℂ} {f : Gf → ℂ} {J : Subgroup Gf} (ha : Continuous a) (ca : HasCompactSupport a) (hf : Cut g J f)
    (φ : C2S g.Γ g.μ g.D g.𝒩) (hφ : ∀ k ∈ J, ∀ y, φ.1 (y * g.j2 k) = φ.1 y) (y : g.H) :
    ConvolutionEval g a f y (jH (hSig g) φ) = ∫ z, a z * φ.1 (y * g.j1 z) ∂g.μG := by
  rw [convolutionEval_jH_eq_integral g (continuous_tensor_testFunction g ha hf.cutoffProperty.1.continuous) (hasCompactSupport_ten g ca hf.cutoffProperty.2)]
  simpa only [smul_eq_mul] using split_int g ha ca hf.cutoffProperty.1.continuous hf.cutoffProperty.2 hf.one (B := fun h => φ.1 (y * h))
    (C := fun z => φ.1 (y * g.j1 z)) (φ.2.1.comp (continuous_const.mul (j1_cont g))) fun z k hk => by
      rw [e_symm, ← mul_assoc, hφ k (hf.sup k hk)]
def aEnt (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (P R : Finset ι) : G → ℂ := fun z => (Φ z P R : ℂ)
variable {S} {μ : Measure G} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}
theorem aC_re (h : EulerPoincareKernel S μ Φ) (P R : Finset ι) : IsLocallySmoothRestriction S.toLG fun z => Φ z P R := h.sm P R
theorem smooth_eulerPoincareKernel_entry (h : EulerPoincareKernel S μ Φ) (P R : Finset ι) : IsLocallySmoothRestriction S.toLG (aEnt Φ P R) :=
  (aC_re h P R).comp (f := fun r : ℝ => (r : ℂ)) Complex.ofRealCLM.contDiff
theorem aC_cs (h : EulerPoincareKernel S μ Φ) (P R : Finset ι) : HasCompactSupport (aEnt Φ P R) :=
  (h.cs P R).comp_left (g := Complex.ofReal) rfl
theorem leftDeriv_eulerPoincareKernel_entry (h : EulerPoincareKernel S μ Φ) (P R : Finset ι) (Z) (z : G) :
    dL S.toLG Z (aEnt Φ P R) z = ((deriv (fun t => Φ (S.ex Z t * z) P R) 0 : ℝ) : ℂ) := by
  have := ((aC_re h P R).hL Z z).ofReal_comp
  exact this.deriv
theorem rightDeriv_eulerPoincareKernel_entry (h : EulerPoincareKernel S μ Φ) (P R : Finset ι) (Z) (z : G) :
    rightLieDerivative₂ S.toLG Z (aEnt Φ P R) z = ((deriv (fun t => Φ (z * S.ex Z t) P R) 0 : ℝ) : ℂ) := by
  have := ((aC_re h P R).hR Z z).ofReal_comp
  exact this.deriv
theorem eps_c (i : ι) (P Q : Finset ι) : eps ℂ i P Q = ((eps ℝ i P Q : ℝ) : ℂ) := by
  have := eps_map Complex.ofRealHom i
  rw [← this]; rfl
theorem chain_c (h : EulerPoincareKernel S μ Φ) (P R : Finset ι) (z : G) :
    ∑ i, ∑ Q, eps ℂ i P Q * dL S.toLG (S.Y i) (aEnt Φ Q R) z = ∑ T, ∑ i, eps ℂ i T R * frameRightDeriv S i (aEnt Φ P T) z := by
  have c := congrArg (fun M : Matrix (Finset ι) (Finset ι) ℝ => ((M P R : ℝ) : ℂ)) (h.chain z)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply] at c
  push_cast at c
  simp only [leftDeriv_eulerPoincareKernel_entry h, eps_c]
  refine c.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show frameRightDeriv S i (aEnt Φ P T) z = rightLieDerivative₂ S.toLG (S.Y i) (aEnt Φ P T) z from rfl, rightDeriv_eulerPoincareKernel_entry h, mul_comm]
end R4
section dec
variable {X : Type} {m : ℕ} (b : Fin m → X → ℝ)
def HasExponentialDecayAlong (F : X → ℝ) : Prop := ∃ B ε : ℝ, 0 < ε ∧ ∀ y, F y ≤ B ∧ ∀ j, F y ≤ B * Real.exp (-ε * b j y)
variable {b}
theorem HasExponentialDecayAlong.mono {F : X → ℝ} (h0 : ∀ y, 0 ≤ F y) {B ε ε' : ℝ} (hε : 0 < ε') (le : ε' ≤ ε)
    (h : ∀ y, F y ≤ B ∧ ∀ j, F y ≤ B * Real.exp (-ε * b j y)) (y : X) (j) : F y ≤ B * Real.exp (-ε' * b j y) := by
  have B0 : 0 ≤ B := (h0 y).trans (h y).1
  by_cases s : 0 ≤ b j y
  · refine ((h y).2 j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) B0)
    nlinarith
  · refine (h y).1.trans (le_mul_of_one_le_right B0 (Real.one_le_exp ?_))
    push Not at s
    nlinarith
theorem HasExponentialDecayAlong.add {F F' : X → ℝ} (h0 : ∀ y, 0 ≤ F y) (h0' : ∀ y, 0 ≤ F' y) (h : HasExponentialDecayAlong b F) (h' : HasExponentialDecayAlong b F') :
    HasExponentialDecayAlong b fun y => F y + F' y := by
  obtain ⟨B, ε, e, hB⟩ := h
  obtain ⟨B', ε', e', hB'⟩ := h'
  refine ⟨B + B', min ε ε', lt_min e e', fun y => ⟨add_le_add (hB y).1 (hB' y).1, fun j => ?_⟩⟩
  rw [add_mul]
  exact add_le_add (HasExponentialDecayAlong.mono h0 (lt_min e e') (min_le_left _ _) hB y j) (HasExponentialDecayAlong.mono h0' (lt_min e e') (min_le_right _ _) hB' y j)
theorem HasExponentialDecayAlong.sum {I : Type} (s : Finset I) {F : I → X → ℝ} (h0 : ∀ i y, 0 ≤ F i y) (h : ∀ i, HasExponentialDecayAlong b (F i)) :
    HasExponentialDecayAlong b fun y => ∑ i ∈ s, F i y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, one_pos, fun y => by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact HasExponentialDecayAlong.add (h0 i) (fun y => Finset.sum_nonneg fun j _ => h0 j y) (h i) ih
end dec
end SmoothParametricIntegrals
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothParametricIntegrals
section R5
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} (g : Glob G Gf)
  (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (f : Gf → ℂ) (u : Finset ι → g.π.E)
def OperatorVector (P : Finset ι) : g.π.E := ∑ R, opI g (aEnt Φ P R) (u R)
def ContinuousRepresentativeFn (y : g.H) (P : Finset ι) : ℂ := ∑ R, ConvolutionEval g (aEnt Φ P R) f y (u R)
def ContinuousRepresentativeForm : Frm G Gf ι := fun p P => ContinuousRepresentativeFn g Φ f u (g.e.symm p) P
variable {g Φ f u} {J : Subgroup Gf} (hΦ : EulerPoincareKernel S g.μG Φ)
include hΦ
theorem isRep_operatorVector (hf : Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R) (P : Finset ι) :
    IsRep g (OperatorVector g Φ u P) fun y => ContinuousRepresentativeFn g Φ f u y P := by
  have := IsRep.sum (g := g) Finset.univ (fun _ => (1 : ℂ)) (X := fun R => opI g (aEnt Φ P R) (u R))
    (F := fun R y => ConvolutionEval g (aEnt Φ P R) f y (u R)) fun R _ => isRep_integratedOperator_convolutionEval g (smooth_eulerPoincareKernel_entry hΦ P R).cont (aC_cs hΦ P R) hf (hu R)
  have h2 : IsRep g (∑ R, opI g (aEnt Φ P R) (u R)) fun y => ∑ R, ConvolutionEval g (aEnt Φ P R) f y (u R) := by
    simpa only [one_smul, one_mul] using this
  exact h2
theorem operatorVector_compact_equivariant {k : G} (hk : k ∈ S.K) (P : Finset ι) :
    ∑ Q, (complexify₂ (Lam (S.adp k)) P Q) • g.π1.ρ k (OperatorVector g Φ u Q) = OperatorVector g Φ u P := by
  have e : ∀ Q, g.π1.ρ k (OperatorVector g Φ u Q) = ∑ R, opI g (fun z => aEnt Φ Q R (k⁻¹ * z)) (u R) := fun Q => by
    rw [OperatorVector, map_sum]
    exact Finset.sum_congr rfl fun R _ => translate_integratedOperator g (smooth_eulerPoincareKernel_entry hΦ Q R).cont (aC_cs hΦ Q R) k _
  simp only [e, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [sum_smul_integratedOperator g Finset.univ _ (b := fun Q z => aEnt Φ Q R (k⁻¹ * z))
    (fun Q => (smooth_eulerPoincareKernel_entry hΦ Q R).cont.comp (continuous_const.mul continuous_id))
    (fun Q => (aC_cs hΦ Q R).comp_homeomorph (Homeomorph.mulLeft k⁻¹))]
  congr 1
  funext z
  have h := hΦ.eqL k hk (k⁻¹ * z)
  rw [mul_inv_cancel_left] at h
  have e2 := congrArg (fun M : Matrix (Finset ι) (Finset ι) ℝ => ((M P R : ℝ) : ℂ)) h
  simp only [Matrix.mul_apply] at e2
  push_cast at e2
  exact e2.symm
theorem operatorVector_eigen_of_eigen {t : Gf} {s : ℂ} (h : ∀ P, g.π.ρ (g.j2 t) (u P) = s • u P) (P : Finset ι) :
    g.π.ρ (g.j2 t) (OperatorVector g Φ u P) = s • OperatorVector g Φ u P := by
  rw [OperatorVector, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [finite_translate_integratedOperator_comm g (smooth_eulerPoincareKernel_entry hΦ P R).cont (aC_cs hΦ P R), h, integratedOperator_smul]
omit hΦ in
theorem IsRep.smul' {X : g.π.E} {F : g.H → ℂ} (h : IsRep g X F) (s : ℂ) : IsRep g (s • X) fun y => s * F y := by
  obtain ⟨φ, rfl, rfl⟩ := h
  exact ⟨s • φ, map_smul _ _ _, rfl⟩
omit hΦ in
theorem symm_j1 (x : G × Gf) (k : G) : g.e.symm (x.1 * k, x.2) = g.e.symm x * g.j1 k := by
  apply g.e.injective
  rw [g.e.apply_symm_apply, e_j1, g.e.apply_symm_apply]
omit hΦ in
theorem symm_j2 (x : G × Gf) (t : Gf) : g.e.symm (x.1, x.2 * t) = g.e.symm x * g.j2 t := by
  apply g.e.injective
  rw [g.e.apply_symm_apply, map_mul, g.e.apply_symm_apply]
  show _ = x * g.e (g.e.symm (1, t))
  rw [g.e.apply_symm_apply]
  exact Prod.ext (mul_one _).symm rfl
theorem continuousRepresentativeForm_compact_equivariant (hf : Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R) {k : G} (hk : k ∈ S.K) (x : G × Gf) :
    complexify₂ (Lam (S.adp k)) *ᵥ ContinuousRepresentativeForm g Φ f u (x.1 * k, x.2) = ContinuousRepresentativeForm g Φ f u x := by
  funext P
  have r1 := IsRep.sum (g := g) Finset.univ (fun Q => complexify₂ (Lam (S.adp k)) P Q) (X := fun Q => g.π1.ρ k (OperatorVector g Φ u Q))
    (F := fun Q y => ContinuousRepresentativeFn g Φ f u (y * g.j1 k) Q) fun Q _ => (isRep_operatorVector hΦ hf hu Q).rt (g.j1 k)
  rw [operatorVector_compact_equivariant hΦ hk] at r1
  have := congrFun (r1.uniq (isRep_operatorVector hΦ hf hu P)) (g.e.symm x)
  simp only [ContinuousRepresentativeForm, Matrix.mulVec, dotProduct, symm_j1]
  exact this
theorem continuousRepresentativeForm_lattice_invariant (hf : Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R) {γ : G × Gf} (hγ : γ ∈ latticeImage g) (x : G × Gf) :
    ContinuousRepresentativeForm g Φ f u (γ * x) = ContinuousRepresentativeForm g Φ f u x := by
  obtain ⟨γ₀, h, rfl⟩ := hγ
  funext P
  obtain ⟨φ, -, r⟩ := isRep_operatorVector hΦ hf hu P
  have e : g.e.symm (g.e γ₀ * x) = γ₀ * g.e.symm x := by
    apply g.e.injective
    rw [g.e.apply_symm_apply, map_mul, g.e.apply_symm_apply]
  show ContinuousRepresentativeFn g Φ f u (g.e.symm (g.e γ₀ * x)) P = _
  rw [e]
  have := φ.2.2.1 γ₀ h (g.e.symm x)
  rw [r] at this
  exact this
theorem continuousRepresentativeForm_mul_right_eq_smul (hf : Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R) {t : Gf} {s : ℂ}
    (h : ∀ P, g.π.ρ (g.j2 t) (u P) = s • u P) (x : G × Gf) :
    ContinuousRepresentativeForm g Φ f u (x.1, x.2 * t) = s • ContinuousRepresentativeForm g Φ f u x := by
  funext P
  have r1 := (isRep_operatorVector hΦ hf hu P).rt (g.j2 t)
  rw [operatorVector_eigen_of_eigen hΦ h] at r1
  have := congrFun (r1.uniq ((isRep_operatorVector hΦ hf hu P).smul' s)) (g.e.symm x)
  simp only [ContinuousRepresentativeForm, symm_j2]
  exact this
theorem isSmoothForm_continuousRepresentativeForm (hf : IsLocallyConstantCompactSupport₂ f) : IsSmoothForm₂ S (ContinuousRepresentativeForm g Φ f u) := fun y₂ =>
  IsLocallySmoothRestriction.pi fun P => IsLocallySmoothRestriction.sum _ fun R => smooth_convolutionEval S g (smooth_eulerPoincareKernel_entry hΦ P R) (aC_cs hΦ P R) hf y₂ (u R)
theorem hasDegree_continuousRepresentativeForm (hf : Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R) {k : ℕ} (h0 : ∀ P, P.card ≠ k → u P = 0) :
    HasDegree₂ k (ContinuousRepresentativeForm g Φ f u) := fun x P hP => by
  have z : OperatorVector g Φ u P = 0 := Finset.sum_eq_zero fun R _ => by
    by_cases e : P.card = R.card
    · rw [h0 R (e ▸ hP)]; simp [opI]
    · have : aEnt Φ P R = fun _ => 0 := by
        funext z; simp [aEnt, hΦ.deg z P R e]
      simp [this, opI]
  have r := isRep_operatorVector hΦ hf hu P
  rw [z] at r
  exact congrFun (r.uniq ⟨0, map_zero _, rfl⟩) (g.e.symm x)
theorem continuousRepresentativeForm_decays {Kf : Subgroup Gf} {m : ℕ} {C : Cusps S (latticeImage g) Kf m} (hDec : SmoothedCuspFormDecay g C) (hf : IsLocallyConstantCompactSupport₂ f) : C.Dec (ContinuousRepresentativeForm g Φ f u) := by
  have one : ∀ P R, HasExponentialDecayAlong (fun j y => C.b j (g.e y)) fun y => ‖ConvolutionEval g (aEnt Φ P R) f y (u R)‖ := fun P R => by
    obtain ⟨B, ε, e, h⟩ := hDec (aEnt Φ P R) f (aC_cs hΦ P R) (smooth_eulerPoincareKernel_entry hΦ P R) hf
    have hα := continuous_tensor_testFunction g (smooth_eulerPoincareKernel_entry hΦ P R).cont hf.1.continuous
    have hs := hasCompactSupport_ten g (aC_cs hΦ P R) hf.2
    refine ⟨B * ‖u R‖, ε, e, fun y => ⟨?_, fun j => ?_⟩⟩
    · refine (denseRange_jH (hSig g)).induction_on (p := fun w => ‖ConvolutionEval g (aEnt Φ P R) f y w‖ ≤ B * ‖w‖) (u R)
        (isClosed_le (by fun_prop) (by fun_prop)) fun φ => ?_
      rw [convolutionEval_jH_eq_integral g hα hs]
      exact (h φ y).1
    · refine (denseRange_jH (hSig g)).induction_on (p := fun w => ‖ConvolutionEval g (aEnt Φ P R) f y w‖ ≤
        B * ‖w‖ * Real.exp (-ε * C.b j (g.e y))) (u R) (isClosed_le (by fun_prop) (by fun_prop)) fun φ => ?_
      rw [convolutionEval_jH_eq_integral g hα hs]
      exact (h φ y).2 j
  obtain ⟨B, ε, e, h⟩ := HasExponentialDecayAlong.sum Finset.univ (F := fun P y => ∑ R, ‖ConvolutionEval g (aEnt Φ P R) f y (u R)‖)
    (fun P y => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (fun P => HasExponentialDecayAlong.sum Finset.univ (fun R y => norm_nonneg _) (one P))
  have le : ∀ x, ‖ContinuousRepresentativeForm g Φ f u x‖ ≤ ∑ P, ∑ R, ‖ConvolutionEval g (aEnt Φ P R) f (g.e.symm x) (u R)‖ := fun x => by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun P => ?_
    refine (norm_sum_le _ _).trans ?_
    exact Finset.single_le_sum (f := fun P => ∑ R, ‖ConvolutionEval g (aEnt Φ P R) f (g.e.symm x) (u R)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ P)
  refine ⟨B, ε, e, fun x => ⟨(le x).trans (h _).1, fun j => (le x).trans ?_⟩⟩
  have := (h (g.e.symm x)).2 j
  beta_reduce at this
  rwa [g.e.apply_symm_apply] at this
end R5
end SmoothParametricIntegrals
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate InnerProductSpace Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange EisensteinContinuation.N SymplecticTransfer LocallySymmetricDeRham.SmoothRepresentativeWeakClosed
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothParametricIntegrals
section R6
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}
  {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {f : Gf → ℂ} {u v : Finset ι → g.π.E} {J : Subgroup Gf} (hΦ : EulerPoincareKernel S g.μG Φ)
theorem dR_finset_sum {L : LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG G A} {I : Type} (s : Finset I) {F : I → G → ℂ} (h : ∀ i, IsLocallySmoothRestriction L (F i)) (Z) (x : G) :
    rightLieDerivative₂ L Z (fun x => ∑ i ∈ s, F i x) x = ∑ i ∈ s, rightLieDerivative₂ L Z (F i) x :=
  (HasDerivAt.fun_sum fun i _ => (h i).hR Z x).deriv
include hΦ
theorem rightDeriv_continuousRepresentativeForm (hf : IsLocallyConstantCompactSupport₂ f) (Z) (y₂ : Gf) (x0 : G) (Q : Finset ι) :
    rightLieDerivative₂ S.toLG Z (fun x => ContinuousRepresentativeForm g Φ f u (x, y₂) Q) x0 = -∑ R, ConvolutionEval g (dL S.toLG Z (aEnt Φ Q R)) f (g.e.symm (x0, y₂)) (u R) := by
  have : rightLieDerivative₂ S.toLG Z (fun x => ContinuousRepresentativeForm g Φ f u (x, y₂) Q) x0 =
      ∑ R, rightLieDerivative₂ S.toLG Z (fun x => ConvolutionEval g (aEnt Φ Q R) f (g.e.symm (x, y₂)) (u R)) x0 :=
    dR_finset_sum Finset.univ (fun R => smooth_convolutionEval S g (smooth_eulerPoincareKernel_entry hΦ Q R) (aC_cs hΦ Q R) hf y₂ (u R)) Z x0
  rw [this, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun R _ => dR_convolutionEval_eq_neg S g (smooth_eulerPoincareKernel_entry hΦ Q R) (aC_cs hΦ Q R) hf y₂ (u R) Z x0
theorem chain_op (P R : Finset ι) (w : g.π.E) :
    ∑ i, ∑ Q, UnitaryBaseChange.eps ℂ i P Q • opI g (dL S.toLG (S.Y i) (aEnt Φ Q R)) w = ∑ T, ∑ i, UnitaryBaseChange.eps ℂ i T R • opI g (frameRightDeriv S i (aEnt Φ P T)) w := by
  rw [← Fintype.sum_prod_type' (f := fun i Q => UnitaryBaseChange.eps ℂ i P Q • opI g (dL S.toLG (S.Y i) (aEnt Φ Q R)) w),
    ← Fintype.sum_prod_type' (f := fun T i => UnitaryBaseChange.eps ℂ i T R • opI g (frameRightDeriv S i (aEnt Φ P T)) w)]
  rw [sum_smul_integratedOperator g Finset.univ (fun p : ι × Finset ι => UnitaryBaseChange.eps ℂ p.1 P p.2) (b := fun p => dL S.toLG (S.Y p.1) (aEnt Φ p.2 R))
    (fun p => ((smooth_eulerPoincareKernel_entry hΦ _ _).dL _).cont) (fun p => cs_L (aC_cs hΦ _ _) _),
    sum_smul_integratedOperator g Finset.univ (fun p : Finset ι × ι => UnitaryBaseChange.eps ℂ p.2 p.1 R) (b := fun p => frameRightDeriv S p.2 (aEnt Φ P p.1))
    (fun p => ((smooth_eulerPoincareKernel_entry hΦ _ _).smooth_rightLieDerivative _).cont) (fun p => cs_R (aC_cs hΦ _ _) _)]
  congr 1
  funext z
  rw [Fintype.sum_prod_type' (f := fun i Q => UnitaryBaseChange.eps ℂ i P Q * dL S.toLG (S.Y i) (aEnt Φ Q R) z),
    Fintype.sum_prod_type' (f := fun T i => UnitaryBaseChange.eps ℂ i T R * frameRightDeriv S i (aEnt Φ P T) z)]
  exact chain_c hΦ P R z
theorem E_eq (hW : ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → dW S g a u = opC g a v) (P : Finset ι) :
    ∑ i, (-1 : ℂ) • ∑ Q, UnitaryBaseChange.eps ℂ i P Q • ∑ R, (1 : ℂ) • opI g (dL S.toLG (S.Y i) (aEnt Φ Q R)) (u R) =
      ∑ T, (1 : ℂ) • opI g (aEnt Φ P T) (v T) := by
  have e : ∀ T, opI g (aEnt Φ P T) (v T) = -∑ i, ∑ R, UnitaryBaseChange.eps ℂ i T R • opI g (frameRightDeriv S i (aEnt Φ P T)) (u R) := fun T =>
    (congrFun (hW _ (aC_cs hΦ P T) (smooth_eulerPoincareKernel_entry hΦ P T)) T).symm
  simp only [one_smul, neg_smul, e, Finset.smul_sum, Finset.sum_neg_distrib]
  congr 1
  calc ∑ i, ∑ Q, ∑ R, UnitaryBaseChange.eps ℂ i P Q • opI g (dL S.toLG (S.Y i) (aEnt Φ Q R)) (u R)
      = ∑ i, ∑ R, ∑ Q, UnitaryBaseChange.eps ℂ i P Q • opI g (dL S.toLG (S.Y i) (aEnt Φ Q R)) (u R) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ R, ∑ i, ∑ Q, UnitaryBaseChange.eps ℂ i P Q • opI g (dL S.toLG (S.Y i) (aEnt Φ Q R)) (u R) := Finset.sum_comm
    _ = ∑ R, ∑ T, ∑ i, UnitaryBaseChange.eps ℂ i T R • opI g (frameRightDeriv S i (aEnt Φ P T)) (u R) :=
        Finset.sum_congr rfl fun R _ => chain_op hΦ P R (u R)
    _ = ∑ T, ∑ R, ∑ i, UnitaryBaseChange.eps ℂ i T R • opI g (frameRightDeriv S i (aEnt Φ P T)) (u R) := Finset.sum_comm
    _ = ∑ T, ∑ i, ∑ R, UnitaryBaseChange.eps ℂ i T R • opI g (frameRightDeriv S i (aEnt Φ P T)) (u R) :=
        Finset.sum_congr rfl fun T _ => Finset.sum_comm
theorem smoothingOperator_eq_sum_convolutionEval {c : Frm G Gf ι} (hf : Cut g J f) (hc : IsSmoothForm₂ S c) (φ : Finset ι → C2S g.Γ g.μ g.D g.𝒩)
    (h1 : ∀ T, jH (hSig g) (φ T) = v T) (h2 : ∀ T x, (φ T).1 x = c (g.e x) T)
    (hinv : ∀ T, ∀ k ∈ J, ∀ y, (φ T).1 (y * g.j2 k) = (φ T).1 y) (x : G × Gf) (P : Finset ι) :
    smoothingOperator g.μG Φ c x P = ∑ T, ConvolutionEval g (aEnt Φ P T) f (g.e.symm x) (v T) := by
  have := g.hG
  have hU : Continuous fun z => c (x.1 * z, x.2) := ((hc x.2).shL x.1).cont
  have ct : ∀ P T, Continuous fun z => aEnt Φ P T z * c (x.1 * z, x.2) T := fun P T =>
    (smooth_eulerPoincareKernel_entry hΦ P T).cont.mul ((continuous_apply T).comp hU)
  have hI : Integrable (fun z => complexify₂ (Φ z) *ᵥ c (x.1 * z, x.2)) g.μG := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_pi fun P => continuous_finset_sum _ fun T _ => ct P T) ?_
    exact HasCompactSupport.intro hΦ.cs'.isCompact fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz]
      funext P
      simp [Matrix.mulVec, dotProduct]
  have e0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset ι => ℂ) P).integral_comp_comm hI
  have e1 : ∀ T, ConvolutionEval g (aEnt Φ P T) f (g.e.symm x) (v T) = ∫ z, aEnt Φ P T z * c (x.1 * z, x.2) T ∂g.μG := fun T => by
    rw [← h1 T, convolutionEval_toL2_eq_integral g (smooth_eulerPoincareKernel_entry hΦ P T).cont (aC_cs hΦ P T) hf (φ T) (hinv T)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    show aEnt Φ P T z * (φ T).1 (g.e.symm x * g.j1 z) = _
    rw [h2, e_j1, g.e.apply_symm_apply]
  simp only [e1]
  rw [← integral_finsetSum _ fun T _ => (ct P T).integrable_of_hasCompactSupport (aC_cs hΦ P T).mul_right]
  exact e0.symm
theorem dExt_continuousRepresentativeForm {c : Frm G Gf ι} (hf : Cut g J f) (hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R)
    (hvJ : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (v R) = v R) (hc : IsSmoothForm₂ S c) (φ : Finset ι → C2S g.Γ g.μ g.D g.𝒩)
    (h1 : ∀ T, jH (hSig g) (φ T) = v T) (h2 : ∀ T x, (φ T).1 x = c (g.e x) T)
    (hinv : ∀ T, ∀ k ∈ J, ∀ y, (φ T).1 (y * g.j2 k) = (φ T).1 y)
    (hW : ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → dW S g a u = opC g a v) :
    dExt S (ContinuousRepresentativeForm g Φ f u) = smoothingOperator g.μG Φ c := by
  funext x
  funext P
  have hSm := isSmoothForm_continuousRepresentativeForm (u := u) hΦ hf.cutoffProperty
  have h0 := dExt_comp S hSm (1, x.2) x.1 P
  simp only [one_mul, Prod.mk.eta] at h0
  rw [← h0, smoothingOperator_eq_sum_convolutionEval hΦ hf hc φ h1 h2 hinv]
  have hdr : ∀ i Q, rightLieDerivative₂ S.toLG (S.Y i) (fun z => ContinuousRepresentativeForm g Φ f u (z, x.2) Q) x.1 =
      -∑ R, ConvolutionEval g (dL S.toLG (S.Y i) (aEnt Φ Q R)) f (g.e.symm x) (u R) := fun i Q => rightDeriv_continuousRepresentativeForm hΦ hf.cutoffProperty _ _ _ Q
  simp only [hdr]
  have r1 : IsRep g (∑ i, (-1 : ℂ) • ∑ Q, UnitaryBaseChange.eps ℂ i P Q • ∑ R, (1 : ℂ) • opI g (dL S.toLG (S.Y i) (aEnt Φ Q R)) (u R))
      fun y => ∑ i, (-1 : ℂ) * ∑ Q, UnitaryBaseChange.eps ℂ i P Q * ∑ R, (1 : ℂ) * ConvolutionEval g (dL S.toLG (S.Y i) (aEnt Φ Q R)) f y (u R) :=
    IsRep.sum _ _ fun i _ => IsRep.sum _ _ fun Q _ => IsRep.sum _ _ fun R _ =>
      isRep_integratedOperator_convolutionEval g ((smooth_eulerPoincareKernel_entry hΦ Q R).dL _).cont (cs_L (aC_cs hΦ Q R) _) hf (hu R)
  have r2 : IsRep g (∑ T, (1 : ℂ) • opI g (aEnt Φ P T) (v T)) fun y => ∑ T, (1 : ℂ) * ConvolutionEval g (aEnt Φ P T) f y (v T) :=
    IsRep.sum _ _ fun T _ => isRep_integratedOperator_convolutionEval g (smooth_eulerPoincareKernel_entry hΦ P T).cont (aC_cs hΦ P T) hf (hvJ T)
  rw [E_eq hΦ hW P] at r1
  have := congrFun (r1.uniq r2) (g.e.symm x)
  simpa only [one_mul, neg_mul, mul_neg, Finset.sum_neg_distrib] using this
theorem rep_core {L : ArithmeticGroupCohomology.Level ℂ Gf} {Kf : Subgroup Gf} {m : ℕ} {C : Cusps S (latticeImage g) Kf m} (hDec : SmoothedCuspFormDecay g C) (hOL : OpenLev L)
    {c : Frm G Gf ι} {k : ℕ} (hc : Form S (latticeImage g) L c) (hv : ∀ P, Repr g (v P) fun x => c x P)
    (h0 : ∀ P, P.card ≠ k → u P = 0) (hlev : ∀ (t : L.K) P, g.π.ρ (g.j2 t) (u P) = (L.χ t : ℂ) • u P)
    (hW : ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → dW S g a u = opC g a v) :
    ∃ β, Form S (latticeImage g) L β ∧ HasDegree₂ k β ∧ C.Dec β ∧ dExt S β = smoothingOperator g.μG Φ c := by
  obtain ⟨-, J, Jo, Jc, hJ, hχ⟩ := hOL
  obtain ⟨f, hf⟩ := exists_cut g Jo Jc
  have hu : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (u R) = u R := fun R k hk => by
    rw [hlev ⟨k, hJ hk⟩ R, hχ k hk]; simp
  choose φ h1 h2 using hv
  have hinv : ∀ T, ∀ k ∈ J, ∀ y, (φ T).1 (y * g.j2 k) = (φ T).1 y := fun T k hk y => by
    have e := congrArg g.e (symm_j2 (g := g) (g.e y) k)
    rw [g.e.apply_symm_apply, g.e.symm_apply_apply] at e
    have l := hc.1.lev ⟨k, hJ hk⟩ (g.e y)
    rw [hχ k hk] at l
    rw [h2, h2, ← e]
    simpa using congrFun l T
  have hvJ : ∀ R, ∀ k ∈ J, g.π.ρ (g.j2 k) (v R) = v R := fun R k hk => by
    rw [← h1 R]
    refine (EisensteinContinuation.N.π0_j (hSig g) g.hD _ _).trans (congrArg _ (Subtype.ext (funext fun y => hinv R k hk y)))
  refine ⟨ContinuousRepresentativeForm g Φ f u, ⟨⟨fun k hk x => continuousRepresentativeForm_compact_equivariant hΦ hf hu hk x, fun γ hγ x => continuousRepresentativeForm_lattice_invariant hΦ hf hu hγ x,
    fun t x => continuousRepresentativeForm_mul_right_eq_smul hΦ hf hu (fun P => hlev t P) x⟩, isSmoothForm_continuousRepresentativeForm hΦ hf.cutoffProperty⟩, hasDegree_continuousRepresentativeForm hΦ hf hu h0, continuousRepresentativeForm_decays hΦ hDec hf.cutoffProperty,
    dExt_continuousRepresentativeForm hΦ hf hu hvJ hc.2 φ h1 h2 hinv hW⟩
end R6
end SmoothParametricIntegrals
end LocallySymmetricDeRham
end
end
section
set_option linter.unusedVariables false
namespace LocallySymmetricDeRham
namespace SmoothRepresentativeWeakClosed
theorem smoothDecayingRepresentative_holds : SmoothDecayingRepresentative := by
  intro hE hCa hSm G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hLG δ _ _ _ w g s₀ M i I hw hSmt hH L Kf m C hDec hOL Φ hΦ c k v u
    hc hk hB hd hv hu0 hlev hK hW
  exact SmoothParametricIntegrals.rep_core hΦ hDec hOL hc hv hu0 hlev hW
end SmoothRepresentativeWeakClosed
end LocallySymmetricDeRham
end
