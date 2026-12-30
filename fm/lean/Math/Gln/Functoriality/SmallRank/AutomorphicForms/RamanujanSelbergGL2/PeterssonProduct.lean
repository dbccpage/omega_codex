import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.L2Derivatives
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.PeterssonProductUnitary
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K]
def nu (μ : Measure (G1 K (Fin 2))) (D : Set (G1 K (Fin 2))) : Measure (AdelicGLTwo₄ K) := (μ.restrict D).map Subtype.val
variable {μ : Measure (G1 K (Fin 2))} {D : Set (G1 K (Fin 2))}
theorem fin_nu [μ.IsHaarMeasure] (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin 2)) D μ) : IsFiniteMeasure (nu μ D) := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K 2 μ D inferInstance hD).1⟩
  unfold nu
  infer_instance
theorem eLp_nu (f : AdelicGLTwo₄ K → ℂ) : eLpNorm f 2 (nu μ D) = eLpNorm (fun y => f y.1) 2 (μ.restrict D) :=
  LocalHarmonicAnalysis.NumberFieldFlath.me.eLpNorm_map_measure
theorem memLp_nu {f : AdelicGLTwo₄ K → ℂ} : MemLp f 2 (nu μ D) ↔ MemLp (fun y => f y.1) 2 (μ.restrict D) :=
  LocalHarmonicAnalysis.NumberFieldFlath.me.memLp_map_measure_iff
theorem int_nu (f : AdelicGLTwo₄ K → ℂ) : ∫ y, f y ∂(nu μ D) = ∫ y in D, f y.1 ∂μ := LocalHarmonicAnalysis.NumberFieldFlath.me.integral_map _
structure IsSquareIntegrableAutomorphicSpace₂ (μ : Measure (G1 K (Fin 2))) (D : Set (G1 K (Fin 2))) (W : Submodule ℂ (AdelicGLTwo₄ K → ℂ)) (s : ℂ) : Prop where
  hs : s.re = 0
  cen : Cen W s
  rin : SymplecticTransfer.IsRightInvariantSpace W
  cont : ∀ a ∈ W, Continuous a
  rat : ∀ a ∈ W, ∀ γ g, a (rationalToAdelicGL₄ K _ γ * g) = a g
  l2 : ∀ a ∈ W, MemLp a 2 (nu μ D)
variable {W : Submodule ℂ (AdelicGLTwo₄ K → ℂ)} {s : ℂ}
theorem IsSquareIntegrableAutomorphicSpace₂.tr (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) {a} (ha : a ∈ W) (y : G1 K (Fin 2)) (x) :
    rt x a y.1 = Complex.exp (s * tG x) * a (y * pj x).1 := by
  rw [rt, h.cen.eq ha, logNormDet_mul, tG_eq_zero_of_mem_G1, zero_add, normOneProj_mul, normOneProj_coe]
theorem IsSquareIntegrableAutomorphicSpace₂.norm_exp_centralExponent_eq_one (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) (t : ℝ) : ‖Complex.exp (s * t)‖ = 1 := by
  simp [Complex.norm_exp, h.hs]
theorem IsSquareIntegrableAutomorphicSpace₂.gam (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) {a} (ha : a ∈ W) : ∀ γ ∈ Γ1 K (Fin 2), ∀ g : G1 K (Fin 2), a (γ * g).1 = a g.1 :=
  fun γ hγ g => by
    obtain ⟨c, e⟩ := mem_Γ1.1 hγ
    show a (γ.1 * g.1) = _
    rw [← e, h.rat a ha]
theorem IsSquareIntegrableAutomorphicSpace₂.nrm [μ.IsHaarMeasure] (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin 2)) D μ) (x) {a} (ha : a ∈ W) :
    eLpNorm (rt x a) 2 (nu μ D) = eLpNorm a 2 (nu μ D) := by
  have := WhittakerFunctionals.right_of_lattice μ hD (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K 2 μ D inferInstance hD).1
  rw [eLp_nu, eLp_nu, ← SymplecticTransfer.WhittakerL2Bounds.eLpNorm_mul_right_restrict (Γ := Γ1 K (Fin 2)) hD (f := fun y => a y.1) (h.gam ha) (pj x)]
  have c : Continuous fun y : G1 K (Fin 2) => a y.1 := (h.cont a ha).comp continuous_subtype_val
  refine eLpNorm_congr_norm_ae ?_ ?_ (.of_forall fun y => ?_)
  · exact (memLp_nu.1 (h.l2 _ (h.rin _ _ ha))).aestronglyMeasurable
  · exact (c.comp (continuous_mul_const (pj x))).aestronglyMeasurable
  rw [h.tr ha, norm_mul, h.norm_exp_centralExponent_eq_one, one_mul]
def IsT (W : Submodule ℂ (AdelicGLTwo₄ K → ℂ)) (τ : (AdelicGLTwo₄ K → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D)) : Prop :=
  ∀ a ∈ W, (τ a : AdelicGLTwo₄ K → ℂ) =ᵐ[nu μ D] a
theorem IsSquareIntegrableAutomorphicSpace₂.ex_tau (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) : ∃ τ : (AdelicGLTwo₄ K → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D), IsT W τ := by
  let τ0 : W →ₗ[ℂ] Lp ℂ 2 (nu μ D) :=
    { toFun := fun ψ => (h.l2 _ ψ.2).toLp _
      map_add' := fun a b => MemLp.toLp_add _ _
      map_smul' := fun c a => MemLp.toLp_const_smul _ _ }
  obtain ⟨τ, hτ⟩ := τ0.exists_extend
  refine ⟨τ, fun a ha => ?_⟩
  rw [show τ a = τ0 ⟨a, ha⟩ from LinearMap.congr_fun hτ ⟨a, ha⟩]
  exact (h.l2 a ha).coeFn_toLp
variable {τ : (AdelicGLTwo₄ K → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D)}
theorem IsT.enorm (hτ : IsT W τ) {a} (ha : a ∈ W) : ‖τ a‖ₑ = eLpNorm a 2 (nu μ D) := by
  rw [Lp.enorm_def]; exact eLpNorm_congr_ae (hτ a ha)
theorem IsT.inner (hτ : IsT W τ) {a b} (ha : a ∈ W) (hb : b ∈ W) :
    inner ℂ (τ b) (τ a) = ∫ y, a y * conj (b y) ∂(nu μ D) := by
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  filter_upwards [hτ a ha, hτ b hb] with y h1 h2
  rw [h1, h2]; simp [RCLike.inner_apply]
theorem IsSquareIntegrableAutomorphicSpace₂.nT [μ.IsHaarMeasure] (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin 2)) D μ) (hτ : IsT W τ) (x) {a} (ha : a ∈ W) :
    ‖τ (rt x a)‖ = ‖τ a‖ := by
  rw [← toReal_enorm, hτ.enorm (h.rin _ _ ha), h.nrm hD _ ha, ← hτ.enorm ha, toReal_enorm]
theorem IsSquareIntegrableAutomorphicSpace₂.iv [μ.IsHaarMeasure] (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin 2)) D μ) (hτ : IsT W τ) (x) {a b}
    (ha : a ∈ W) (hb : b ∈ W) : inner ℂ (τ (rt x a)) (τ (rt x b)) = inner ℂ (τ a) (τ b) := by
  simp only [inner_eq_sum_norm_sq_div_four, ← SymplecticTransfer.rightTranslateLinear_apply, ← map_smul, ← map_add, ← map_sub]
  simp only [SymplecticTransfer.rightTranslateLinear_apply]
  rw [h.nT hD hτ _ (add_mem ha hb), h.nT hD hτ _ (sub_mem ha hb), h.nT hD hτ _ (add_mem ha (W.smul_mem _ hb)),
    h.nT hD hτ _ (sub_mem ha (W.smul_mem _ hb))]
theorem IsSquareIntegrableAutomorphicSpace₂.pos [μ.IsHaarMeasure] (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin 2)) D μ) (hτ : IsT W τ) {a} (ha : a ∈ W)
    (a0 : a ≠ 0) : 0 < (inner ℂ (τ a) (τ a)).re := by
  have := WhittakerFunctionals.right_of_lattice μ hD (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K 2 μ D inferInstance hD).1
  have n0 : τ a ≠ 0 := fun z => a0 (by
    have e := hτ.enorm ha
    rw [z, enorm_zero, eq_comm, eLp_nu] at e
    have f0 := SymplecticTransfer.WhittakerL2Bounds.zero_of_norm (Γ := Γ1 K (Fin 2)) hD (f := fun y => a y.1) ((h.cont a ha).comp continuous_subtype_val)
      (h.gam ha) (by
        rw [← SymplecticTransfer.WhittakerL2Bounds.eLpNorm_two_sq₂, e]
        · simp
        · exact (memLp_nu.1 (h.l2 _ ha)).aestronglyMeasurable)
    funext g
    rw [h.cen.eq ha, show a (pj g).1 = 0 from congrFun f0 _]; simp)
  have := inner_self_eq_norm_sq (𝕜 := ℂ) (τ a)
  simp only [RCLike.re_to_complex] at this
  rw [this]; positivity
def PeterssonSesquilinearForm (τ : (AdelicGLTwo₄ K → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D)) : (AdelicGLTwo₄ K → ℂ) →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ) →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b => inner ℂ (τ b) (τ a))
    (fun a b c => by simp [inner_add_right]) (fun c a b => by simp [inner_smul_right])
    (fun a b c => by simp [inner_add_left]) (fun c a b => by simp [inner_smul_left])
theorem peterssonSesquilinearForm_apply (a b) : PeterssonSesquilinearForm τ a b = inner ℂ (τ b) (τ a) := rfl
end GT.PeterssonProductUnitary
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.PeterssonProductUnitary
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {μ : Measure (G1 K (Fin 2))} {D : Set (G1 K (Fin 2))}
  {W : Submodule ℂ (AdelicGLTwo₄ K → ℂ)} {s : ℂ} {τ : (AdelicGLTwo₄ K → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D)} [μ.IsHaarMeasure]
set_option synthInstance.maxHeartbeats 400000 in
theorem sFinite_fundamentalDomainMeasure (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin 2)) D μ) : SFinite (nu μ D) :=
  have := fin_nu hD
  inferInstance
theorem IsSquareIntegrableAutomorphicSpace₂.int (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin 2)) D μ) {b} (hb : b ∈ W) : Integrable b (nu μ D) :=
  have := fin_nu hD
  (h.l2 b hb).integrable one_le_two
theorem IsSquareIntegrableAutomorphicSpace₂.continuous_inner_rightTranslate (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin 2)) D μ) (hτ : IsT W τ) {f} (hf : ∀ x, rt x f ∈ W)
    (cf : Continuous f) {C : ℝ} (hC : ∀ g, ‖f g‖ ≤ C) {b} (hb : b ∈ W) :
    Continuous fun x => inner ℂ (τ b) (τ (rt x f)) := by
  simp only [hτ.inner (hf _) hb]
  have cb := h.cont b hb
  have : FirstCountableTopology (AdelicGLTwo₄ K) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ AutomorphicRepresentationsGL.secondCountable_adelic_group
  refine continuous_of_dominated (bound := fun y => C * ‖b y‖) (fun x => ?_) (fun x => .of_forall fun y => ?_)
    ((h.int hD hb).norm.const_mul C) (.of_forall fun y => ?_)
  · exact (((h.cont _ (hf x))).mul (continuous_conj.comp cb)).aestronglyMeasurable
  · rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · exact (cf.comp (continuous_const.mul continuous_id)).mul continuous_const
theorem IsSquareIntegrableAutomorphicSpace₂.hasDerivAt_inner_rightTranslate_exp₂ (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin 2)) D μ) (hτ : IsT W τ) {𝕜 : Type} [RCLike 𝕜]
    {j : G2 𝕜 →* AdelicGLTwo₄ K} {P V T} (cj : Continuous j) (hP : IsGK P) (hV : V ≤ W) (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P) (X)
    {a} (ha : a ∈ W) : HasDerivAt (fun t : ℝ => inner ℂ (τ (rt (j (matrixExpGL X t)) (T f))) (τ a))
      (inner ℂ (τ (T (lieDerivativeAlong (MonoidHom.id _) X f))) (τ a)) 0 := by
  have := sFinite_fundamentalDomainMeasure hD
  have h1 := (hP f hf).2.2.2 X
  have h2 := (hP _ h1).2.2.2 X
  have m0 := hV (hT _ hf).1
  have m1 := hV (hT _ h1).1
  have m2 := hV (hT _ h2).1
  have d := AutomorphicRepresentationsGL.CM.Der.lin (ν := nu μ D) (y := fun t => j (matrixExpGL X t)) (cj.comp (AutomorphicRepresentationsGL.Loc.continuous_expG X))
    (fun s t => by rw [AutomorphicRepresentationsGL.Loc.expG_add, map_mul]) ((hT _ hf).2.2 X) ((hT _ h1).2.2 X) (h.cont _ m1) (h.cont _ m2)
    (fun s => (h.nrm hD _ m2).le) (h.l2 _ m2).eLpNorm_ne_top h.rin m0 m1 (innerₛₗ ℂ (τ a) ∘ₗ τ) (C := ‖τ a‖₊) (fun ψ m => by
      rw [← hτ.enorm m]
      exact ENNReal.coe_le_coe.2 (nnnorm_inner_le_nnnorm (τ a) (τ ψ)))
  simpa only [LinearMap.comp_apply, innerₛₗ_apply_apply, RCLike.star_def, inner_conj_symm] using d.star
theorem IsSquareIntegrableAutomorphicSpace₂.fubini_integral_inner_rightTranslate_eq_zero (h : IsSquareIntegrableAutomorphicSpace₂ μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin 2)) D μ) (hτ : IsT W τ) {f} (hf : ∀ x, rt x f ∈ W)
    (cf : Continuous f) {C : ℝ} (hC : ∀ g, ‖f g‖ ≤ C) {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) [SFinite ν] {α : Z → ℂ} {j : Z → AdelicGLTwo₄ K}
    (hα : Integrable α ν) (hj : Continuous j) (h0 : ∀ g, ∫ z, α z * f (g * j z) ∂ν = 0) {b} (hb : b ∈ W) :
    ∫ z, α z * inner ℂ (τ b) (τ (rt (j z) f)) ∂ν = 0 := by
  have := sFinite_fundamentalDomainMeasure hD
  simp only [hτ.inner (hf _) hb]
  have ib : Integrable (fun y => conj (b y)) (nu μ D) := (h.int hD hb).mono
    (continuous_conj.comp (h.cont b hb)).aestronglyMeasurable (.of_forall fun y => by simp)
  have i1 : Integrable (fun p : Z × AdelicGLTwo₄ K => α p.1 * conj (b p.2)) (ν.prod (nu μ D)) := hα.mul_prod ib
  have i2 : Integrable (fun p : Z × AdelicGLTwo₄ K => f (p.2 * j p.1) * (α p.1 * conj (b p.2))) (ν.prod (nu μ D)) :=
    i1.bdd_mul (c := C) (cf.comp (continuous_snd.mul (hj.comp continuous_fst))).aestronglyMeasurable
      (.of_forall fun p => hC _)
  have e := integral_integral_swap (f := fun z y => f (y * j z) * (α z * conj (b y))) i2
  have e1 : ∀ z, α z * ∫ y, rt (j z) f y * conj (b y) ∂(nu μ D) = ∫ y, f (y * j z) * (α z * conj (b y)) ∂(nu μ D) :=
    fun z => by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by simp only [rt]; ring)
  simp only [e1]
  rw [e]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  have e2 : ∫ z, f (y * j z) * (α z * conj (b y)) ∂ν = conj (b y) * ∫ z, α z * f (y * j z) ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by ring)
  simp [e2, h0]
end GT.PeterssonProductUnitary
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
namespace PeterssonProductUnitary
variable {K : Type} [Field K] [NumberField K]
def Gd (μ : Measure (G1 K (Fin 2))) (D : Set (G1 K (Fin 2))) (s : ℂ) : Submodule ℂ (AdelicGLTwo₄ K → ℂ) where
  carrier := {a | (∀ (t : ℝ) g, a (scA (aI t) * g) = Complex.exp (s * t) * a g) ∧ Continuous a ∧
    (∀ γ g, a (rationalToAdelicGL₄ K _ γ * g) = a g) ∧ MemLp a 2 (nu μ D)}
  add_mem' := fun {a b} ha hb => ⟨fun t g => by simp [ha.1, hb.1, mul_add], ha.2.1.add hb.2.1,
    fun γ g => by simp [ha.2.2.1, hb.2.2.1], ha.2.2.2.add hb.2.2.2⟩
  zero_mem' := ⟨fun t g => by simp, continuous_const, fun γ g => rfl, MemLp.zero⟩
  smul_mem' := fun c a ha => ⟨fun t g => by simp [ha.1, mul_left_comm], ha.2.1.const_smul c,
    fun γ g => by simp [ha.2.2.1], ha.2.2.2.const_smul c⟩
theorem wd_of {μ : Measure (G1 K (Fin 2))} {D : Set (G1 K (Fin 2))} {W : Submodule ℂ (AdelicGLTwo₄ K → ℂ)} {s : ℂ}
    (hs : s.re = 0) (h : W ≤ Gd μ D s) (r : SymplecticTransfer.IsRightInvariantSpace W) : IsSquareIntegrableAutomorphicSpace₂ μ D W s :=
  ⟨hs, fun a ha => (h ha).1, r, fun a ha => (h ha).2.1, fun a ha => (h ha).2.2.1, fun a ha => (h ha).2.2.2⟩
theorem pi_le {π : Cusp K (Fin 2)} {μ : Measure (G1 K (Fin 2))} {D : Set (G1 K (Fin 2))} {s : ℂ} (c : Cen π.1 s)
    (hc : SymplecticTransfer.CuspRep (Γ1 K _) (𝒩 K _) μ D (π.1.map res1)) : π.1 ≤ Gd μ D s := fun a ha =>
  ⟨c a ha, π.cont ha, π.rat ha, memLp_nu.2 (hc.1.1 ⟨a, ha, rfl⟩).2.2.1⟩
theorem exists_squareIntegrableSpace_translateSpan {φ : AdelicGLTwo₄ K → ℂ} {π μ D} (c : IsAdelicCuspFormGLTwo φ) (p : InSameSquareIntegrableSpace φ π μ D) : ∃ s, IsSquareIntegrableAutomorphicSpace₂ μ D (TranslateSpanSup₂ φ π) s := by
  obtain ⟨hμ, hD, hc, s, s0, c1, c2⟩ := p
  have := fin_nu hD
  obtain ⟨C, hC⟩ := c.bdd
  refine ⟨s, wd_of s0 (sup_le (Submodule.span_le.2 ?_) (pi_le c1 hc)) fun x => ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨fun t g => ?_, c.cont.comp (continuous_id.mul continuous_const), fun γ g => ?_, ?_⟩
    · simp only [rt]
      rw [mul_assoc, c2 φ (Submodule.mem_span_singleton_self φ)]
    · simp only [rt]
      rw [mul_assoc, c.inv]
    · exact MemLp.of_bound (c.cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable C
        (.of_forall fun g => hC _)
  · refine fun a ha => (show TranslateSpanSup₂ φ π ≤ (TranslateSpanSup₂ φ π).comap (SymplecticTransfer.rtL x) from sup_le (Submodule.span_le.2 ?_) fun f hf =>
      Submodule.mem_sup_right (π.rinv x f hf)) ha
    rintro _ ⟨y, rfl⟩
    refine Submodule.mem_sup_left (Submodule.subset_span ⟨x * y, ?_⟩)
    ext g; simp [rt, mul_assoc]
end PeterssonProductUnitary
open PeterssonProductUnitary
theorem spec2 : Spec2 := by
  intro K _ _ φ π μ D c p
  obtain ⟨s, h⟩ := exists_squareIntegrableSpace_translateSpan c p
  obtain ⟨hμ, hD, -⟩ := p
  obtain ⟨τ, hτ⟩ := h.ex_tau
  obtain ⟨C, hC⟩ := c.bdd
  have m : ∀ x, rt x φ ∈ TranslateSpanSup₂ φ π := fun x => Submodule.mem_sup_left (Submodule.subset_span ⟨x, rfl⟩)
  have l : π.1 ≤ TranslateSpanSup₂ φ π := le_sup_right
  refine ⟨PeterssonSesquilinearForm τ, ⟨fun x a ha b hb => ?_, fun a ha b hb => ?_, fun b hb b0 => ?_, fun b hb => ?_, ?_, ?_⟩, fun ψ hψ => ?_⟩
  · exact h.iv hD hτ x (l hb) ha
  · exact (inner_conj_symm (τ b) (τ a)).symm
  · exact h.pos hD hτ (l hb) b0
  · exact h.continuous_inner_rightTranslate hD hτ m c.cont hC (l hb)
  · intro 𝕜 _ j P T cj hP hT f hf X x
    exact h.hasDerivAt_inner_rightTranslate_exp₂ hD hτ cj hP l hT hf X (m x)
  · intro Z _ _ _ _ ν _ α j hα hj h0 b hb
    exact h.fubini_integral_inner_rightTranslate_eq_zero hD hτ m c.cont hC ν hα hj h0 (l hb)
  · have e : rt 1 φ = φ := by ext; simp [rt]
    have := hτ.inner (e ▸ m 1) (l hψ)
    rw [int_nu] at this
    exact this
theorem uniL : UnitaryCuspLocalComponentUnitary := by
  rintro K _ _ π v ρ ⟨s, s0, c⟩ ⟨good, j, j0, jm, je⟩
  obtain ⟨-, μ, D, hμ, hD, hc⟩ := π.2
  have h : IsSquareIntegrableAutomorphicSpace₂ μ D π.1 s := wd_of s0 (pi_le c hc) π.rinv
  obtain ⟨τ, hτ⟩ := h.ex_tau
  have inj : ∀ y, j y = 0 → y = 0 := fun y hy => by
    have := good.2.2 (LinearMap.ker j) fun g ξ hξ => by
      rw [LinearMap.mem_ker, je, LinearMap.mem_ker.1 hξ]; rfl
    rcases this with e | e
    · exact (Submodule.mem_bot ℂ).1 (e ▸ LinearMap.mem_ker.2 hy)
    · exact absurd (LinearMap.ker_eq_top.1 e) j0
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b => inner ℂ (τ (j b)) (τ (j a)))
    (fun a b c => by simp [inner_add_right]) (fun c a b => by simp [inner_smul_right])
    (fun a b c => by simp [inner_add_left]) (fun c a b => by simp [inner_smul_left]), fun g a b => ?_, fun a b => ?_,
    fun a a0 => ?_⟩
  · show inner ℂ (τ (j (ρ.π g b))) (τ (j (ρ.π g a))) = inner ℂ (τ (j b)) (τ (j a))
    rw [je, je]
    exact h.iv hD hτ _ (jm b) (jm a)
  · exact (inner_conj_symm (τ (j b)) (τ (j a))).symm
  · exact h.pos hD hτ (jm a) fun e => a0 (inj a e)
end GT
end
end
