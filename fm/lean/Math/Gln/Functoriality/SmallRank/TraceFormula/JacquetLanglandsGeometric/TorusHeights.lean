import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsGeometric.Statement
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.ConjugacyFiniteness
import Gln.Functoriality.SmallRank.Lattices.FundamentalDomains.ShortVectorsLatticeDual
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.LatticeCocompactness
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsGeometric.OrbitalIntegralVanishing
section
open scoped Classical ENNReal NNReal Pointwise SimpleTraceFormula
open MeasureTheory Filter Matrix Topology Set NumberField
open SimpleTraceFormula (ElementCentralizer cp)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ ev reE coE abI adelicDet principalIdele₂ IdeleGroup₃ scA aI)
open QuaternionJacquetLanglands.CutoffInvariance (eu vr vv hR hF ht_eq finite_mulSupport_norm_vecMul ideleNorm_eq_of_isTotallyReal euclideanNorm_smul eu_pos_of_ne_zero vec_ne gl_mul_inv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.DiagonalTorusHeights
variable {F : Type} [Field F] [NumberField F]

theorem rv0 {R : Type} [CommRing R] (a b : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) :
    (Pi.single 0 1 : Fin 2 → R) ᵥ* ((d2 a b).val * M) = (a : R) • ((Pi.single 0 1 : Fin 2 → R) ᵥ* M) := by
  ext j; simp [vecMul, dotProduct, Fin.sum_univ_two, d2_val, mul_apply]
theorem rv1 {R : Type} [CommRing R] (a b : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) :
    (Pi.single 1 1 : Fin 2 → R) ᵥ* ((d2 a b).val * M) = (b : R) • ((Pi.single 1 1 : Fin 2 → R) ᵥ* M) := by
  ext j; simp [vecMul, dotProduct, Fin.sum_univ_two, d2_val, mul_apply]
theorem vr_pi_single (w : RP F) (i : Fin 2) : vr w (Pi.single i 1) = Pi.single i 1 := by
  funext j; by_cases h : j = i <;> simp [vr, h]
theorem vv_pi_single (v : Pl F) (i : Fin 2) : vv v (Pi.single i 1) = Pi.single i 1 := by
  funext j; by_cases h : j = i <;> simp [vv, h]
theorem cp_d2_mul (v : Pl F) (a b : (FiniteAdeles₄ F)ˣ) (g : FiniteAdelicGL2 F) :
    (cp v (d2 a b * g)).val = (d2 (Units.map (ev v).toMonoidHom a) (Units.map (ev v).toMonoidHom b)).val * (cp v g).val := by
  rw [map_mul, Units.val_mul]; congr 2; exact d2_map (ev v) a b

theorem ht0 [IsTotallyReal F] (x y : IdeleGroup₃ F) (z : AdelicGL2₂ F) :
    ht (Pi.single 0 1) (dA x y * z) = abI x * ht (Pi.single 0 1) z := by
  rw [ht_eq, ht_eq, ideleNorm_eq_of_isTotallyReal, hR, hR, hF, hF]
  simp only [vr_pi_single, vv_pi_single]
  have e1 : ∀ w, eu ((Pi.single 0 1 : Fin 2 → ℝ) ᵥ* ((dA x y * z).1.1 w).val) =
      |(x.1.1 w : ℝ)| * eu ((Pi.single 0 1 : Fin 2 → ℝ) ᵥ* (z.1.1 w).val) := fun w => by
    rw [show ((dA x y * z).1.1 w).val = (d2 (x.1.1 w) (y.1.1 w)).val * (z.1.1 w).val from rfl, rv0, euclideanNorm_smul]
  have e2 : ∀ v, ‖(Pi.single 0 1 : Fin 2 → Fv F v) ᵥ* (cp v (dA x y * z).2).val‖ =
      ‖ev v x.2.val‖ * ‖(Pi.single 0 1 : Fin 2 → Fv F v) ᵥ* (cp v z.2).val‖ := fun v => by
    rw [show (dA x y * z).2 = d2 x.2 y.2 * z.2 from rfl, cp_d2_mul, rv0, norm_smul]; rfl
  have f2 : (Function.mulSupport fun v : Pl F => ‖(Pi.single 0 1 : Fin 2 → Fv F v) ᵥ* (cp v z.2).val‖).Finite := by
    have := finite_mulSupport_norm_vecMul (F := F) (ξ := Pi.single 0 1) (by simp) z.2
    simp only [vv_pi_single] at this; exact this
  simp only [e1, e2, Finset.prod_mul_distrib, finprod_mul_distrib (AutomorphicRepresentationsGL.finite_mulSupport_norm_ev x.2) f2, AutomorphicRepresentationsGL.abF]
  ring

theorem ht1 [IsTotallyReal F] (x y : IdeleGroup₃ F) (z : AdelicGL2₂ F) :
    ht (Pi.single 1 1) (dA x y * z) = abI y * ht (Pi.single 1 1) z := by
  rw [ht_eq, ht_eq, ideleNorm_eq_of_isTotallyReal, hR, hR, hF, hF]
  simp only [vr_pi_single, vv_pi_single]
  have e1 : ∀ w, eu ((Pi.single 1 1 : Fin 2 → ℝ) ᵥ* ((dA x y * z).1.1 w).val) =
      |(y.1.1 w : ℝ)| * eu ((Pi.single 1 1 : Fin 2 → ℝ) ᵥ* (z.1.1 w).val) := fun w => by
    rw [show ((dA x y * z).1.1 w).val = (d2 (x.1.1 w) (y.1.1 w)).val * (z.1.1 w).val from rfl, rv1, euclideanNorm_smul]
  have e2 : ∀ v, ‖(Pi.single 1 1 : Fin 2 → Fv F v) ᵥ* (cp v (dA x y * z).2).val‖ =
      ‖ev v y.2.val‖ * ‖(Pi.single 1 1 : Fin 2 → Fv F v) ᵥ* (cp v z.2).val‖ := fun v => by
    rw [show (dA x y * z).2 = d2 x.2 y.2 * z.2 from rfl, cp_d2_mul, rv1, norm_smul]; rfl
  have f2 : (Function.mulSupport fun v : Pl F => ‖(Pi.single 1 1 : Fin 2 → Fv F v) ᵥ* (cp v z.2).val‖).Finite := by
    have := finite_mulSupport_norm_vecMul (F := F) (ξ := Pi.single 1 1) (by simp) z.2
    simp only [vv_pi_single] at this; exact this
  simp only [e1, e2, Finset.prod_mul_distrib, finprod_mul_distrib (AutomorphicRepresentationsGL.finite_mulSupport_norm_ev y.2) f2, AutomorphicRepresentationsGL.abF]
  ring

theorem eu_pi_single (i : Fin 2) : eu (Pi.single i 1) = 1 := by
  fin_cases i <;> simp [eu, Fin.sum_univ_two]
theorem ht_one [IsTotallyReal F] (i : Fin 2) : ht (Pi.single i 1) (1 : AdelicGL2₂ F) = 1 := by
  rw [ht_eq, hR, hF]
  simp only [vr_pi_single, vv_pi_single]
  simp [eu_pi_single, Pi.norm_single]
def ell (g : GL (Fin 2) ℝ) : ℝ := Real.log (eu ((Pi.single 0 1 : Fin 2 → ℝ) ᵥ* g.val)) +
  Real.log (eu ((Pi.single 1 1 : Fin 2 → ℝ) ᵥ* g.val)) - Real.log |g.val.det|
theorem eu_single_vecMul_ne_zero (i : Fin 2) (g : GL (Fin 2) ℝ) : eu ((Pi.single i 1 : Fin 2 → ℝ) ᵥ* g.val) ≠ 0 :=
  (eu_pos_of_ne_zero (vec_ne (by simp) (gl_mul_inv g))).ne'
theorem det_ne (g : GL (Fin 2) ℝ) : |g.val.det| ≠ 0 := abs_ne_zero.2 ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
theorem ell_d2 (a b : ℝˣ) (g : GL (Fin 2) ℝ) : ell (d2 a b * g) = ell g := by
  have ha : |(a : ℝ)| ≠ 0 := abs_ne_zero.2 a.ne_zero
  have hb : |(b : ℝ)| ≠ 0 := abs_ne_zero.2 b.ne_zero
  simp only [ell, Units.val_mul]
  rw [rv0, rv1, euclideanNorm_smul, euclideanNorm_smul, det_mul, d2_val, det_fin_two_of, mul_zero, sub_zero, abs_mul, abs_mul,
    Real.log_mul ha (eu_single_vecMul_ne_zero 0 g), Real.log_mul hb (eu_single_vecMul_ne_zero 1 g), Real.log_mul (mul_ne_zero ha hb) (det_ne g),
    Real.log_mul ha hb]
  ring
theorem continuous_eu_single_vecMul (i : Fin 2) : Continuous fun g : GL (Fin 2) ℝ => eu ((Pi.single i 1 : Fin 2 → ℝ) ᵥ* g.val) := by
  unfold eu; fun_prop
theorem ell_cont : Continuous ell := by
  unfold ell
  refine (((continuous_eu_single_vecMul 0).log fun g => eu_single_vecMul_ne_zero 0 g).add ((continuous_eu_single_vecMul 1).log fun g => eu_single_vecMul_ne_zero 1 g)).sub
    ((Units.continuous_val.matrix_det.abs).log fun g => det_ne g)
def LogHeightProduct (x : AdelicGL2₂ F) : ℝ := Real.log (ht (Pi.single 0 1) x) + Real.log (ht (Pi.single 1 1) x) - lg (adelicDet x)
theorem hpos (i : Fin 2) (x : AdelicGL2₂ F) : 0 < ht (Pi.single i 1) x := CutoffInvariance.ht_pos (by simp) x
theorem Lc_cont : Continuous (LogHeightProduct (F := F)) := by
  unfold LogHeightProduct lg
  exact (((CutoffInvariance.ht_cont _).log fun x => (hpos 0 x).ne').add ((CutoffInvariance.ht_cont _).log fun x => (hpos 1 x).ne')).sub
    (AutomorphicRepresentationsGL.abDet_cont.log fun x => (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne')
theorem logHeightProduct_diagonal_mul [IsTotallyReal F] (x y : IdeleGroup₃ F) (z : AdelicGL2₂ F) : LogHeightProduct (dA x y * z) = LogHeightProduct z := by
  simp only [LogHeightProduct, ht0, ht1, AutomorphicRepresentationsGL.adelicDet_mul, detA_dA, logIdeleNorm_mul]
  unfold lg
  rw [Real.log_mul (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne' (hpos 0 z).ne', Real.log_mul (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne' (hpos 1 z).ne']
  ring
def FiniteLogHeightPart (g : FiniteAdelicGL2 F) : ℝ := Real.log (hF (Pi.single 0 1) g) + Real.log (hF (Pi.single 1 1) g) - Real.log (AutomorphicRepresentationsGL.abF (GeneralLinearGroup.det g))
theorem Lc_eq [IsTotallyReal F] (x : AdelicGL2₂ F) : LogHeightProduct x = ∑ w, ell (x.1.1 w) + FiniteLogHeightPart x.2 := by
  have p0 := CutoffInvariance.hF_pos (F := F) (ξ := Pi.single 0 1) (by simp) x.2
  have p1 := CutoffInvariance.hF_pos (F := F) (ξ := Pi.single 1 1) (by simp) x.2
  have pd := AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ (GeneralLinearGroup.det x.2)
  simp only [LogHeightProduct, FiniteLogHeightPart, ell, lg, ht_eq, hR, ideleNorm_eq_of_isTotallyReal, vr_pi_single]
  have d1 : ∀ w, ((adelicDet x).1.1 w : ℝ) = (x.1.1 w).val.det := fun w => rfl
  have d2 : (adelicDet x).2 = GeneralLinearGroup.det x.2 := rfl
  simp only [d1, d2]
  rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => eu_single_vecMul_ne_zero 0 _) p0.ne',
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => eu_single_vecMul_ne_zero 1 _) p1.ne',
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => det_ne _) pd.ne',
    Real.log_prod (fun w _ => eu_single_vecMul_ne_zero 0 _), Real.log_prod (fun w _ => eu_single_vecMul_ne_zero 1 _), Real.log_prod (fun w _ => det_ne _)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring
end QuaternionJacquetLanglands.DiagonalTorusHeights
end
end
section
open scoped ENNReal Topology Pointwise
open MeasureTheory Filter
open SimpleTraceFormula (TwistedOrbitalIntegral₂ ElementCentralizer qm LG IsTwoSidedHaarMeasure AutomorphicKernel IsTwistedConjProperMod QuotientIntegralExistence Inv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.ClassContributionLimits
theorem isClosed_centralizer_singleton₂ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (g : G) :
    IsClosed ((ElementCentralizer g : Subgroup G) : Set G) := by
  have : ((ElementCentralizer g : Subgroup G) : Set G) = {k : G | k * g = g * k} :=
    Set.ext fun k => Subgroup.mem_centralizer_singleton_iff
  rw [this]; exact isClosed_eq (continuous_mul_const g) (continuous_const_mul g)
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
instance locallyCompactGroup_centralizer (g : H) : LG (ElementCentralizer g) := LG.sub _ (isClosed_centralizer_singleton₂ g)
theorem emb (g : H) : Topology.IsClosedEmbedding (ElementCentralizer g).subtype := (isClosed_centralizer_singleton₂ g).isClosedEmbedding_subtypeVal
theorem conj_centralizer_mul_eq (δ : H) {t : H} (ht : t ∈ ElementCentralizer δ) (x : H) : (t * x)⁻¹ * δ * (t * x) = x⁻¹ * δ * x := by
  have := Subgroup.mem_centralizer_singleton_iff.1 ht
  calc _ = x⁻¹ * t⁻¹ * (δ * t) * x := by group
    _ = _ := by rw [← this]; group
theorem integrable_weighted_orbitalIntegrand (hQ : QuotientIntegralExistence) (μ : Measure H) [IsTwoSidedHaarMeasure μ] {δ : H} (ν : Measure (ElementCentralizer δ)) [IsTwoSidedHaarMeasure ν] (hp : IsTwistedConjProperMod (ElementCentralizer δ).subtype id δ)
    {φ : H → ℂ} (hφ : IsContinuousCompactSupport₈ φ) {W : H → ℝ} (hW : Continuous W) (hi : ∀ t ∈ ElementCentralizer δ, ∀ x, W (t * x) = W x) :
    Integrable (fun x => φ (x⁻¹ * δ * x) * W x) (qm (ElementCentralizer δ).subtype ν μ) := by
  have c : Continuous fun x => φ (x⁻¹ * δ * x) * W x := (hφ.1.comp (by fun_prop)).mul (by fun_prop)
  have iv : Inv (ElementCentralizer δ).subtype fun x => φ (x⁻¹ * δ * x) * W x := fun t x => by
    simp only [Subgroup.coe_subtype, conj_centralizer_mul_eq δ t.2, hi _ t.2]
  obtain ⟨Ω, hΩ, h⟩ := hp _ hφ.2
  have h' : ∀ x, φ (x⁻¹ * δ * x) * W x ≠ 0 → ∃ t, ∃ q ∈ Ω, x = (ElementCentralizer δ).subtype t * q := fun x hx =>
    h x (subset_tsupport _ (left_ne_zero_of_mul hx))
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn c.continuousOn
  refine (hQ _ H ν μ _ (emb δ)).2.2.1 _ c.measurable iv ⟨max C 0, fun x => ?_⟩ ⟨Ω, hΩ, h'⟩
  by_cases hx : φ (x⁻¹ * δ * x) * W x = 0
  · simp only [hx, norm_zero, le_max_right]
  · obtain ⟨t, q, hq, rfl⟩ := h' x hx
    exact (congrArg norm (iv t q)).trans_le ((hC q hq).trans (le_max_left _ _))
theorem integrable_orbitalIntegrand_quotient (hQ : QuotientIntegralExistence) (μ : Measure H) [IsTwoSidedHaarMeasure μ] {δ : H} (ν : Measure (ElementCentralizer δ)) [IsTwoSidedHaarMeasure ν] (hp : IsTwistedConjProperMod (ElementCentralizer δ).subtype id δ)
    {φ : H → ℂ} (hφ : IsContinuousCompactSupport₈ φ) : Integrable (fun x => φ (x⁻¹ * δ * x)) (qm (ElementCentralizer δ).subtype ν μ) := by
  simpa using integrable_weighted_orbitalIntegrand hQ μ ν hp hφ (W := fun _ => 1) continuous_const fun _ _ _ => rfl
theorem cc_sum {X J : Type} [TopologicalSpace X] [Fintype J] {φ : J → X → ℂ} (h : ∀ j, IsContinuousCompactSupport₈ (φ j)) : IsContinuousCompactSupport₈ (∑ j, φ j) := by
  classical
  refine Finset.sum_induction _ IsContinuousCompactSupport₈ (fun a b ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩)
    ⟨continuous_zero, HasCompactSupport.zero⟩ fun j _ => h j
theorem orbitalIntegral_sum (hQ : QuotientIntegralExistence) (μ : Measure H) [IsTwoSidedHaarMeasure μ] {δ : H} (ν : Measure (ElementCentralizer δ)) [IsTwoSidedHaarMeasure ν] (hp : IsTwistedConjProperMod (ElementCentralizer δ).subtype id δ)
    {J : Type} [Fintype J] {φ : J → H → ℂ} (hφ : ∀ j, IsContinuousCompactSupport₈ (φ j)) :
    TwistedOrbitalIntegral₂ (ElementCentralizer δ).subtype ν μ id δ (∑ j, φ j) = ∑ j, TwistedOrbitalIntegral₂ (ElementCentralizer δ).subtype ν μ id δ (φ j) := by
  simp only [TwistedOrbitalIntegral₂, id, Finset.sum_apply]
  exact integral_finsetSum _ fun j _ => integrable_orbitalIntegrand_quotient hQ μ ν hp (hφ j)
def Cl (W : ℝ → H → ℝ) (φ : H → ℂ) (μ : Measure H) (Γ : Subgroup H) (δ : H) (c : ℂ) : Prop :=
  ∃ (ν : Measure (ElementCentralizer δ)) (_ : IsTwoSidedHaarMeasure ν) (E : Set (ElementCentralizer δ)), IsFundamentalDomain (Γ.subgroupOf (ElementCentralizer δ)) E ν ∧
    (∀ᶠ T in atTop, ∫⁻ x, ‖φ (x⁻¹ * δ * x)‖ₑ * ∫⁻ t in E, ENNReal.ofReal (W T (t.1 * x)) ∂ν
      ∂qm (ElementCentralizer δ).subtype ν μ < ⊤) ∧
    Tendsto (fun T => ∫ x, φ (x⁻¹ * δ * x) * (∫ t in E, W T (t.1 * x) ∂ν : ℝ) ∂qm (ElementCentralizer δ).subtype ν μ) atTop (𝓝 c)
def IsCutoffFamily (W : ℝ → H → ℝ) (Γ : Subgroup H) : Prop := (∀ T, Measurable (W T) ∧ (∀ x, 0 ≤ W T x ∧ W T x ≤ 1) ∧
  ∀ γ ∈ Γ, ∀ x, W T (γ * x) = W T x) ∧ ∀ x, ∀ᶠ T in atTop, W T x = 1
theorem lim (hG : WeightedGeometricSide) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (Γ : Subgroup H) [Countable Γ] {D : Set H}
    (hD : IsFundamentalDomain Γ D μ) {φ : H → ℂ} (hφ : Measurable φ) {W : ℝ → H → ℝ} (hW : IsCutoffFamily W Γ)
    (hl : Tendsto (fun T => ∫ x in D, W T x * AutomorphicKernel Γ φ x x ∂μ) atTop (𝓝 (∫ x in D, AutomorphicKernel Γ φ x x ∂μ)))
    {ι : Type} [Fintype ι] (δ : ι → H) (c : ι → ℂ) (h1 : ∀ k, δ k ∈ Γ ∧ Cl W φ μ Γ (δ k) (c k))
    (h2 : ∀ k k', ∀ b ∈ Γ, b⁻¹ * δ k * b = δ k' → k = k')
    (h3 : ∀ γ ∈ Γ, ∀ x, φ (x⁻¹ * γ * x) ≠ 0 → ∃ k, ∃ b ∈ Γ, γ = b⁻¹ * δ k * b) :
    ∫ x in D, AutomorphicKernel Γ φ x x ∂μ = ∑ k, c k := by
  choose ν uh E fd fi te using fun k => (h1 k).2
  refine tendsto_nhds_unique hl ((tendsto_finsetSum _ fun k _ => te k).congr' ?_)
  filter_upwards [eventually_all.2 fi] with T hT
  exact (hG H μ Γ D hD φ (W T) hφ (hW.1 T).1 (fun x => ((hW.1 T).2.1 x).1) (hW.1 T).2.2 ι (fun k => ElementCentralizer (δ k)) ν E δ
    (fun k => ⟨isClosed_centralizer_singleton₂ _, fd k, (h1 k).1, rfl, hT k⟩) h2 h3).symm
theorem lhs (μ : Measure H) (Γ : Subgroup H) [Countable Γ] {D : Set H} (hD : μ D < ⊤) {φ : H → ℂ} (hφ : Measurable φ)
    {W : ℝ → H → ℝ} (hW : IsCutoffFamily W Γ) {C : ℝ} (hC : ∀ x, ‖AutomorphicKernel Γ φ x x‖ ≤ C) :
    Tendsto (fun T => ∫ x in D, W T x * AutomorphicKernel Γ φ x x ∂μ) atTop (𝓝 (∫ x in D, AutomorphicKernel Γ φ x x ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hD⟩
  have m : Measurable fun x => AutomorphicKernel Γ φ x x := Measurable.tsum fun δ => hφ.comp (by fun_prop)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) (.of_forall fun T => ?_)
    (.of_forall fun T => .of_forall fun x => ?_) (integrable_const _) (.of_forall fun x => ?_)
  · exact ((Complex.measurable_ofReal.comp (hW.1 T).1).mul m).aestronglyMeasurable
  · have := (hW.1 T).2.1 x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg this.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) this.2).trans (hC x)
  · exact tendsto_const_nhds.congr' ((hW.2 x).mono fun T h => by simp [h])
theorem ell (μ : Measure H) [IsTwoSidedHaarMeasure μ] {Γ : Subgroup H} {φ : H → ℂ} {W : ℝ → H → ℝ} (hW : IsCutoffFamily W Γ) {δ : H}
    (ν : Measure (ElementCentralizer δ)) [uh : IsTwoSidedHaarMeasure ν] {E : Set (ElementCentralizer δ)} (fd : IsFundamentalDomain (Γ.subgroupOf (ElementCentralizer δ)) E ν)
    (hE : ν E < ⊤) (hi : Integrable (fun x => φ (x⁻¹ * δ * x)) (qm (ElementCentralizer δ).subtype ν μ)) :
    Cl W φ μ Γ δ (ν.real E * TwistedOrbitalIntegral₂ (ElementCentralizer δ).subtype ν μ id δ φ) := by
  have : IsFiniteMeasure (ν.restrict E) := ⟨by simpa using hE⟩
  refine ⟨ν, uh, E, fd, .of_forall fun T => ?_, ?_⟩
  · refine lt_of_le_of_lt (lintegral_mono fun x => mul_le_mul_right (b := _) (c := ν E) ?_ _) ?_
    · refine (lintegral_mono fun t => ENNReal.ofReal_le_one.2 ((hW.1 T).2.1 _).2).trans (by simp)
    · rw [lintegral_mul_const' _ _ hE.ne]
      exact ENNReal.mul_lt_top hi.2 hE
  · have b : ∀ T x, ‖∫ t in E, W T (t.1 * x) ∂ν‖ ≤ ν.real E := fun T x => by
      have := norm_integral_le_of_norm_le_const (μ := ν.restrict E) (f := fun t => W T (t.1 * x)) (C := 1)
        (.of_forall fun t => by rw [Real.norm_of_nonneg ((hW.1 T).2.1 _).1]; exact ((hW.1 T).2.1 _).2)
      simpa using this
    rw [TwistedOrbitalIntegral₂, mul_comm, ← integral_mul_const]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ (x⁻¹ * δ * x)‖ * ν.real E)
      (.of_forall fun T => hi.1.mul ?_) (.of_forall fun T => .of_forall fun x => ?_) (hi.norm.mul_const _)
      (.of_forall fun x => Tendsto.const_mul _ (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_))
    · have m : Measurable fun p : H × ElementCentralizer δ => W T (p.2.1 * p.1) := (hW.1 T).1.comp (by fun_prop)
      exact (Complex.measurable_ofReal.comp
        (m.stronglyMeasurable.integral_prod_right' (ν := ν.restrict E)).measurable).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (b T x) (norm_nonneg _)
    · have : ν.real E = ∫ _ in E, (1 : ℝ) ∂ν := by simp
      rw [this]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun T => ?_)
        (.of_forall fun T => .of_forall fun t => ?_) (integrable_const _) (.of_forall fun t => ?_)
      · exact ((hW.1 T).1.comp (by fun_prop)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg ((hW.1 T).2.1 _).1]; exact ((hW.1 T).2.1 _).2
      · exact tendsto_const_nhds.congr' ((hW.2 _).mono fun T h => h.symm)
theorem spl (hQ : QuotientIntegralExistence) (μ : Measure H) [IsTwoSidedHaarMeasure μ] {Γ : Subgroup H} {J : Type} [Fintype J] {φ : J → H → ℂ}
    (hφ : ∀ j, IsContinuousCompactSupport₈ (φ j)) {W : ℝ → H → ℝ} (hW : IsCutoffFamily W Γ) {δ : H}
    (ν : Measure (ElementCentralizer δ)) [uh : IsTwoSidedHaarMeasure ν] {E : Set (ElementCentralizer δ)} (fd : IsFundamentalDomain (Γ.subgroupOf (ElementCentralizer δ)) E ν)
    (hp : IsTwistedConjProperMod (ElementCentralizer δ).subtype id δ) (P₁ P₂ : (H → ℝ) → Prop)
    (hv : ∀ j (V : H → ℝ), Continuous V → (∀ t ∈ ElementCentralizer δ, ∀ x, V (t * x) = V x) → P₁ V ∨ P₂ V →
      ∫ x, φ j (x⁻¹ * δ * x) * V x ∂qm (ElementCentralizer δ).subtype ν μ = 0)
    (hc : ∀ Ω, IsCompact Ω → ∀ᶠ T in atTop, ∃ W₁ W₂ : H → ℝ, Continuous W₁ ∧ Continuous W₂ ∧
      (∀ t ∈ ElementCentralizer δ, ∀ x, W₁ (t * x) = W₁ x ∧ W₂ (t * x) = W₂ x) ∧ P₁ W₁ ∧ P₂ W₂ ∧ ∀ t ∈ ElementCentralizer δ, ∀ y ∈ Ω, 0 ≤ W₁ y + W₂ y ∧
      ∫⁻ s in E, ENNReal.ofReal (W T (s.1 * (t * y))) ∂ν = ENNReal.ofReal (W₁ y + W₂ y)) :
    Cl W (∑ j, φ j) μ Γ δ 0 := by
  obtain ⟨Ω, hΩ, h⟩ := hp _ (cc_sum hφ).2
  have key : ∀ᶠ T in atTop, (∫⁻ x, ‖(∑ j, φ j) (x⁻¹ * δ * x)‖ₑ * ∫⁻ t in E, ENNReal.ofReal (W T (t.1 * x)) ∂ν
      ∂qm (ElementCentralizer δ).subtype ν μ < ⊤) ∧
      ∫ x, (∑ j, φ j) (x⁻¹ * δ * x) * (∫ t in E, W T (t.1 * x) ∂ν : ℝ) ∂qm (ElementCentralizer δ).subtype ν μ = 0 := by
    filter_upwards [hc Ω hΩ] with T ⟨W₁, W₂, c1, c2, iv, p1, p2, he⟩
    have e : ∀ x, (∑ j, φ j) (x⁻¹ * δ * x) ≠ 0 → 0 ≤ W₁ x + W₂ x ∧
        ∫⁻ s in E, ENNReal.ofReal (W T (s.1 * x)) ∂ν = ENNReal.ofReal (W₁ x + W₂ x) := fun x hx => by
      obtain ⟨t, y, hy, rfl⟩ := h x (subset_tsupport _ hx)
      simp only [Subgroup.coe_subtype, (iv _ t.2 y).1, (iv _ t.2 y).2]
      exact he _ t.2 y hy
    constructor
    · have := (integrable_weighted_orbitalIntegrand hQ μ ν hp (cc_sum hφ) (c1.add c2) fun t ht x => by
        simp only [Pi.add_apply, (iv t ht x).1, (iv t ht x).2]).2
      refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) this
      by_cases hx : (∑ j, φ j) (x⁻¹ * δ * x) = 0
      · simp only [hx, enorm_zero, zero_mul]
      · rw [(e x hx).2, enorm_mul, ← Real.enorm_eq_ofReal (e x hx).1]
        congr 1
        simp only [enorm, Complex.nnnorm_real, Pi.add_apply]
    · have i1 := fun j => integrable_weighted_orbitalIntegrand hQ μ ν hp (hφ j) c1 fun t ht x => (iv t ht x).1
      have i2 := fun j => integrable_weighted_orbitalIntegrand hQ μ ν hp (hφ j) c2 fun t ht x => (iv t ht x).2
      have e2 : ∀ x, (∑ j, φ j) (x⁻¹ * δ * x) * (∫ t in E, W T (t.1 * x) ∂ν : ℝ) =
          ∑ j, (φ j (x⁻¹ * δ * x) * W₁ x + φ j (x⁻¹ * δ * x) * W₂ x) := fun x => by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← mul_add, ← Finset.sum_apply]
        by_cases hx : (∑ j, φ j) (x⁻¹ * δ * x) = 0
        · simp only [hx, zero_mul]
        · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun t => ((hW.1 T).2.1 _).1)
            ((hW.1 T).1.comp (by fun_prop)).aestronglyMeasurable, (e x hx).2, ENNReal.toReal_ofReal (e x hx).1]
          push_cast; rfl
      simp only [e2]
      rw [integral_finsetSum _ fun j _ => (show Integrable (fun x => φ j (x⁻¹ * δ * x) * W₁ x + φ j (x⁻¹ * δ * x) * W₂ x) _ from (i1 j).add (i2 j))]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_add (i1 j) (i2 j), hv j _ c1 (fun t ht x => (iv t ht x).1) (.inl p1),
        hv j _ c2 (fun t ht x => (iv t ht x).2) (.inr p2), add_zero]
  exact ⟨ν, uh, E, fd, key.mono fun T h => h.1, tendsto_const_nhds.congr' (key.mono fun T h => h.2.symm)⟩
end QuaternionJacquetLanglands.ClassContributionLimits
end
end
section
open scoped ENNReal Topology Pointwise
open MeasureTheory Filter
open SimpleTraceFormula (TwistedOrbitalIntegral₂ ElementCentralizer qm LG IsTwoSidedHaarMeasure AutomorphicKernel IsTwistedConjProperMod QuotientIntegralExistence Inv CptMod)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.ClassContributionLimits
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
theorem mem_centralizer_of_conj_eq {δ l : H} (h : l⁻¹ * δ * l = δ) : l ∈ ElementCentralizer δ :=
  Subgroup.mem_centralizer_singleton_iff.2 (by
    calc l * δ = l * (l⁻¹ * δ * l) := by rw [h]
      _ = δ * l := by group)
theorem centralizer_mul_central {g c : H} (hc : ∀ x, c * x = x * c) : ElementCentralizer (g * c) = ElementCentralizer g := by
  ext t
  simp only [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have : t * g * c = g * t * c := by rw [mul_assoc, h, mul_assoc, hc t, ← mul_assoc]
    exact mul_right_cancel this
  · intro h
    rw [← mul_assoc, h, mul_assoc, mul_assoc, hc t]
theorem cc1 {Γ : Subgroup H} (fin : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ : Set H).Finite) {Q₀ : Set H}
    (cQ : IsCompact Q₀) (cov : ∀ x, ∃ γ ∈ Γ, ∃ q ∈ Q₀, x = γ * q) {δ : H} (hδ : δ ∈ Γ) {Q : Set H} (hQ : IsCompact Q) :
    ∃ C, IsCompact C ∧ ∀ x, x⁻¹ * δ * x ∈ Q → ∃ l ∈ Γ, l ∈ ElementCentralizer δ ∧ l⁻¹ * x ∈ C := by
  classical
  have hF := fin _ ((cQ.mul hQ).mul cQ.inv)
  let g : H → H := fun s => if h : ∃ b ∈ Γ, b⁻¹ * δ * b = s then h.choose else 1
  refine ⟨(g '' ((Q₀ * Q * Q₀⁻¹) ∩ Γ)) * Q₀, (hF.image g).isCompact.mul cQ, fun x hx => ?_⟩
  obtain ⟨γ, hγ, q, hq, rfl⟩ := cov x
  have ex : ∃ b ∈ Γ, b⁻¹ * δ * b = γ⁻¹ * δ * γ := ⟨γ, hγ, rfl⟩
  have gs : g (γ⁻¹ * δ * γ) = ex.choose := dif_pos ex
  obtain ⟨hb, e⟩ := ex.choose_spec
  rw [← gs] at hb e
  have sm : γ⁻¹ * δ * γ ∈ Q₀ * Q * Q₀⁻¹ := by
    refine ⟨q * ((γ * q)⁻¹ * δ * (γ * q)), Set.mul_mem_mul hq hx, q⁻¹, Set.inv_mem_inv.2 (by simpa using hq), ?_⟩
    group
  have sΓ : γ⁻¹ * δ * γ ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) hδ) hγ
  have hm : g (γ⁻¹ * δ * γ) ∈ g '' ((Q₀ * Q * Q₀⁻¹) ∩ Γ) := ⟨_, ⟨sm, sΓ⟩, rfl⟩
  generalize g (γ⁻¹ * δ * γ) = b at hb e hm
  refine ⟨γ * b⁻¹, Γ.mul_mem hγ (Γ.inv_mem hb), mem_centralizer_of_conj_eq ?_, ?_⟩
  · calc (γ * b⁻¹)⁻¹ * δ * (γ * b⁻¹) = b * (b⁻¹ * δ * b) * b⁻¹ := by rw [e]; group
      _ = δ := by group
  · exact ⟨b, hm, q, hq, by group⟩
theorem prp_Cz_of_cocompact {Γ : Subgroup H} (fin : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ : Set H).Finite) {Q₀ : Set H}
    (cQ : IsCompact Q₀) (cov : ∀ x, ∃ γ ∈ Γ, ∃ q ∈ Q₀, x = γ * q) {δ : H} (hδ : δ ∈ Γ) : IsTwistedConjProperMod (ElementCentralizer δ).subtype id δ :=
  fun Q hQ => by
    obtain ⟨C, hC, h⟩ := cc1 fin cQ cov hδ hQ
    exact ⟨C, hC, fun x hx => by
      obtain ⟨l, -, hl, hx⟩ := h x hx
      exact ⟨⟨l, hl⟩, _, hx, by simp⟩⟩
theorem cc_fd {Γ : Subgroup H} [Countable Γ] (fin : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ : Set H).Finite) {Q₀ : Set H}
    (cQ : IsCompact Q₀) (cov : ∀ x, ∃ γ ∈ Γ, ∃ q ∈ Q₀, x = γ * q) {δ : H} (hδ : δ ∈ Γ) :
    ∃ E : Set (ElementCentralizer δ), (∃ K, IsCompact K ∧ E ⊆ K) ∧ ∀ ν, IsFundamentalDomain (Γ.subgroupOf (ElementCentralizer δ)) E ν := by
  obtain ⟨C, hC, h⟩ := cc1 fin cQ cov hδ (isCompact_singleton (x := δ))
  have cK : IsCompact ((ElementCentralizer δ).subtype ⁻¹' C) := (emb δ).isCompact_preimage hC
  have : Countable (Γ.subgroupOf (ElementCentralizer δ)) := by
    have : Function.Injective fun x : Γ.subgroupOf (ElementCentralizer δ) => (⟨x.1.1, x.2⟩ : Γ) := fun x y e =>
      by have := congrArg Subtype.val e; exact Subtype.ext (Subtype.ext this)
    exact this.countable
  have : DiscreteTopology (Γ.subgroupOf (ElementCentralizer δ)) := by
    refine SymplecticTransfer.disc_of_inter fun K hK => ?_
    have := (fin _ (hK.image continuous_subtype_val)).preimage (f := fun x : ElementCentralizer δ => x.1) Subtype.val_injective.injOn
    exact this.subset fun x ⟨h1, h2⟩ => ⟨⟨x, h1, rfl⟩, h2⟩
  obtain ⟨E, -, hE, fd⟩ := UnitaryTraceComparison.AdelicTopologyLemmas.exists_fd (Γ.subgroupOf (ElementCentralizer δ)) cK.isClosed.measurableSet (fun u => by
    obtain ⟨l, hl, hl', hu⟩ := h u.1 (by
      rw [Set.mem_singleton_iff, mul_assoc, ← Subgroup.mem_centralizer_singleton_iff.1 u.2, inv_mul_cancel_left])
    exact ⟨⟨l, hl'⟩⁻¹, Subgroup.inv_mem _ hl, by simpa using hu⟩)
  exact ⟨E, ⟨_, cK, hE⟩, fd⟩
section lat
variable {R : Type} [Group R] (r : R →* H) {a : H} (ca : ∀ x, a * x = x * a) {Γ : Subgroup H}
  (hr : ∀ y, r y ∈ Γ) (ha : a ∈ Γ) (hΓ : ∀ g, g ∈ Γ ↔ ∃! p : R × ℤ, g = r p.1 * a ^ p.2)
include ca in
theorem conj_mul_zpow_eq (b x : R) (m k : ℤ) : (r b * a ^ m)⁻¹ * (r x * a ^ k) * (r b * a ^ m) = r (b⁻¹ * x * b) * a ^ k := by
  have c : ∀ (n : ℤ) y, a ^ n * y = y * a ^ n := fun n y => ((Commute.zpow_left (ca y) n)).eq
  have key : ∀ y, (a ^ m)⁻¹ * y * a ^ m = y := fun y => by rw [mul_assoc, ← c m, inv_mul_cancel_left]
  calc _ = (a ^ m)⁻¹ * ((r b)⁻¹ * r x * (a ^ k * r b)) * a ^ m := by group
    _ = _ := by rw [key, c k, map_mul, map_mul, map_inv]; group
include ca hr ha hΓ in
theorem isConj_and_eq_of_conj_mul_zpow {x x' : R} {k k' : ℤ} {b : H} (hb : b ∈ Γ) (e : b⁻¹ * (r x * a ^ k) * b = r x' * a ^ k') :
    (∃ g, g⁻¹ * x * g = x') ∧ k = k' := by
  obtain ⟨⟨g, m⟩, rfl, -⟩ := (hΓ b).1 hb
  rw [conj_mul_zpow_eq r ca] at e
  have hm : r x' * a ^ k' ∈ Γ := Γ.mul_mem (hr _) (Γ.zpow_mem ha _)
  have := ((hΓ _).1 hm).unique (y₁ := (g⁻¹ * x * g, k)) (y₂ := (x', k')) e.symm rfl
  simp only [Prod.mk.injEq] at this
  exact ⟨⟨g, this.1⟩, this.2⟩
end lat
end QuaternionJacquetLanglands.ClassContributionLimits
end
end
section
open scoped ENNReal Topology NumberField
open MeasureTheory Filter Matrix Polynomial NumberField
open SimpleTraceFormula (TwistedOrbitalIntegral₂ ElementCentralizer qm LG IsTwoSidedHaarMeasure AutomorphicKernel IsTwistedConjProperMod QuotientIntegralExistence Inv IsLocallyConstantCompactSupport₂ cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.ClassContributionLimits
variable {F : Type} [Field F] [NumberField F]
theorem charpoly_diagonalUnit (a b : Fˣ) : (diagonalUnit₄ a b).val.charpoly = X ^ 2 - C ((a : F) + b) * X + C ((a : F) * b) := by
  rw [charpoly_fin_two]; simp [diagonalUnit₄, trace_fin_two, det_fin_two]
theorem split (γ : GL (Fin 2) F) (hs : γ.val.charpoly.Separable) (hi : ¬ Irreducible γ.val.charpoly) :
    ∃ a b : Fˣ, a ≠ b ∧ (diagonalUnit₄ a b).val.charpoly = γ.val.charpoly := by
  have hm := Matrix.charpoly_monic γ.val
  have hd : γ.val.charpoly.natDegree = 2 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)] at hi
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hi
  have hr := (mem_roots hm.ne_zero).1 ha
  have hP := charpoly_fin_two γ.val
  set t := γ.val.trace
  set d := γ.val.det
  have ev : a ^ 2 - t * a + d = 0 := by
    have := hr.eq_zero; rw [hP] at this; simpa using this
  have d0 : d ≠ 0 := γ.isUnit.map (Matrix.detMonoidHom) |>.ne_zero
  have a0 : a ≠ 0 := fun h => d0 (by rw [h] at ev; simpa using ev)
  have ab : a * (t - a) = d := by linear_combination -ev
  have b0 : t - a ≠ 0 := fun h => d0 (by rw [← ab, h, mul_zero])
  refine ⟨Units.mk0 a a0, Units.mk0 (t - a) b0, fun h => ?_, ?_⟩
  · have e : a = t - a := congrArg Units.val h
    have sq : γ.val.charpoly = (X - C a) * (X - C a) := by
      have ht : C t = C a + C a := by rw [← map_add]; congr 1; linear_combination -e
      have hd' : C d = C a * C a := by rw [← ab, ← e, map_mul]
      rw [hP, ht, hd']; ring
    exact Polynomial.not_isUnit_X_sub_C a (hs.squarefree _ ⟨1, by rw [sq, mul_one]⟩)
  · rw [charpoly_diagonalUnit, hP]; simp only [Units.val_mk0, ab]; ring_nf
theorem pair_cc (hS : RealGL2BasicProperties) {t : Bool → RealGL2 → ℂ} (h : IsPair t) (b : Bool) : IsContinuousCompactSupport₈ (t b) := by
  obtain ⟨G, hG, e⟩ := h; rw [e]; exact (hS.2.2.2.1 G hG b).cc
theorem emptyCP [IsTotallyReal F] : IsEmpty (CP F) :=
  ⟨fun w => (InfinitePlace.not_isComplex_iff_isReal.2 (IsTotallyReal.isReal w.1)) w.2⟩
theorem continuous_compactSupport_pureTensor [IsTotallyReal F] {a : RP F → RealGL2 → ℂ} {f : FiniteAdelicGL2 F → ℂ} (ha : ∀ w, IsContinuousCompactSupport₈ (a w)) (hf : IsLocallyConstantCompactSupport₂ f) :
    IsContinuousCompactSupport₈ (tn a f) := by
  have := emptyCP (F := F)
  refine ⟨continuous_finsetProd _ (fun w _ => (ha w).1.comp ((continuous_apply w).comp
    (continuous_fst.comp continuous_fst))) |>.mul (hf.1.continuous.comp continuous_snd), ?_⟩
  refine HasCompactSupport.intro (K := ((Set.univ.pi fun w => tsupport (a w)) ×ˢ Set.univ) ×ˢ tsupport f)
    (((isCompact_univ_pi fun w => (ha w).2).prod (Set.subsingleton_of_subsingleton.isCompact)).prod hf.2)
    fun g hg => ?_
  simp only [Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, and_true, not_and_or, not_forall] at hg
  rcases hg with ⟨w, hw⟩ | hg
  · simp only [tn]; rw [Finset.prod_eq_zero (Finset.mem_univ w) (image_eq_zero_of_notMem_tsupport (f := a w) hw), zero_mul]
  · simp only [tn]; rw [image_eq_zero_of_notMem_tsupport hg, mul_zero]
theorem continuous_compactSupport_quaternionPureTensor {a : RP F → ℝ → ℂ} {f : FiniteAdelicGL2 F → ℂ} (ha : ∀ w, IsContinuousCompactSupport₈ (a w)) (hf : IsLocallyConstantCompactSupport₂ f) : IsContinuousCompactSupport₈ (quaternionPureTensor a f) := by
  refine ⟨continuous_finsetProd _ (fun w _ => (ha w).1.comp ((continuous_apply w).comp
    (continuous_toAdd.comp continuous_fst))) |>.mul (hf.1.continuous.comp continuous_snd), ?_⟩
  refine HasCompactSupport.intro (K := (Multiplicative.ofAdd '' Set.univ.pi fun w => tsupport (a w)) ×ˢ tsupport f)
    (((isCompact_univ_pi fun w => (ha w).2).image continuous_ofAdd).prod hf.2) fun g hg => ?_
  rw [Set.mem_prod, not_and_or] at hg
  rcases hg with hg | hg
  · have : g.1.toAdd ∉ Set.univ.pi fun w => tsupport (a w) := fun h => hg ⟨_, h, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at this
    obtain ⟨w, hw⟩ := this
    simp only [quaternionPureTensor]; rw [Finset.prod_eq_zero (Finset.mem_univ w) (image_eq_zero_of_notMem_tsupport (f := a w) hw), zero_mul]
  · simp only [quaternionPureTensor]; rw [image_eq_zero_of_notMem_tsupport hg, mul_zero]
theorem continuous_compactSupport_mt_of_isPair (hS : RealGL2BasicProperties) {t : Bool → RealGL2 → ℂ} (h : IsPair t) (κ : ℝ) : IsContinuousCompactSupport₈ (mt κ t) := by
  obtain ⟨G, hG, e⟩ := h
  have hA := (hS.2.2.2.2.2.2.2.2.1 (t false) _ _ (e false ▸ hS.2.2.2.1 G hG false)).2
  have hk := hA.2.image continuous_snd
  have c : Continuous (mass (t false)) := by
    refine continuousOn_univ.1 (continuousOn_integral_of_compact_support hk ?_ ?_)
    · exact (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp continuous_snd)).mul hA.1 |>.continuousOn
    · intro s r _ hr
      rw [image_eq_zero_of_notMem_tsupport (f := fun x : ℝ × ℝ => AbelTransform₂ (t false) x.1 x.2) (x := (s, r))
        fun h => hr ⟨_, h, rfl⟩, mul_zero]
  refine ⟨continuous_const.mul c, HasCompactSupport.mul_left ?_⟩
  refine HasCompactSupport.intro (hA.2.image continuous_fst) fun s hs => ?_
  have z : ∀ r, (Real.cosh r : ℂ) * AbelTransform₂ (t false) s r = 0 := fun r => by
    rw [image_eq_zero_of_notMem_tsupport (f := fun x : ℝ × ℝ => AbelTransform₂ (t false) x.1 x.2) (x := (s, r))
      fun h => hs ⟨_, h, rfl⟩, mul_zero]
  simp only [mass, z, integral_zero]
end QuaternionJacquetLanglands.ClassContributionLimits
end
end
section
open scoped ENNReal Topology NumberField SimpleTraceFormula
open MeasureTheory Filter Matrix Polynomial NumberField
open SimpleTraceFormula (TwistedOrbitalIntegral₂ ElementCentralizer qm LG IsTwoSidedHaarMeasure AutomorphicKernel IsTwistedConjProperMod QuotientIntegralExistence Inv IsLocallyConstantCompactSupport₂ cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.ClassContributionLimits
variable {F : Type} [Field F] [NumberField F]
def Φ {J : Type} [Fintype J] (t : J → RP F → Bool → RealGL2 → ℂ) (f : J → FiniteAdelicGL2 F → ℂ) : AdelicGL2₂ F → ℂ :=
  ∑ j, tn (fun w => t j w true - t j w false) (f j)
theorem pcc (hS : RealGL2BasicProperties) {t : Bool → RealGL2 → ℂ} (h : IsPair t) : IsContinuousCompactSupport₈ (t true - t false) :=
  ⟨(pair_cc hS h true).1.sub (pair_cc hS h false).1, (pair_cc hS h true).2.sub (pair_cc hS h false).2⟩
theorem Φ_cc [IsTotallyReal F] (hS : RealGL2BasicProperties) {J : Type} [Fintype J] {t : J → RP F → Bool → RealGL2 → ℂ} {f : J → FiniteAdelicGL2 F → ℂ}
    (h : ∀ j, (∀ w, IsPair (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j)) (j : J) : IsContinuousCompactSupport₈ (tn (fun w => t j w true - t j w false) (f j)) :=
  continuous_compactSupport_pureTensor (fun w => pcc hS ((h j).1 w)) (h j).2
theorem cu (h0 : CutoffBasicProperties) [IsTotallyReal F] [LG (AdelicGL2₂ F)] : IsCutoffFamily (fun T => cut (F := F) T) (ΓA F) := by
  refine ⟨fun T => ⟨(h0 F).1 T |>.1, fun x => ?_, (h0 F).1 T |>.2⟩, (h0 F).2.1⟩
  show 0 ≤ cut T x ∧ cut T x ≤ 1
  unfold cut; split_ifs <;> norm_num
theorem scA_log_two_zpow_mul_comm (k : ℤ) (x : AdelicGL2₂ F) : scA (aI (Real.log 2)) ^ k * x = x * scA (aI (Real.log 2)) ^ k :=
  (SimpleTraceFormula.ConjugacyClassInvariants.comm_a _ k x).eq
theorem Cz_el_eq_Cz_ratG [LG (AdelicGL2₂ F)] (γ : GL (Fin 2) F) (k : ℤ) : ElementCentralizer (el γ k) = ElementCentralizer (rationalToAdelicGL₄ F _ γ) := centralizer_mul_central (scA_log_two_zpow_mul_comm k)
theorem charpoly_dia (a b : Fˣ) : (diagonalUnit₄ a b).val.charpoly = (X - C (a : F)) * (X - C (b : F)) := by
  rw [charpoly_diagonalUnit]; simp only [map_add, map_mul]; ring
theorem not_irreducible_charpoly_dia_map (a b : Fˣ) (w : RP F) : ¬ Irreducible ((diagonalUnit₄ a b).val.charpoly.map (AutomorphicRepresentationsGL.reE w)) := fun h => by
  simp only [charpoly_dia, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at h
  rcases h.isUnit_or_isUnit rfl with h | h <;> exact Polynomial.not_isUnit_X_sub_C _ h
theorem prp_mul_central {T H : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [Group H] [MeasurableSpace H]
    [TopologicalSpace H] [IsTopologicalGroup H] {i : T →* H} {g c : H} (hc : ∀ x, c * x = x * c) (h : IsTwistedConjProperMod i id g) :
    IsTwistedConjProperMod i id (g * c) := fun Q hQ => by
  obtain ⟨C, hC, hh⟩ := h (Q.image (· * c⁻¹)) (hQ.image (continuous_mul_const _))
  refine ⟨C, hC, fun x hx => hh x ⟨_, hx, ?_⟩⟩
  simp only [id]
  rw [show x⁻¹ * (g * c) * x = x⁻¹ * g * x * c by rw [← mul_assoc x⁻¹ g c, mul_assoc (x⁻¹ * g) c x, hc x, ← mul_assoc]]
  group
theorem cnt_sub {H : Type} [Group H] (Γ A : Subgroup H) [Countable Γ] : Countable (Γ.subgroupOf A) := by
  have : Function.Injective fun x : Γ.subgroupOf A => (⟨x.1.1, x.2⟩ : Γ) := fun x y e => by
    have := congrArg Subtype.val e; exact Subtype.ext (Subtype.ext this)
  exact this.countable
theorem cls_irr (hAP : SimpleTraceFormula.AdelicToriProperties) (h0 : CutoffBasicProperties) (hV : RealSplitClassVanishing) (hQ : QuotientIntegralExistence) (hS : RealGL2BasicProperties) [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)]
    (μ : Measure (AdelicGL2₂ F)) [IsTwoSidedHaarMeasure μ] {J : Type} [Fintype J] {t : J → RP F → Bool → RealGL2 → ℂ} {f : J → FiniteAdelicGL2 F → ℂ}
    (h : ∀ j, (∀ w, IsPair (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j)) (γ : GL (Fin 2) F) (k : ℤ) (hi : Irreducible γ.val.charpoly) :
    ∃ c, Cl (fun T => cut (F := F) T) (Φ t f) μ (ΓA F) (el γ k) c ∧
      ((∀ w, Irreducible (γ.val.charpoly.map (AutomorphicRepresentationsGL.reE w))) → ∃ (ν : Measure (ElementCentralizer (el γ k))) (E : Set (ElementCentralizer (el γ k))),
        IsTwoSidedHaarMeasure ν ∧ IsFundamentalDomain ((ΓA F).subgroupOf (ElementCentralizer (el γ k))) E ν ∧
        IsTwistedConjProperMod (ElementCentralizer (el γ k)).subtype id (el γ k) ∧ c = ν.real E * TwistedOrbitalIntegral₂ (ElementCentralizer (el γ k)).subtype ν μ id (el γ k) (Φ t f)) ∧
      ((¬ ∀ w, Irreducible (γ.val.charpoly.map (AutomorphicRepresentationsGL.reE w))) → c = 0) := by
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨p1, -, -, -, h5⟩ := (hAP F 2 two_pos).2.2.2 _ l2 γ hi
  have hp : IsTwistedConjProperMod (ElementCentralizer (el γ k)).subtype id (el γ k) := by
    rw [Cz_el_eq_Cz_ratG]; exact prp_mul_central (scA_log_two_zpow_mul_comm k) p1
  replace h5 : ∃ E : Set (ElementCentralizer (el γ k)), (∃ K, IsCompact K ∧ E ⊆ K) ∧
      ∀ ν : Measure (ElementCentralizer (el γ k)), IsFundamentalDomain ((ΓA F).subgroupOf (ElementCentralizer (el γ k))) E ν := by
    rw [Cz_el_eq_Cz_ratG]; exact h5
  obtain ⟨E, ⟨K, hK, hEK⟩, fd⟩ := h5
  have := cnt_sub (ΓA F) (ElementCentralizer (el γ k))
  let ν : Measure (ElementCentralizer (el γ k)) := Measure.haar
  have uh : IsTwoSidedHaarMeasure ν := SimpleTraceFormula.DivisionAlgebraAdeles.of_fd hK hEK fd ν
  have hE : ν E < ⊤ := (measure_mono hEK).trans_lt hK.measure_lt_top
  have cc := cc_sum (Φ_cc hS h)
  have hc := ell μ (cu h0) ν (fd ν) hE (integrable_orbitalIntegrand_quotient hQ μ ν hp cc)
  refine ⟨_, hc, fun _ => ⟨ν, E, uh, fd ν, hp, rfl⟩, fun hn => ?_⟩
  push Not at hn
  obtain ⟨w, hw⟩ := hn
  have : TwistedOrbitalIntegral₂ (ElementCentralizer (el γ k)).subtype ν μ id (el γ k) (∑ j, tn (fun w => t j w true - t j w false) (f j)) = 0 := by
    rw [orbitalIntegral_sum hQ μ ν hp (Φ_cc hS h)]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := hV F μ γ k ν w (t j) (f j) (fun _ => 1) inferInstance inferInstance
      hi.separable hw (h j).1 (h j).2 continuous_const (fun _ _ _ => rfl) (fun _ _ => rfl)
    simpa [TwistedOrbitalIntegral₂] using this
  rw [this, mul_zero]
theorem split_class_contribution_vanishes_in_limit (hC : SplitClassWeight) (h0 : CutoffBasicProperties) (hV : RealSplitClassVanishing) (hQ : QuotientIntegralExistence) (hS : RealGL2BasicProperties) [IsTotallyReal F] [LG (AdelicGL2₂ F)]
    (μ : Measure (AdelicGL2₂ F)) [IsTwoSidedHaarMeasure μ] {J : Type} [Fintype J] {t : J → RP F → Bool → RealGL2 → ℂ} {f : J → FiniteAdelicGL2 F → ℂ}
    (h : ∀ j, (∀ w, IsPair (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j)) {a b : Fˣ} (hab : a ≠ b) (k : ℤ) {w₁ w₂ : RP F} (hne : w₁ ≠ w₂)
    (hs : (diagonalUnit₄ a b).val.charpoly.Separable) : Cl (fun T => cut (F := F) T) (Φ t f) μ (ΓA F) (el (diagonalUnit₄ a b) k) 0 := by
  have H0 := hC F a b k ∅ w₁ w₂ hab isCompact_empty hne
  dsimp only at H0
  obtain ⟨-, hcomm, hprp, hν⟩ := H0
  let ν : Measure (ElementCentralizer (el (diagonalUnit₄ a b) k)) := Measure.haar
  have uh : IsTwoSidedHaarMeasure ν := IsTwoSidedHaarMeasure.of_comm' ν fun x y => Subtype.ext (hcomm x x.2 y y.2)
  obtain ⟨⟨E, fd⟩, -⟩ := hν ν inferInstance
  refine spl hQ μ (Φ_cc hS h) (cu h0) ν fd hprp (fun V => ∀ x h, V (x * jR w₁ h) = V x)
    (fun V => ∀ x h, V (x * jR w₂ h) = V x) (fun j V hc hi hP => ?_) (fun Ω hΩ => ?_)
  · rcases hP with p | p
    · exact hV F μ (diagonalUnit₄ a b) k ν w₁ (t j) (f j) V inferInstance inferInstance hs (not_irreducible_charpoly_dia_map a b w₁) (h j).1 (h j).2 hc hi p
    · exact hV F μ (diagonalUnit₄ a b) k ν w₂ (t j) (f j) V inferInstance inferInstance hs (not_irreducible_charpoly_dia_map a b w₂) (h j).1 (h j).2 hc hi p
  · have H := hC F a b k Ω w₁ w₂ hab hΩ hne
    dsimp only at H
    exact ((H.2.2.2 ν inferInstance).2 E fd).mono fun T ⟨W₁, W₂, c1, c2, iv, p, rest⟩ =>
      ⟨W₁, W₂, c1, c2, iv, fun x h => (p x h).1, fun x h => (p x h).2, rest⟩
end QuaternionJacquetLanglands.ClassContributionLimits
end
end
section
open scoped ENNReal Topology NumberField SimpleTraceFormula Pointwise
open MeasureTheory Filter Matrix Polynomial NumberField
open SimpleTraceFormula (TwistedOrbitalIntegral₂ ElementCentralizer qm LG IsTwoSidedHaarMeasure AutomorphicKernel IsTwistedConjProperMod QuotientIntegralExistence Inv IsLocallyConstantCompactSupport₂ cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI jR ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.ClassContributionLimits
variable {F : Type} [Field F] [NumberField F]
instance ntA : Nontrivial (FiniteAdeles₄ F) := by
  obtain ⟨v⟩ : Nonempty (Pl F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩
  exact (ev v).domain_nontrivial
def ΦD {J : Type} [Fintype J] (κ : RP F → ℝ) (t : J → RP F → Bool → RealGL2 → ℂ) (f : J → FiniteAdelicGL2 F → ℂ) : RealCenterTimesFiniteGL2 F → ℂ :=
  ∑ j, quaternionPureTensor (fun w => mt (κ w) (t j w)) (f j)
theorem ΦD_cc (hS : RealGL2BasicProperties) {J : Type} [Fintype J] (κ : RP F → ℝ) {t : J → RP F → Bool → RealGL2 → ℂ} {f : J → FiniteAdelicGL2 F → ℂ}
    (h : ∀ j, (∀ w, IsPair (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j)) (j : J) : IsContinuousCompactSupport₈ (quaternionPureTensor (fun w => mt (κ w) (t j w)) (f j)) :=
  continuous_compactSupport_quaternionPureTensor (fun w => continuous_compactSupport_mt_of_isPair hS ((h j).1 w) _) (h j).2
theorem cu1 {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] (Γ : Subgroup H) :
    IsCutoffFamily (fun _ _ => (1 : ℝ)) Γ :=
  ⟨fun _ => ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ => rfl⟩, fun _ => .of_forall fun _ => rfl⟩
theorem quaternion_element_mem_lattice (Q : Quat F) (d : Q.Dˣ) (k : ℤ) : Q.el d k ∈ Q.ΓD :=
  Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨d, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ k))
theorem el_snd_eq_u (Q : Quat F) (d : Q.Dˣ) (k : ℤ) : (Q.el d k).2 = Q.u d := by
  have : (aD F (Real.log 2) ^ k).2 = 1 := by
    show MonoidHom.snd _ _ (aD F (Real.log 2) ^ k) = 1
    rw [map_zpow]; exact one_zpow k
  rw [Quat.el, Prod.snd_mul, this, mul_one]; rfl
theorem latticeElement_snd (γ : GL (Fin 2) F) (k : ℤ) : (el γ k).2 = (rationalToAdelicGL₄ F _ γ).2 := by
  simp only [el, Prod.snd_mul, SimpleTraceFormula.ConjugacyClassInvariants.a_snd, mul_one]
theorem separable_charpoly_of_pureTensor_ne_zero {a : RP F → RealGL2 → ℂ} {f : FiniteAdelicGL2 F → ℂ} (hR : Reg f) {γ : GL (Fin 2) F} {k : ℤ} {x : AdelicGL2₂ F}
    (h : tn a f (x⁻¹ * el γ k * x) ≠ 0) : γ.val.charpoly.Separable := by
  obtain ⟨u, hu⟩ := hR
  have := hu _ (right_ne_zero_of_mul h)
  simp only [Prod.snd_mul, Prod.snd_inv, latticeElement_snd, map_mul, map_inv, SimpleTraceFormula.ConjugacyClassInvariants.charpoly_conj, SimpleTraceFormula.ConjugacyClassInvariants.charpoly_component_rationalPoint] at this
  exact (Polynomial.separable_map _).1 this
theorem cpD (Q : Quat F) (γ : GL (Fin 2) F) (d : Q.Dˣ) (h : SameCharpoly Q γ d) (u : Pl F) :
    (cp u (Q.u d)).val.charpoly = γ.val.charpoly.map (algebraMap F (Fv F u)) := by
  have e : (cp u (Q.u d)).val = (Q.ι d).map (ev u) := rfl
  rw [e, Matrix.charpoly_map, h, Polynomial.map_map]; rfl
theorem separable_charpoly_of_quaternionPureTensor_ne_zero (Q : Quat F) {a : RP F → ℝ → ℂ} {f : FiniteAdelicGL2 F → ℂ} (hR : Reg f) {γ : GL (Fin 2) F} {d : Q.Dˣ} {k : ℤ}
    {x : RealCenterTimesFiniteGL2 F} (hm : SameCharpoly Q γ d) (h : quaternionPureTensor a f (x⁻¹ * Q.el d k * x) ≠ 0) : γ.val.charpoly.Separable := by
  obtain ⟨u, hu⟩ := hR
  have := hu _ (right_ne_zero_of_mul h)
  simp only [Prod.snd_mul, Prod.snd_inv, el_snd_eq_u, map_mul, map_inv, SimpleTraceFormula.ConjugacyClassInvariants.charpoly_conj, cpD Q γ d hm] at this
  exact (Polynomial.separable_map _).1 this
theorem quaternion_classContributionTendsTo (hL : QuaternionUnitsCocompactLattice) (hQ : QuotientIntegralExistence) (hS : RealGL2BasicProperties) [IsTotallyReal F] (Q : Quat F) [LG (RealCenterTimesFiniteGL2 F)] (μ' : Measure (RealCenterTimesFiniteGL2 F))
    [IsTwoSidedHaarMeasure μ'] (κ : RP F → ℝ) {J : Type} [Fintype J] {t : J → RP F → Bool → RealGL2 → ℂ} {f : J → FiniteAdelicGL2 F → ℂ}
    (h : ∀ j, (∀ w, IsPair (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j)) (d : Q.Dˣ) (k : ℤ) :
    ∃ (ν' : Measure (ElementCentralizer (Q.el d k))) (E' : Set (ElementCentralizer (Q.el d k))), IsTwoSidedHaarMeasure ν' ∧
      IsFundamentalDomain (Q.ΓD.subgroupOf (ElementCentralizer (Q.el d k))) E' ν' ∧ IsTwistedConjProperMod (ElementCentralizer (Q.el d k)).subtype id (Q.el d k) ∧
      Cl (fun _ _ => 1) (ΦD κ t f) μ' Q.ΓD (Q.el d k) (ν'.real E' * TwistedOrbitalIntegral₂ (ElementCentralizer _).subtype ν' μ' id (Q.el d k) (ΦD κ t f)) := by
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨-, -, hc⟩ := hL F Q
  obtain ⟨cnt, fin, -, D, -, ⟨A, cA, DA⟩, fd⟩ := hc _ l2
  have cov := SimpleTraceFormula.JacquetLanglandsGeometricSide.cover Q.ΓD fin DA cA fd
  obtain ⟨E, ⟨K, hK, hEK⟩, fdE⟩ := cc_fd fin cA cov (quaternion_element_mem_lattice Q d k)
  have hp := prp_Cz_of_cocompact fin cA cov (quaternion_element_mem_lattice Q d k)
  have := cnt_sub Q.ΓD (ElementCentralizer (Q.el d k))
  let ν : Measure (ElementCentralizer (Q.el d k)) := Measure.haar
  have uh : IsTwoSidedHaarMeasure ν := SimpleTraceFormula.DivisionAlgebraAdeles.of_fd hK hEK fdE ν
  have hE : ν E < ⊤ := (measure_mono hEK).trans_lt hK.measure_lt_top
  exact ⟨ν, E, uh, fdE ν, hp, ell μ' (cu1 _) ν (fdE ν) hE (integrable_orbitalIntegrand_quotient hQ μ' ν hp (cc_sum (ΦD_cc hS κ h)))⟩
end QuaternionJacquetLanglands.ClassContributionLimits
end
end
section
open scoped ENNReal Topology NumberField SimpleTraceFormula Pointwise
open MeasureTheory Filter Matrix Polynomial NumberField
open SimpleTraceFormula (TwistedOrbitalIntegral₂ ElementCentralizer qm LG IsTwoSidedHaarMeasure AutomorphicKernel IsTwistedConjProperMod QuotientIntegralExistence Inv IsLocallyConstantCompactSupport₂ cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI jR ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.ClassContributionLimits
variable {F : Type} [Field F] [NumberField F]
def IrreducibleAtRealPlaces (P : F[X]) : Prop := ∀ w : RP F, Irreducible (P.map (AutomorphicRepresentationsGL.reE w))
open Classical in
def rep (P : F[X]) : GL (Fin 2) F :=
  if h : ∃ a b : Fˣ, a ≠ b ∧ (diagonalUnit₄ a b).val.charpoly = P then diagonalUnit₄ h.choose h.choose_spec.choose
  else if h' : ∃ γ : GL (Fin 2) F, γ.val.charpoly = P then h'.choose else 1
theorem rep_spec {P : F[X]} (hs : P.Separable) (he : ∃ γ : GL (Fin 2) F, γ.val.charpoly = P) :
    (rep P).val.charpoly = P ∧ (Irreducible P ∨ ∃ a b : Fˣ, a ≠ b ∧ rep P = diagonalUnit₄ a b) := by
  unfold rep
  split_ifs with h1
  · exact ⟨h1.choose_spec.choose_spec.2, .inr ⟨_, _, h1.choose_spec.choose_spec.1, rfl⟩⟩
  · refine ⟨he.choose_spec, .inl ?_⟩
    by_contra hi
    obtain ⟨a, b, hab, e⟩ := split he.choose (by rw [he.choose_spec]; exact hs) (by rw [he.choose_spec]; exact hi)
    exact h1 ⟨a, b, hab, e.trans he.choose_spec⟩
theorem exists_classContributionTendsTo_of_separable (hAP : SimpleTraceFormula.AdelicToriProperties) (hC : SplitClassWeight) (h0 : CutoffBasicProperties) (hV : RealSplitClassVanishing) (hQ : QuotientIntegralExistence) (hS : RealGL2BasicProperties) [IsTotallyReal F] [LG (AdelicGL2₂ F)]
    [Countable (ΓA F)] (μ : Measure (AdelicGL2₂ F)) [IsTwoSidedHaarMeasure μ] {J : Type} [Fintype J] {t : J → RP F → Bool → RealGL2 → ℂ}
    {f : J → FiniteAdelicGL2 F → ℂ} (h : ∀ j, (∀ w, IsPair (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j)) {w₁ w₂ : RP F} (hne : w₁ ≠ w₂) {P : F[X]}
    (hs : P.Separable) (he : ∃ γ : GL (Fin 2) F, γ.val.charpoly = P) (k : ℤ) :
    ∃ c, Cl (fun T => cut (F := F) T) (Φ t f) μ (ΓA F) (el (rep P) k) c ∧
      (IrreducibleAtRealPlaces P → ∃ (ν : Measure (ElementCentralizer (el (rep P) k))) (E : Set (ElementCentralizer (el (rep P) k))),
        IsTwoSidedHaarMeasure ν ∧ IsFundamentalDomain ((ΓA F).subgroupOf (ElementCentralizer (el (rep P) k))) E ν ∧
        IsTwistedConjProperMod (ElementCentralizer (el (rep P) k)).subtype id (el (rep P) k) ∧
        c = ν.real E * TwistedOrbitalIntegral₂ (ElementCentralizer (el (rep P) k)).subtype ν μ id (el (rep P) k) (Φ t f)) ∧ (¬ IrreducibleAtRealPlaces P → c = 0) := by
  obtain ⟨hcp, hr⟩ := rep_spec hs he
  rcases hr with hi | ⟨a, b, hab, e⟩
  · obtain ⟨c, h1, h2, h3⟩ := cls_irr hAP h0 hV hQ hS μ h (rep P) k (by rw [hcp]; exact hi)
    rw [hcp] at h2 h3
    exact ⟨c, h1, h2, h3⟩
  · refine ⟨0, ?_, fun hA => absurd (hA w₁) ?_, fun _ => rfl⟩
    · rw [e]; exact split_class_contribution_vanishes_in_limit hC h0 hV hQ hS μ h hab k hne (by rw [← e, hcp]; exact hs)
    · rw [← hcp, e]; exact not_irreducible_charpoly_dia_map a b w₁
theorem finG (hAP : SimpleTraceFormula.AdelicToriProperties) (Qc : Set (AdelicGL2₂ F)) (hQc : IsCompact Qc) :
    {p : F[X] × ℤ | ∃ γ : GL (Fin 2) F, γ.val.charpoly = p.1 ∧ ∃ x : AdelicGL2₂ F, x⁻¹ * el γ p.2 * x ∈ Qc}.Finite :=
  (hAP F 2 two_pos).2.2.1 _ (Real.log_pos one_lt_two) Qc hQc
theorem rat_mem (Q : Quat F) (y : Q.Dˣ) : Q.rat y ∈ Q.ΓD := Subgroup.mem_sup_left ⟨y, rfl⟩
theorem central_log_two_mem_quaternion_lattice (Q : Quat F) : aD F (Real.log 2) ∈ Q.ΓD := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
theorem quaternion_charpoly_conj (Q : Quat F) (g d : Q.Dˣ) : (Q.u (g⁻¹ * d * g)).val.charpoly = (Q.u d).val.charpoly := by
  rw [map_mul, map_mul, map_inv, SimpleTraceFormula.ConjugacyClassInvariants.charpoly_conj]
theorem finite_quaternion_classes_meeting (hL : QuaternionUnitsCocompactLattice) [IsTotallyReal F] (Q : Quat F) (Qc : Set (RealCenterTimesFiniteGL2 F)) (hQc : IsCompact Qc) :
    {p : F[X] × ℤ | ∃ (γ : GL (Fin 2) F) (d : Q.Dˣ), γ.val.charpoly = p.1 ∧ SameCharpoly Q γ d ∧
      ∃ x : RealCenterTimesFiniteGL2 F, x⁻¹ * Q.el d p.2 * x ∈ Qc}.Finite := by
  classical
  have := (hL F Q).1
  obtain ⟨cnt, fin, uq, D, -, ⟨A, cA, DA⟩, fd⟩ := (hL F Q).2.2 _ (Real.log_pos one_lt_two)
  have cov := SimpleTraceFormula.JacquetLanglandsGeometricSide.cover Q.ΓD fin DA cA fd
  let θ : RealCenterTimesFiniteGL2 F → (FiniteAdeles₄ F)[X] × ℤ := fun g => if h : ∃ p : Q.Dˣ × ℤ, g = Q.el p.1 p.2 then
    ((Q.u h.choose.1).val.charpoly, h.choose.2) else 0
  have hF := (fin _ ((cA.mul hQc).mul cA.inv)).image θ
  have inj : Function.Injective fun p : F[X] × ℤ => (p.1.map (algebraMap F (FiniteAdeles₄ F)), p.2) := fun p q e => by
    have e' := Prod.ext_iff.1 e
    exact Prod.ext (Polynomial.map_injective _ (algebraMap F (FiniteAdeles₄ F)).injective e'.1) e'.2
  refine (hF.preimage inj.injOn).subset ?_
  rintro ⟨P, k⟩ ⟨γ, d, hγ, hm, x, hx⟩
  simp only at hγ hx
  subst hγ
  obtain ⟨g, hg, q, hq, rfl⟩ := cov x
  obtain ⟨⟨g', m⟩, rfl, -⟩ := (uq g).1 hg
  simp only at hx
  have e := conj_mul_zpow_eq Q.rat (QuaternionJacquetLanglands.Lat.centralGenerator_mul_comm (Real.log 2)) g' d m k
  set B := Q.rat g' * aD F (Real.log 2) ^ m
  have zm : Q.el (g'⁻¹ * d * g') k ∈ Q.ΓD := quaternion_element_mem_lattice Q _ k
  have hz : Q.el (g'⁻¹ * d * g') k ∈ A * Qc * A⁻¹ := by
    refine ⟨q * ((B * q)⁻¹ * Q.el d k * (B * q)), Set.mul_mem_mul hq hx, q⁻¹, Set.inv_mem_inv.2 (by simpa using hq), ?_⟩
    show _ = Q.rat (g'⁻¹ * d * g') * aD F (Real.log 2) ^ k
    rw [← e, Quat.el]; group
  have ex : ∃ p : Q.Dˣ × ℤ, Q.el (g'⁻¹ * d * g') k = Q.el p.1 p.2 := ⟨(_, k), rfl⟩
  have e2 : ex.choose = (g'⁻¹ * d * g', k) := ((uq _).1 zm).unique ex.choose_spec rfl
  refine ⟨_, ⟨hz, zm⟩, ?_⟩
  simp only [θ, dif_pos ex, e2, quaternion_charpoly_conj]
  exact congrArg (·, k) hm
theorem charpoly_eq_of_quaternion_conj (hL : QuaternionUnitsCocompactLattice) [IsTotallyReal F] (Q : Quat F) {d d' : Q.Dˣ} {k k' : ℤ} {b : RealCenterTimesFiniteGL2 F} (hb : b ∈ Q.ΓD)
    (e : b⁻¹ * Q.el d k * b = Q.el d' k') : (Q.u d).val.charpoly = (Q.u d').val.charpoly ∧ k = k' := by
  have := (hL F Q).1
  obtain ⟨-, -, uq, -⟩ := (hL F Q).2.2 _ (Real.log_pos one_lt_two)
  obtain ⟨⟨g, hg⟩, hk⟩ := isConj_and_eq_of_conj_mul_zpow Q.rat (QuaternionJacquetLanglands.Lat.centralGenerator_mul_comm (Real.log 2)) (rat_mem Q) (central_log_two_mem_quaternion_lattice Q) uq hb e
  exact ⟨by rw [← hg, quaternion_charpoly_conj], hk⟩
theorem exists_conj_of_charpoly_eq [LG (AdelicGL2₂ F)] {γ₀ γ : GL (Fin 2) F} (k : ℤ) (hs : γ.val.charpoly.Separable)
    (he : γ₀.val.charpoly = γ.val.charpoly) : ∃ b ∈ ΓA F, el γ₀ k = b⁻¹ * el γ k * b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 (SimpleTraceFormula.EllipticCentraliserCocompact.isConj' two_pos hs he)
  refine ⟨rationalToAdelicGL₄ F _ c⁻¹, Subgroup.mem_sup_left ⟨_, rfl⟩, ?_⟩
  have e := conj_mul_zpow_eq (rationalToAdelicGL₄ F (Fin 2)) (a := scA (aI (Real.log 2))) (AutomorphicRepresentationsGL.adelicScalar_comm _) c⁻¹ γ 0 k
  simp only [zpow_zero, mul_one, inv_inv, hc] at e
  exact e.symm
theorem exists_quaternion_conj_of_sameCharpoly (hCLS : ConjugacyClassMatching) [IsTotallyReal F] [LG (RealCenterTimesFiniteGL2 F)] (Q : Quat F) {γ : GL (Fin 2) F} {d d₀ : Q.Dˣ} (k : ℤ)
    (hm : SameCharpoly Q γ d) (hm₀ : SameCharpoly Q γ d₀) : ∃ b ∈ Q.ΓD, Q.el d₀ k = b⁻¹ * Q.el d k * b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 ((hCLS F Q).2.2.1 γ d d₀ hm hm₀)
  refine ⟨Q.rat c⁻¹, rat_mem Q _, ?_⟩
  have e := conj_mul_zpow_eq Q.rat (QuaternionJacquetLanglands.Lat.centralGenerator_mul_comm (Real.log 2)) c⁻¹ d 0 k
  simp only [zpow_zero, mul_one, inv_inv, hc] at e
  exact e.symm
end QuaternionJacquetLanglands.ClassContributionLimits
end
end
section
open scoped ENNReal Topology NumberField SimpleTraceFormula Pointwise
open MeasureTheory Filter Matrix Polynomial NumberField
open SimpleTraceFormula (TwistedOrbitalIntegral₂ ElementCentralizer qm LG IsTwoSidedHaarMeasure AutomorphicKernel IsTwistedConjProperMod QuotientIntegralExistence Inv IsLocallyConstantCompactSupport₂ cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI jR ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.ClassContributionLimits
variable {F : Type} [Field F] [NumberField F]
theorem latticeElement_mem (γ : GL (Fin 2) F) (k : ℤ) : el γ k ∈ ΓA F :=
  Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨γ, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ k))
theorem geometric_expansion_gl2 (hG : WeightedGeometricSide) (hAP : SimpleTraceFormula.AdelicToriProperties) (hC : SplitClassWeight) (h0 : CutoffBasicProperties) (hV : RealSplitClassVanishing) (hQ : QuotientIntegralExistence) (hS : RealGL2BasicProperties) (hSo : SimpleTraceFormula.AdelicGroupProperties)
    [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] (μ : Measure (AdelicGL2₂ F)) [IsTwoSidedHaarMeasure μ] {D : Set (AdelicGL2₂ F)}
    (hD : IsFundamentalDomain (ΓA F) D μ) {J : Type} [Fintype J] {t : J → RP F → Bool → RealGL2 → ℂ}
    {f : J → FiniteAdelicGL2 F → ℂ} (h : ∀ j, (∀ w, IsPair (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j)) {w₁ w₂ : RP F} (hne : w₁ ≠ w₂)
    {C : ℝ} (hK : ∀ x, ‖AutomorphicKernel (ΓA F) (Φ t f) x x‖ ≤ C) (S : Finset (F[X] × ℤ))
    (h1 : ∀ p ∈ S, p.1.Separable ∧ ∃ γ : GL (Fin 2) F, γ.val.charpoly = p.1)
    (h2 : ∀ (γ : GL (Fin 2) F) k x, Φ t f (x⁻¹ * el γ k * x) ≠ 0 → (γ.val.charpoly, k) ∈ S) :
    ∃ c : F[X] × ℤ → ℂ, ∫ x in D, AutomorphicKernel (ΓA F) (Φ t f) x x ∂μ = ∑ p ∈ S, c p ∧ ∀ p ∈ S,
      (IrreducibleAtRealPlaces p.1 → ∃ (ν : Measure (ElementCentralizer (el (rep p.1) p.2))) (E : Set (ElementCentralizer (el (rep p.1) p.2))),
        IsTwoSidedHaarMeasure ν ∧ IsFundamentalDomain ((ΓA F).subgroupOf (ElementCentralizer (el (rep p.1) p.2))) E ν ∧
        IsTwistedConjProperMod (ElementCentralizer (el (rep p.1) p.2)).subtype id (el (rep p.1) p.2) ∧
        c p = ν.real E * TwistedOrbitalIntegral₂ (ElementCentralizer (el (rep p.1) p.2)).subtype ν μ id (el (rep p.1) p.2) (Φ t f)) ∧ (¬ IrreducibleAtRealPlaces p.1 → c p = 0) := by
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have key := fun p (hp : p ∈ S) => exists_classContributionTendsTo_of_separable hAP hC h0 hV hQ hS μ h hne (h1 p hp).1 (h1 p hp).2 p.2
  choose! c hc using key
  have cc := cc_sum (Φ_cc hS h)
  refine ⟨c, ?_, fun p hp => (hc p hp).2⟩
  rw [← Finset.sum_coe_sort S c]
  refine lim hG μ (ΓA F) hD cc.1.measurable (cu h0)
    (lhs μ (ΓA F) (((hSo F 2).fd two_pos _ l2 μ inferInstance).2 D hD) cc.1.measurable (cu h0) hK)
    (fun p : S => el (rep p.1.1) p.1.2) (fun p => c p.1) (fun p => ⟨latticeElement_mem _ _, (hc p.1 p.2).1⟩) ?_ ?_
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ b hb e
    obtain ⟨e1, e2⟩ := SimpleTraceFormula.JacquetLanglandsGeometricSide.dsg hSo F 2 two_pos _ _ _ _ b hb e
    rw [(rep_spec (h1 p hp).1 (h1 p hp).2).1, (rep_spec (h1 q hq).1 (h1 q hq).2).1] at e1
    exact Subtype.ext (Prod.ext e1 e2)
  · intro z hz x hx
    obtain ⟨⟨γ, k⟩, rfl, -⟩ := ((hSo F 2).mem two_pos _ l2 z).1 hz
    have hp := h2 γ k x hx
    have hr := (rep_spec (h1 _ hp).1 (h1 _ hp).2).1
    obtain ⟨b, hb, e⟩ := exists_conj_of_charpoly_eq k (γ := rep γ.val.charpoly) (γ₀ := γ) (by rw [hr]; exact (h1 _ hp).1) hr.symm
    exact ⟨⟨_, hp⟩, b, hb, e⟩
theorem geometric_expansion_quaternion (hG : WeightedGeometricSide) (hCL : ConjugacyClassMatching) (hL : QuaternionUnitsCocompactLattice) (hQ : QuotientIntegralExistence) (hS : RealGL2BasicProperties) [IsTotallyReal F] (Q : Quat F) [LG (RealCenterTimesFiniteGL2 F)]
    [Countable Q.ΓD] (μ' : Measure (RealCenterTimesFiniteGL2 F)) [IsTwoSidedHaarMeasure μ'] {D' : Set (RealCenterTimesFiniteGL2 F)} (hD : IsFundamentalDomain Q.ΓD D' μ')
    (κ : RP F → ℝ) {J : Type} [Fintype J] {t : J → RP F → Bool → RealGL2 → ℂ} {f : J → FiniteAdelicGL2 F → ℂ}
    (h : ∀ j, (∀ w, IsPair (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j)) (S : Finset (F[X] × ℤ)) (dd : F[X] × ℤ → Q.Dˣ)
    (h1 : ∀ p ∈ S, SameCharpoly Q (rep p.1) (dd p) ∧ (rep p.1).val.charpoly = p.1)
    (h2 : ∀ (d : Q.Dˣ) k x, ΦD κ t f (x⁻¹ * Q.el d k * x) ≠ 0 →
      ∃ γ : GL (Fin 2) F, SameCharpoly Q γ d ∧ (γ.val.charpoly, k) ∈ S) :
    ∃ c : F[X] × ℤ → ℂ, ∫ x in D', AutomorphicKernel Q.ΓD (ΦD κ t f) x x ∂μ' = ∑ p ∈ S, c p ∧ ∀ p ∈ S,
      ∃ (ν : Measure (ElementCentralizer (Q.el (dd p) p.2))) (E : Set (ElementCentralizer (Q.el (dd p) p.2))), IsTwoSidedHaarMeasure ν ∧
        IsFundamentalDomain (Q.ΓD.subgroupOf (ElementCentralizer (Q.el (dd p) p.2))) E ν ∧
        IsTwistedConjProperMod (ElementCentralizer (Q.el (dd p) p.2)).subtype id (Q.el (dd p) p.2) ∧
        c p = ν.real E * TwistedOrbitalIntegral₂ (ElementCentralizer (Q.el (dd p) p.2)).subtype ν μ' id (Q.el (dd p) p.2) (ΦD κ t f) := by
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨-, -, uq, -⟩ := (hL F Q).2.2 _ l2
  have key := fun p => quaternion_classContributionTendsTo hL hQ hS Q μ' κ h (dd p) p.2
  choose ν E uh fd hp hc using key
  have cc := cc_sum (ΦD_cc hS κ h)
  refine ⟨fun p => (ν p).real (E p) * TwistedOrbitalIntegral₂ (ElementCentralizer _).subtype (ν p) μ' id (Q.el (dd p) p.2) (ΦD κ t f), ?_,
    fun p _ => ⟨ν p, E p, uh p, fd p, hp p, rfl⟩⟩
  rw [← Finset.sum_coe_sort S]
  refine lim hG μ' Q.ΓD hD cc.1.measurable (cu1 _) (by simp only [Complex.ofReal_one, one_mul]; exact tendsto_const_nhds)
    (fun p : S => Q.el (dd p.1) p.1.2) _ (fun p => ⟨quaternion_element_mem_lattice _ _ _, hc p.1⟩) ?_ ?_
  · rintro ⟨p, hp'⟩ ⟨q, hq'⟩ b hb e
    obtain ⟨e1, e2⟩ := charpoly_eq_of_quaternion_conj hL Q hb e
    have m1 : (Q.u (dd p)).val.charpoly = _ := (h1 p hp').1
    have m2 : (Q.u (dd q)).val.charpoly = _ := (h1 q hq').1
    rw [m1, m2, (h1 p hp').2, (h1 q hq').2] at e1
    exact Subtype.ext (Prod.ext (Polynomial.map_injective _ (algebraMap F (FiniteAdeles₄ F)).injective e1) e2)
  · intro z hz x hx
    obtain ⟨⟨d, k⟩, rfl, -⟩ := (uq z).1 hz
    obtain ⟨γ, hm, hm'⟩ := h2 d k x hx
    have hr := (h1 _ hm').2
    have m0 : SameCharpoly Q (rep γ.val.charpoly) d := by unfold SameCharpoly; rw [hr]; exact hm
    obtain ⟨b, hb, e⟩ := exists_quaternion_conj_of_sameCharpoly hCL Q k (h1 _ hm').1 m0
    exact ⟨⟨_, hm'⟩, b, hb, e⟩
theorem cmp (hE : EllipticClassMatching) (hQ : QuotientIntegralExistence) (hS : RealGL2BasicProperties) [IsTotallyReal F] (Q : Quat F) [LG (AdelicGL2₂ F)] [LG (RealCenterTimesFiniteGL2 F)] (m : CompatibleHaarMeasures F)
    [IsTwoSidedHaarMeasure m.μ] [IsTwoSidedHaarMeasure m.μ'] {J : Type} [Fintype J] {t : J → RP F → Bool → RealGL2 → ℂ} {f : J → FiniteAdelicGL2 F → ℂ}
    (h : ∀ j, (∀ w, IsPair (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j)) {γ : GL (Fin 2) F} {d : Q.Dˣ} {k : ℤ} (hm : SameCharpoly Q γ d)
    (hA : IrreducibleAtRealPlaces γ.val.charpoly) (ν : Measure (ElementCentralizer (el γ k))) (E : Set (ElementCentralizer (el γ k))) [IsTwoSidedHaarMeasure ν]
    (fd : IsFundamentalDomain ((ΓA F).subgroupOf (ElementCentralizer (el γ k))) E ν) (hp : IsTwistedConjProperMod (ElementCentralizer (el γ k)).subtype id (el γ k))
    (ν' : Measure (ElementCentralizer (Q.el d k))) (E' : Set (ElementCentralizer (Q.el d k))) [IsTwoSidedHaarMeasure ν']
    (fd' : IsFundamentalDomain (Q.ΓD.subgroupOf (ElementCentralizer (Q.el d k))) E' ν') (hp' : IsTwistedConjProperMod (ElementCentralizer (Q.el d k)).subtype id (Q.el d k)) :
    ν.real E * TwistedOrbitalIntegral₂ (ElementCentralizer (el γ k)).subtype ν m.μ id (el γ k) (Φ t f) =
      (-1) ^ Fintype.card (RP F) * (ν'.real E' * TwistedOrbitalIntegral₂ (ElementCentralizer (Q.el d k)).subtype ν' m.μ' id (Q.el d k) (ΦD m.κ t f)) := by
  rw [Φ, ΦD, orbitalIntegral_sum hQ m.μ ν hp (Φ_cc hS h), orbitalIntegral_sum hQ m.μ' ν' hp' (ΦD_cc hS m.κ h), Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hE F Q m γ d k ν E ν' E' (t j) (f j) hm hA inferInstance inferInstance fd fd' (h j).1 (h j).2, mul_assoc]
end QuaternionJacquetLanglands.ClassContributionLimits
end
end
section
open scoped ENNReal Topology NumberField SimpleTraceFormula Pointwise
open MeasureTheory Filter Matrix Polynomial NumberField
open SimpleTraceFormula (TwistedOrbitalIntegral₂ ElementCentralizer qm LG IsTwoSidedHaarMeasure AutomorphicKernel IsTwistedConjProperMod QuotientIntegralExistence Inv IsLocallyConstantCompactSupport₂ cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI jR ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
open ClassContributionLimits in
theorem geom (hG : WeightedGeometricSide) (h0 : CutoffBasicProperties) (hC : SplitClassWeight) (hV : RealSplitClassVanishing) (hCL : ConjugacyClassMatching) (hE : EllipticClassMatching) (hAP : SimpleTraceFormula.AdelicToriProperties) (hSo : SimpleTraceFormula.AdelicGroupProperties)
    (hL : QuaternionUnitsCocompactLattice) (hQ : QuotientIntegralExistence) (hS : RealGL2BasicProperties) : GeometricSidesEqual := by
  intro F _ _ _ hd Q m D D' J _ t f hD hD' h hK
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have := (hSo F 2).lgA
  have := (hSo F 2).uhA m.μ m.hμ
  have : Countable (ΓA F) := (hSo F 2).cnt _
  have := (hL F Q).1
  have := (hL F Q).2.1 _ m.hμ'
  have : Countable Q.ΓD := ((hL F Q).2.2 _ l2).1
  have hcard : Fintype.card (RP F) = Module.finrank ℚ F := by
    have e := InfinitePlace.card_add_two_mul_card_eq_rank F
    rw [IsTotallyReal.nrComplexPlaces_eq_zero, mul_zero, add_zero] at e
    rw [← e, InfinitePlace.nrRealPlaces]
    exact Fintype.card_eq_nat_card.trans Fintype.card_eq_nat_card.symm
  obtain ⟨w₁, w₂, hne⟩ := Fintype.one_lt_card_iff.1 (hcard ▸ hd)
  have h' : ∀ j, (∀ w, IsPair (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j) := fun j => ⟨(h j).1, (h j).2.1⟩
  have cc := cc_sum (Φ_cc hS h')
  have ccD := cc_sum (ΦD_cc hS m.κ h')
  have hfG := finG hAP (tsupport (Φ t f)) cc.2
  have hfD := finite_quaternion_classes_meeting hL Q (tsupport (ΦD m.κ t f)) ccD.2
  classical
  let S := (hfG.toFinset ∪ hfD.toFinset).filter fun p => p.1.Separable ∧ ∃ γ : GL (Fin 2) F, γ.val.charpoly = p.1
  let S1 := S.filter fun p => IrreducibleAtRealPlaces p.1
  have hS1 : ∀ p ∈ S, p.1.Separable ∧ ∃ γ : GL (Fin 2) F, γ.val.charpoly = p.1 := fun p hp => (Finset.mem_filter.1 hp).2
  have hr : ∀ p ∈ S, (rep p.1).val.charpoly = p.1 := fun p hp => (rep_spec (hS1 p hp).1 (hS1 p hp).2).1
  obtain ⟨C, hCb⟩ := hK
  obtain ⟨c, ec, hc⟩ := geometric_expansion_gl2 hG hAP hC h0 hV hQ hS hSo m.μ hD h' hne (C := C) hCb S hS1 fun γ k x hx => by
    have hx' := hx
    simp only [Φ, Finset.sum_apply] at hx'
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
    exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (hfG.mem_toFinset.2 ⟨γ, rfl, x, subset_tsupport _ hx⟩),
      separable_charpoly_of_pureTensor_ne_zero (h j).2.2 hj, γ, rfl⟩
  have hex : ∀ p ∈ S1, ∃ d, SameCharpoly Q (rep p.1) d := fun p hp => (hCL F Q).1 (rep p.1) (by
    rw [hr p (Finset.mem_filter.1 hp).1]; exact (Finset.mem_filter.1 hp).2)
  choose! dd hdd using hex
  obtain ⟨c', ec', hc'⟩ := geometric_expansion_quaternion hG hCL hL hQ hS Q m.μ' hD' m.κ h' S1 dd
    (fun p hp => ⟨hdd p hp, hr p (Finset.mem_filter.1 hp).1⟩) fun d k x hx => by
    have hx' := hx
    simp only [ΦD, Finset.sum_apply] at hx'
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
    obtain ⟨γ, hm, hs⟩ := (hCL F Q).2.1 d
    have sp := separable_charpoly_of_quaternionPureTensor_ne_zero Q (h j).2.2 hm hj
    exact ⟨γ, hm, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_union_right _
      (hfD.mem_toFinset.2 ⟨γ, d, rfl, hm, x, subset_tsupport _ hx⟩), sp, γ, rfl⟩, hs sp⟩⟩
  show ∫ x in D, AutomorphicKernel (ΓA F) (Φ t f) x x ∂m.μ = _ * ∫ x in D', AutomorphicKernel Q.ΓD (ΦD m.κ t f) x x ∂m.μ'
  rw [ec, ec', Finset.mul_sum, ← Finset.sum_filter_of_ne (p := fun p => IrreducibleAtRealPlaces p.1)
    fun p hp hn => by_contra fun hA => hn ((hc p hp).2 hA)]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpS, hA⟩ := Finset.mem_filter.1 hp
  obtain ⟨ν, E, uh, fd, pr, e⟩ := (hc p hpS).1 hA
  obtain ⟨ν', E', uh', fd', pr', e'⟩ := hc' p hp
  rw [e, e']
  exact cmp hE hQ hS Q m h' (hdd p hp) (by rw [hr p hpS]; exact hA) ν E fd pr ν' E' fd' pr'
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (ElementCentralizer IsTwistedConjProperMod qm Inv LG IsTwoSidedHaarMeasure IsLocallyConstantCompactSupport₂ TwistedOrbitalIntegral₂)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.EllipticClassComparison
open Subgroup (mem_centralizer_singleton_iff)
open ClassContributionLimits (el_snd_eq_u latticeElement_snd quaternion_element_mem_lattice latticeElement_mem scA_log_two_zpow_mul_comm)
variable {F : Type} [Field F] [NumberField F]
lemma mul_central_comm_of_comm {G : Type} [Group G] (r s a c : G) (ha : ∀ x, a * x = x * a) (hc : ∀ x, c * x = x * c) (h : r * s = s * r) :
    r * a * (s * c) = s * c * (r * a) := by
  calc r * a * (s * c) = (r * s) * (a * c) := by rw [mul_assoc r, ← mul_assoc a, ha s, mul_assoc s, ← mul_assoc]
    _ = (s * r) * (c * a) := by rw [h, ha c]
    _ = s * c * (r * a) := by rw [mul_assoc s, ← mul_assoc r, ← hc r, mul_assoc c, ← mul_assoc]
def logDetHom : RealGL2 →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (ls g)
  map_one' := by simp [ls]
  map_mul' a b := by rw [EllipticOrbitalIntegrals.additiveMap_mul_realGL2]; rfl
lemma ls_zpow_eq_mul (g : RealGL2) (n : ℤ) : ls (g ^ n) = n * ls g := by
  have := map_zpow logDetHom g n
  have h := congrArg Multiplicative.toAdd this
  simpa [logDetHom] using h
lemma ls_el_eq_log_det_add (b : GL (Fin 2) F) (n : ℤ) (w : RP F) :
    ls ((el b n).1.1 w) = Real.log (AutomorphicRepresentationsGL.reE w b.val.det) + n * (2 * Real.log 2) := by
  have h : (el b n).1.1 w = OrbitalIntegralVanishing.pW w (rationalToAdelicGL₄ F _ b) * (OrbitalIntegralVanishing.pW w (scA (aI (Real.log 2)))) ^ n := by
    show OrbitalIntegralVanishing.pW w (rationalToAdelicGL₄ F _ b * scA (aI (Real.log 2)) ^ n) = _
    rw [map_mul, map_zpow]
  rw [h, EllipticOrbitalIntegrals.additiveMap_mul_realGL2, ls_zpow_eq_mul]
  have h1 : ls (OrbitalIntegralVanishing.pW w (rationalToAdelicGL₄ F _ b)) = Real.log (AutomorphicRepresentationsGL.reE w b.val.det) := by
    show Real.log ((AutomorphicRepresentationsGL.reE w).mapMatrix b.val).det = _
    rw [← RingHom.map_det]
  have h2 : ls (OrbitalIntegralVanishing.pW w (scA (aI (Real.log 2) : AutomorphicRepresentationsGL.IdeleGroup₃ F) : AdelicGL2₂ F)) = 2 * Real.log 2 := by
    have : (OrbitalIntegralVanishing.pW w (scA (aI (Real.log 2) : AutomorphicRepresentationsGL.IdeleGroup₃ F) : AdelicGL2₂ F)).val.det = 2 ^ 2 := by
      show (GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (Real.exp (Real.log 2)) (Real.exp_ne_zero _))).val.det = _
      simp [Matrix.det_diagonal, Real.exp_log]
    rw [ls, this, Real.log_pow]
    norm_num
  rw [h1, h2]
lemma quaternion_element_fst_apply (Q : Quat F) (x : Q.Dˣ) (n : ℤ) (w : RP F) :
    ((Q.el x n).1.toAdd) w = Real.log (Quaternion.normSq (Q.φ w x.val)) + n * (2 * Real.log 2) := by
  have h : (Q.el x n).1 = (Q.rat x).1 * (aD F (Real.log 2)).1 ^ n := by
    show MonoidHom.fst _ _ (Q.rat x * aD F (Real.log 2) ^ n) = _
    rw [map_mul, map_zpow]
    rfl
  rw [h]
  simp only [toAdd_mul, toAdd_zpow, Pi.add_apply, Pi.smul_apply]
  show Real.log _ + n • (2 * Real.log 2) = _
  simp
lemma r_inj {b b' : GL (Fin 2) F} (h : (rationalToAdelicGL₄ F _ b).2 = (rationalToAdelicGL₄ F _ b').2) : b = b' := by
  have e : b.val.map (algebraMap F (FiniteAdeles₄ F)) = b'.val.map (algebraMap F (FiniteAdeles₄ F)) := congrArg Units.val h
  exact Units.ext (Matrix.map_injective (algebraMap F (FiniteAdeles₄ F)).injective e)
lemma r_comm {b γ : GL (Fin 2) F} (h : Commute (rationalToAdelicGL₄ F _ b).2 (rationalToAdelicGL₄ F _ γ).2) : b * γ = γ * b := by
  refine r_inj ?_
  rw [map_mul, map_mul]
  exact h.eq
lemma sameCharpoly_of_eq_conj (Q : Quat F) {x : Q.Dˣ} {b : GL (Fin 2) F} {y : FiniteAdelicGL2 F} (h : Q.u x = y * (rationalToAdelicGL₄ F _ b).2 * y⁻¹) : SameCharpoly Q b x := by
  have e : Q.ι x.val = (Q.u x).val := rfl
  have c := SimpleTraceFormula.ConjugacyClassInvariants.charpoly_conj y⁻¹ (rationalToAdelicGL₄ F _ b).2
  rw [inv_inv, ← h] at c
  unfold SameCharpoly
  rw [e, c, ← Matrix.charpoly_map]
  rfl
variable [IsTotallyReal F]
theorem pT_eq_quaternion_element (hC : ConjugacyClassMatching) (Q : Quat F) {δ : AdelicGL2₂ F} {δ' : RealCenterTimesFiniteGL2 F} {y : FiniteAdelicGL2 F} (hy : δ'.2 = y * δ.2 * y⁻¹) (t : ElementCentralizer δ) {b : GL (Fin 2) F}
    {n : ℤ} (ht : t.1 = el b n) {x : Q.Dˣ} (hx : Q.u x = y * (rationalToAdelicGL₄ F _ b).2 * y⁻¹) : (pT δ δ' y hy t).1 = Q.el x n := by
  refine Prod.ext (Multiplicative.toAdd.injective (funext fun w => ?_)) ?_
  · rw [quaternion_element_fst_apply, (hC F Q).2.2.2.1 b x (sameCharpoly_of_eq_conj Q hx) w]
    show ls (t.1.1.1 w) = _
    rw [ht, ls_el_eq_log_det_add]
  · show y * t.1.2 * y⁻¹ = _
    rw [ht, latticeElement_snd, el_snd_eq_u, hx]
theorem lat (hL : QuaternionUnitsCocompactLattice) (hT : SimpleTraceFormula.AdelicGroupProperties) (hC : ConjugacyClassMatching) (Q : Quat F) {γ : GL (Fin 2) F} {d : Q.Dˣ} {k : ℤ} {y : FiniteAdelicGL2 F}
    (hy : (Q.el d k).2 = y * (el γ k).2 * y⁻¹)
    (hc : ∀ g : FiniteAdelicGL2 F, Commute g (rationalToAdelicGL₄ F _ γ).2 → (y * g * y⁻¹ ∈ Q.Γ ↔ ∃ b : GL (Fin 2) F, g = (rationalToAdelicGL₄ F _ b).2)) :
    (∀ g ∈ (ΓA F).subgroupOf (ElementCentralizer (el γ k)), pT _ _ y hy g = 1 → g = 1) ∧
    (∀ g ∈ (ΓA F).subgroupOf (ElementCentralizer (el γ k)), pT _ _ y hy g ∈ Q.ΓD.subgroupOf (ElementCentralizer (Q.el d k))) ∧
    ∀ g' ∈ Q.ΓD.subgroupOf (ElementCentralizer (Q.el d k)), ∃ g ∈ (ΓA F).subgroupOf (ElementCentralizer (el γ k)), pT _ _ y hy g = g' := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have memG := (hT F 2).mem two_pos _ l2
  have memD := ((hL F Q).2.2 _ l2).2.2.1
  obtain ⟨w⟩ : Nonempty (RP F) := by
    obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact ⟨⟨v, IsTotallyReal.isReal v⟩⟩
  refine ⟨fun g hg e => ?_, fun g hg => ?_, fun g' hg' => ?_⟩
  · obtain ⟨⟨b, n⟩, h, -⟩ := (memG _).1 (Subgroup.mem_subgroupOf.1 hg)
    have ht : g.1 = el b n := h
    have e1 : y * g.1.2 * y⁻¹ = 1 := congrArg (fun z : ElementCentralizer (Q.el d k) => z.1.2) e
    have e2 : g.1.2 = 1 := by
      have : g.1.2 = y⁻¹ * (y * g.1.2 * y⁻¹) * y := by group
      rw [this, e1]
      group
    rw [ht, latticeElement_snd] at e2
    have hb : b = 1 := r_inj (by rw [e2, map_one]; rfl)
    have e3 : ls (g.1.1.1 w) = 0 := by
      have := congrArg (fun z : ElementCentralizer (Q.el d k) => Multiplicative.toAdd z.1.1 w) e
      exact this
    rw [ht, ls_el_eq_log_det_add, hb] at e3
    have hn : n = 0 := by
      have : (n : ℝ) * (2 * Real.log 2) = 0 := by simpa using e3
      have : (n : ℝ) = 0 := by
        rcases mul_eq_zero.1 this with h0 | h0
        · exact h0
        · exact absurd h0 (by positivity)
      exact_mod_cast this
    exact Subtype.ext (by rw [ht, hb, hn, el]; simp)
  · obtain ⟨⟨b, n⟩, h, -⟩ := (memG _).1 (Subgroup.mem_subgroupOf.1 hg)
    have ht : g.1 = el b n := h
    have cm : Commute (rationalToAdelicGL₄ F _ b).2 (rationalToAdelicGL₄ F _ γ).2 := by
      have := congrArg Prod.snd (mem_centralizer_singleton_iff.1 g.2)
      simp only [Prod.snd_mul, ht, latticeElement_snd] at this
      exact this
    obtain ⟨x, hx⟩ := (hc _ cm).2 ⟨b, rfl⟩
    rw [Subgroup.mem_subgroupOf, pT_eq_quaternion_element hC Q hy g ht hx]
    exact quaternion_element_mem_lattice Q x n
  · obtain ⟨⟨x, n⟩, h, -⟩ := (memD _).1 (Subgroup.mem_subgroupOf.1 hg')
    have ht : g'.1 = Q.el x n := h
    have cm : Commute (y⁻¹ * Q.u x * y) (rationalToAdelicGL₄ F _ γ).2 := by
      have := congrArg Prod.snd (mem_centralizer_singleton_iff.1 g'.2)
      simp only [Prod.snd_mul, ht, el_snd_eq_u] at this
      have hy' := hy
      rw [el_snd_eq_u, latticeElement_snd] at hy'
      rw [hy'] at this
      show y⁻¹ * Q.u x * y * _ = _ * (y⁻¹ * Q.u x * y)
      calc _ = y⁻¹ * (Q.u x * (y * (rationalToAdelicGL₄ F _ γ).2 * y⁻¹)) * y := by group
        _ = y⁻¹ * ((y * (rationalToAdelicGL₄ F _ γ).2 * y⁻¹) * Q.u x) * y := by rw [this]
        _ = _ := by group
    obtain ⟨b, hb⟩ := (hc _ cm).1 ⟨x, by show Q.u x = _; group⟩
    have hx : Q.u x = y * (rationalToAdelicGL₄ F _ b).2 * y⁻¹ := by rw [← hb]; group
    have com : b * γ = γ * b := r_comm (by rw [← hb]; exact cm)
    have tm : el b n ∈ ElementCentralizer (el γ k) := mem_centralizer_singleton_iff.2 (by
      exact mul_central_comm_of_comm _ _ _ _ (scA_log_two_zpow_mul_comm n) (scA_log_two_zpow_mul_comm k) (by rw [← map_mul, com, map_mul]))
    refine ⟨⟨_, tm⟩, latticeElement_mem b n, Subtype.ext ?_⟩
    rw [pT_eq_quaternion_element hC Q hy ⟨_, tm⟩ rfl hx, ht]
end QuaternionJacquetLanglands.EllipticClassComparison
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (ElementCentralizer IsTwistedConjProperMod qm Inv LG IsTwoSidedHaarMeasure IsLocallyConstantCompactSupport₂ TwistedOrbitalIntegral₂ QuotientIntegralExistence QuotientIntegralTransport QuotientIntegralProduct)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.EllipticClassComparison
open Subgroup (mem_centralizer_singleton_iff)
variable {F : Type} [Field F] [NumberField F]
lemma irreducible_charpoly_realComponent (γ : GL (Fin 2) F) (k : ℤ) (w : RP F) (h : Irreducible (γ.val.charpoly.map (AutomorphicRepresentationsGL.reE w))) :
    Irreducible ((el γ k).1.1 w).val.charpoly := by
  obtain ⟨c, c0, e⟩ := OrbitalIntegralVanishing.latticeElement_realComponent_eq_smul γ k w
  rw [e]
  by_contra hn
  have := OrbitalIntegralVanishing.red_scale (inv_ne_zero c0) hn
  rw [smul_smul, inv_mul_cancel₀ c0, one_smul, charpoly_map] at this
  exact this h
lemma ac_smul {X : Type} [MeasurableSpace X] {ν ν₀ : Measure X} {a : NNReal} (ha : a ≠ 0) (h : ν = a • ν₀) : ν₀ ≪ ν := by
  intro s hs
  rw [h, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hs
  exact (mul_eq_zero.1 hs).resolve_left (ENNReal.coe_ne_zero.2 ha)
variable [IsTotallyReal F]
theorem orbitalIntegral_gl2_decomposition (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) [LG (AdelicGL2₂ F)] [LG (FiniteAdelicGL2 F)] [LG RealGL2] (μ : Measure (AdelicGL2₂ F)) [IsTwoSidedHaarMeasure μ] (mf : Measure (FiniteAdelicGL2 F)) [IsTwoSidedHaarMeasure mf]
    (mw : RP F → Measure RealGL2) [∀ u, IsTwoSidedHaarMeasure (mw u)] (he : μ.map (eH F) = mf.prod (Measure.pi mw)) (δ : AdelicGL2₂ F) (pδ : IsTwistedConjProperMod (ElementCentralizer δ).subtype id δ)
    [LG (ElementCentralizer δ)] [LG (ElementCentralizer (eH F δ).1)] [∀ u, LG (ElementCentralizer ((eH F δ).2 u))]
    (ν₁ : Measure (ElementCentralizer (eH F δ).1)) [IsTwoSidedHaarMeasure ν₁] (ν₂ : ∀ u, Measure (ElementCentralizer ((eH F δ).2 u))) [∀ u, IsTwoSidedHaarMeasure (ν₂ u)]
    (φ : RP F → RealGL2 → ℂ) (cφ : ∀ u, IsContinuousCompactSupport₈ (φ u)) (f : FiniteAdelicGL2 F → ℂ) (cf : IsContinuousCompactSupport₈ f) :
    have := SimpleTraceFormula.JacquetLanglandsGeometricSide.isTwoSidedHaarMeasure_map (SimpleTraceFormula.JacquetLanglandsGeometricSide.sT (eH F) δ).symm (ν₁.prod (Measure.pi ν₂))
    TwistedOrbitalIntegral₂ (ElementCentralizer δ).subtype ((ν₁.prod (Measure.pi ν₂)).map (SimpleTraceFormula.JacquetLanglandsGeometricSide.sT (eH F) δ).symm) μ id δ (tn φ f) =
      TwistedOrbitalIntegral₂ (ElementCentralizer (eH F δ).1).subtype ν₁ mf id (eH F δ).1 f * ∏ u, TwistedOrbitalIntegral₂ (ElementCentralizer ((eH F δ).2 u)).subtype (ν₂ u) (mw u) id ((eH F δ).2 u) (φ u) := by
  intro _
  have hh := SimpleTraceFormula.JacquetLanglandsGeometricSide.fac hQT hQP μ mf mw ν₁ ν₂ (eH F) he (ElementCentralizer δ).subtype (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb δ) (ElementCentralizer (eH F δ).1).subtype (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb _)
    (fun u => (ElementCentralizer ((eH F δ).2 u)).subtype) (fun u => SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb _) (SimpleTraceFormula.JacquetLanglandsGeometricSide.sT (eH F) δ) (fun t => rfl) δ f φ cf.1.measurable
    (fun u => (cφ u).1.measurable) (fun t => centralizer_fix t) (fun u t => centralizer_fix t)
    (SimpleTraceFormula.GeometricComparison.int_tw hQM ν₁ mf _ (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb _) (MonoidHom.id _) continuous_id _ f cf.1 cf.2 (fun t => centralizer_fix t) (OrbitalIntegralVanishing.prp_Cz_fst (eH F) δ pδ))
    (fun u => SimpleTraceFormula.GeometricComparison.int_tw hQM (ν₂ u) (mw u) _ (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb _) (MonoidHom.id _) continuous_id _ (φ u) (cφ u).1 (cφ u).2 (fun t => centralizer_fix t)
      (OrbitalIntegralVanishing.prp_Cz_fst (OrbitalIntegralVanishing.eW u) δ pδ))
  have e : (fun y => f (eH F y).1 * ∏ u, φ u ((eH F y).2 u)) = tn φ f := funext fun y => mul_comm _ _
  rw [← e]
  exact hh.2
theorem orbitalIntegral_quaternion_decomposition (hQT : QuotientIntegralTransport) (hQM : QuotientIntegralExistence) [LG (RealCenterTimesFiniteGL2 F)] [LG (FiniteAdelicGL2 F)] (μ' : Measure (RealCenterTimesFiniteGL2 F)) [IsTwoSidedHaarMeasure μ'] (mf : Measure (FiniteAdelicGL2 F)) [IsTwoSidedHaarMeasure mf]
    (he : @Measure.map _ _ mHD Prod.instMeasurableSpace (eD F) μ' = (realCenterLebesgueMeasure F).prod mf) (δ' : RealCenterTimesFiniteGL2 F)
    [LG (ElementCentralizer δ')] [LG (ElementCentralizer δ'.2)] (ν₁ : Measure (ElementCentralizer δ'.2)) [IsTwoSidedHaarMeasure ν₁] (ψ : RP F → ℝ → ℂ) (f : FiniteAdelicGL2 F → ℂ) (mfn : Measurable f)
    (iΦ : Integrable (fun x => f (x⁻¹ * δ'.2 * x)) (qm (ElementCentralizer δ'.2).subtype ν₁ mf)) :
    have := SimpleTraceFormula.JacquetLanglandsGeometricSide.isTwoSidedHaarMeasure_map (sD δ').symm ((realCenterLebesgueMeasure F).prod ν₁)
    TwistedOrbitalIntegral₂ (ElementCentralizer δ').subtype (((realCenterLebesgueMeasure F).prod ν₁).map (sD δ').symm) μ' id δ' (quaternionPureTensor ψ f) =
      (∏ w, ψ w (δ'.1.toAdd w)) * TwistedOrbitalIntegral₂ (ElementCentralizer δ'.2).subtype ν₁ mf id δ'.2 f := by
  intro _
  have hh := orbitalIntegral_central_factor hQT hQM μ' (realCenterLebesgueMeasure F) mf ν₁ (eD F) he (ElementCentralizer δ').subtype (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb δ') (ElementCentralizer δ'.2).subtype (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb _)
    (sD δ') (fun t => rfl) (fun x => f (x⁻¹ * δ'.2 * x)) (mfn.comp (by fun_prop))
    (SimpleTraceFormula.GeometricComparison.inv_tw _ (MonoidHom.id _) _ f fun t => centralizer_fix t) iΦ
  have key : ∀ x : RealCenterTimesFiniteGL2 F, quaternionPureTensor ψ f (x⁻¹ * δ' * x) = (∏ w, ψ w (δ'.1.toAdd w)) * f ((eD F x).2⁻¹ * δ'.2 * (eD F x).2) := fun x => by
    simp only [quaternionPureTensor]
    rw [conj_fst_eq]
    rfl
  simp only [TwistedOrbitalIntegral₂, id, key]
  rw [integral_const_mul, hh]
end QuaternionJacquetLanglands.EllipticClassComparison
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (ElementCentralizer IsTwistedConjProperMod qm Inv LG IsTwoSidedHaarMeasure IsLocallyConstantCompactSupport₂ TwistedOrbitalIntegral₂ QuotientIntegralExistence QuotientIntegralTransport QuotientIntegralProduct)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.EllipticClassComparison
open SimpleTraceFormula.JacquetLanglandsGeometricSide (isTwoSidedHaarMeasure_map)
theorem ellipticClassMatching_of_ellipticOrbitalIntegrals (hELL : EllipticOrbitalIntegrals₂) (hC : ConjugacyClassMatching) (hL : QuaternionUnitsCocompactLattice) (hT : SimpleTraceFormula.AdelicGroupProperties) (hAP : SimpleTraceFormula.AdelicToriProperties) (hQM : QuotientIntegralExistence) (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hS : RealGL2BasicProperties) :
    EllipticClassMatching := by
  intro F _ _ _ Q m γ d k ν E ν' E' t f hMt hirr hν hν' fd fd' ht hf
  have so := hT F 2
  have : LG (AdelicGL2₂ F) := so.lgA
  have : LG (FiniteAdelicGL2 F) := so.lgF
  have : LG RealGL2 := hS.1
  have : LG (RealCenterTimesFiniteGL2 F) := (hL F Q).1
  have : IsTwoSidedHaarMeasure m.μ := so.uhA _ m.hμ
  have : IsTwoSidedHaarMeasure m.μ' := (hL F Q).2.1 _ m.hμ'
  have : IsTwoSidedHaarMeasure m.mf := so.uhF _ m.hf
  have : ∀ w, IsTwoSidedHaarMeasure (m.mw w) := fun w => hS.2.1 _ (m.hw w).1
  have : Countable (ΓA F) := so.cnt _
  have : IsEmpty (CP F) := NaturalCharacterExpressions.complexPlaces_isEmpty
  obtain ⟨w₀⟩ : Nonempty (RP F) := by
    obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact ⟨⟨v, IsTotallyReal.isReal v⟩⟩
  have sep : γ.val.charpoly.Separable := (Polynomial.separable_map _).1 (hirr w₀).separable
  obtain ⟨pδ, cδ⟩ := OrbitalIntegralVanishing.prp_and_centralizer_comm_of_separable hAP sep k
  obtain ⟨y, hy0, hcom⟩ := (hC F Q).2.2.2.2 γ d hMt sep
  have hy : (Q.el d k).2 = y * (el γ k).2 * y⁻¹ := by rw [ClassContributionLimits.el_snd_eq_u, ClassContributionLimits.latticeElement_snd]; exact hy0
  have hls : ∀ u, ls ((eH F (el γ k)).2 u) = (Q.el d k).1.toAdd u := fun u => by
    rw [quaternion_element_fst_apply, (hC F Q).2.2.2.1 γ d hMt u]
    exact ls_el_eq_log_det_add γ k u
  replace fd : IsFundamentalDomain ((ΓA F).subgroupOf (ElementCentralizer (el γ k))) E ν := fd
  replace fd' : IsFundamentalDomain (Q.ΓD.subgroupOf (ElementCentralizer (Q.el d k))) E' ν' := fd'
  generalize hδ : el γ k = δ at *
  generalize hδ' : Q.el d k = δ' at *
  have : LG (ElementCentralizer δ) := LG.sub _ (OrbitalIntegralVanishing.isClosed_centralizer_of_continuousMul δ)
  have : LG (ElementCentralizer δ') := LG.sub _ (OrbitalIntegralVanishing.isClosed_centralizer_of_continuousMul δ')
  have : LG (ElementCentralizer δ'.2) := LG.sub _ (OrbitalIntegralVanishing.isClosed_centralizer_of_continuousMul _)
  have : LG (ElementCentralizer (eH F δ).1) := LG.sub _ (OrbitalIntegralVanishing.isClosed_centralizer_of_continuousMul _)
  have : ∀ u, LG (ElementCentralizer ((eH F δ).2 u)) := fun u => LG.sub _ (OrbitalIntegralVanishing.isClosed_centralizer_of_continuousMul _)
  have irr : ∀ u, Irreducible ((eH F δ).2 u).val.charpoly := fun u => hδ ▸ irreducible_charpoly_realComponent γ k u (hirr u)
  choose ν₂ c h1 h2 h3 using fun u => ex_nu (irr u)
  have cu : ∀ u, ∀ a b : ElementCentralizer ((eH F δ).2 u), a * b = b * a := fun u a b =>
    Subtype.ext (SimpleTraceFormula.ProperConjugation.elementCentralizer_comm_of_separable two_pos (irr u).separable _ a.2 _ b.2)
  have cf : ∀ a b : ElementCentralizer (eH F δ).1, a * b = b * a := OrbitalIntegralVanishing.comm_fst (eH F) δ cδ
  have : ∀ u, IsTwoSidedHaarMeasure (ν₂ u) := fun u => by
    have := h1 u
    exact SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' _ (cu u)
  let ν₁ : Measure (ElementCentralizer (eH F δ).1) := Measure.haar
  have : IsTwoSidedHaarMeasure ν₁ := SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' _ cf
  have : IsTwoSidedHaarMeasure ν := SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' ν fun a b => Subtype.ext (cδ _ a.2 _ b.2)
  have hy' : δ'.2 = y * (eH F δ).1 * y⁻¹ := hy
  let z := cz y hy'
  have cz' : ∀ a b : ElementCentralizer δ'.2, a * b = b * a := fun a b => by
    have := congrArg z (cf (z.symm a) (z.symm b))
    simpa using this
  have : IsTwoSidedHaarMeasure ν' := SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' ν' fun a b => (sD δ').injective (by
    rw [map_mul, map_mul]
    exact Prod.ext (mul_comm _ _) (cz' _ _))
  let s := SimpleTraceFormula.JacquetLanglandsGeometricSide.sT (eH F) δ
  let ν₀ := (ν₁.prod (Measure.pi ν₂)).map s.symm
  have : IsTwoSidedHaarMeasure ν₀ := isTwoSidedHaarMeasure_map s.symm _
  let ν₁' := ν₁.map z
  have : IsTwoSidedHaarMeasure ν₁' := isTwoSidedHaarMeasure_map z ν₁
  let ν₀' := ((realCenterLebesgueMeasure F).prod ν₁').map (sD δ').symm
  have : IsTwoSidedHaarMeasure ν₀' := isTwoSidedHaarMeasure_map (sD δ').symm _
  have ea := Measure.isMulLeftInvariant_eq_smul ν ν₀
  have a0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure ν ν₀).ne'
  have ea' := Measure.isMulLeftInvariant_eq_smul ν' ν₀'
  have a0' := (Measure.haarScalarFactor_pos_of_isHaarMeasure ν' ν₀').ne'
  have fd₀ := fd.mono (ac_smul a0 ea)
  have fd₀' := fd'.mono (ac_smul a0' ea')
  subst hδ hδ'
  obtain ⟨inj, mp, sur⟩ := lat hL hT hC Q hy hcom
  let p := pT (el γ k) (Q.el d k) y hy
  have pc : Continuous p := pT_cont _ _ y hy
  have hmap : ν₀.map p = (∏ u, c u) • ν₀' := map_core ν₁ ν₂ c (fun u t => ls t.1)
    (fun u => (continuous_ls.comp continuous_subtype_val).measurable) h3 z z.continuous.measurable Multiplicative.ofAdd of_meas (realCenterLebesgueMeasure F) rfl
    s.toHomeomorph.toMeasurableEquiv (sD _).toHomeomorph.toMeasurableEquiv p pc.measurable (fun t => rfl)
  have := ClassContributionLimits.cnt_sub (ΓA F) (ElementCentralizer (el γ k))
  have hv := vol_eq p pc _ _ inj mp sur ν₀ ν₀' _ hmap fd₀ fd₀'
  have he := map_eH_eq_prod m.μ m.mw m.mf m.pr
  have he' := map_productEquiv_measure_eq_prod m.μ' m.mf m.pr'
  let φ : RP F → RealGL2 → ℂ := fun u => t u true - t u false
  have cφ : ∀ u, IsContinuousCompactSupport₈ (φ u) := fun u => ⟨(ClassContributionLimits.pair_cc hS (ht u) true).1.sub (ClassContributionLimits.pair_cc hS (ht u) false).1,
    (ClassContributionLimits.pair_cc hS (ht u) true).2.sub (ClassContributionLimits.pair_cc hS (ht u) false).2⟩
  have cfn : IsContinuousCompactSupport₈ f := ⟨hf.1.continuous, hf.2⟩
  let ψ : RP F → ℝ → ℂ := fun u => mt (m.κ u) (t u)
  have Lh : TwistedOrbitalIntegral₂ (ElementCentralizer (el γ k)).subtype ν₀ m.μ id (el γ k) (tn φ f) = _ :=
    orbitalIntegral_gl2_decomposition hQT hQP hQM m.μ m.mf m.mw he (el γ k) pδ ν₁ ν₂ φ cφ f cfn
  have iΦ := orbitalIntegral_conj hQT m.mf y hy' ν₁ ν₁' rfl f cfn.1.measurable
    (SimpleTraceFormula.GeometricComparison.int_tw hQM ν₁ m.mf _ (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb _) (MonoidHom.id _) continuous_id _ f cfn.1 cfn.2 (fun t => centralizer_fix t)
      (OrbitalIntegralVanishing.prp_Cz_fst (eH F) _ pδ))
  have Rh : TwistedOrbitalIntegral₂ (ElementCentralizer (Q.el d k)).subtype ν₀' m.μ' id (Q.el d k) (quaternionPureTensor ψ f) = _ :=
    orbitalIntegral_quaternion_decomposition hQT hQM m.μ' m.mf he' (Q.el d k) ν₁' ψ f cfn.1.measurable iΦ.1
  have A : (ν.real E : ℂ) * TwistedOrbitalIntegral₂ (ElementCentralizer (el γ k)).subtype ν m.μ id (el γ k) (tn φ f) =
      ν₀.real E * TwistedOrbitalIntegral₂ (ElementCentralizer (el γ k)).subtype ν₀ m.μ id (el γ k) (tn φ f) :=
    volume_mul_orbitalIntegral_eq hQT m.μ (ElementCentralizer (el γ k)).subtype (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb _) ν ν₀ _ a0 ea (fun x => tn φ f (x⁻¹ * el γ k * x))
      ((ClassContributionLimits.continuous_compactSupport_pureTensor cφ hf).1.comp (by fun_prop)).measurable (SimpleTraceFormula.GeometricComparison.inv_tw _ (MonoidHom.id _) _ _ fun t => centralizer_fix t) E
  have B : (ν'.real E' : ℂ) * TwistedOrbitalIntegral₂ (ElementCentralizer (Q.el d k)).subtype ν' m.μ' id (Q.el d k) (quaternionPureTensor ψ f) =
      ν₀'.real E' * TwistedOrbitalIntegral₂ (ElementCentralizer (Q.el d k)).subtype ν₀' m.μ' id (Q.el d k) (quaternionPureTensor ψ f) :=
    volume_mul_orbitalIntegral_eq hQT m.μ' (ElementCentralizer (Q.el d k)).subtype (SimpleTraceFormula.JacquetLanglandsGeometricSide.sub_emb _) ν' ν₀' _ a0' ea' (fun x => quaternionPureTensor ψ f (x⁻¹ * Q.el d k * x))
      ((ClassContributionLimits.continuous_compactSupport_quaternionPureTensor (fun w => ClassContributionLimits.continuous_compactSupport_mt_of_isPair hS (ht w) _) hf).1.comp (by fun_prop)).measurable
      (SimpleTraceFormula.GeometricComparison.inv_tw _ (MonoidHom.id _) _ _ fun t => centralizer_fix t) E'
  have hell : ∀ u, (c u : ℂ) * TwistedOrbitalIntegral₂ (ElementCentralizer ((eH F (el γ k)).2 u)).subtype (ν₂ u) (m.mw u) id ((eH F (el γ k)).2 u) (φ u) =
      (-1) * ψ u ((Q.el d k).1.toAdd u) := fun u => by
    have e := hELL (m.mw u) (m.hw u).1 (m.κ u) (m.hw u).2.2 ((eH F (el γ k)).2 u) (ν₂ u) (c u) (irr u) (h1 u) (h3 u) (t u) (ht u)
    rw [hls u] at e
    simp only [ψ, mt]
    rw [e]
    ring
  have hprod : (((∏ u, c u : NNReal) : ℝ) : ℂ) * ∏ u, TwistedOrbitalIntegral₂ (ElementCentralizer ((eH F (el γ k)).2 u)).subtype (ν₂ u) (m.mw u) id ((eH F (el γ k)).2 u) (φ u) =
      (-1) ^ Fintype.card (RP F) * ∏ w, ψ w ((Q.el d k).1.toAdd w) := by
    push_cast
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun u _ => hell u, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  change (ν.real E : ℂ) * TwistedOrbitalIntegral₂ (ElementCentralizer (el γ k)).subtype ν m.μ id (el γ k) (tn φ f) =
    (-1) ^ Fintype.card (RP F) * (ν'.real E' : ℂ) * TwistedOrbitalIntegral₂ (ElementCentralizer (Q.el d k)).subtype ν' m.μ' id (Q.el d k) (quaternionPureTensor ψ f)
  rw [A, mul_assoc, B, Lh, Rh, iΦ.2, hv]
  push_cast at hprod ⊢
  linear_combination ((ν₀'.real E' : ℂ) * TwistedOrbitalIntegral₂ (ElementCentralizer (eH F (el γ k)).1).subtype ν₁ m.mf id (eH F (el γ k)).1 f) * hprod
end QuaternionJacquetLanglands.EllipticClassComparison
end
end
