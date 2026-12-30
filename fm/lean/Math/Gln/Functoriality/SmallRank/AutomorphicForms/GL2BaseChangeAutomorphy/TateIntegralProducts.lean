import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.VoronoiTateStatement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.WhittakerCoefficient
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.TwoVariableEquation
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical NNReal ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.TateProductIntegrals
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psi)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ ArchimedeanFourierTransform₂ Ff μR μF μI μf)
open RankinSelbergTheory.EisensteinWhittakerGL2 (ArchimedeanIdele)
open WeilDeligneTheory (ptV Pt)
open WeilDeligneTheory.F (od)
theorem step {G : Type} [CommGroup G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    {U V : Set G} (o : G → ℤ) (t : ℤ → G) (hV : MeasurableSet V) (h : ∀ n x, t n * x ∈ V ↔ x ∈ U ∧ o x = n)
    {f : G → ℂ} (hf : ∀ n x, f (t n * x) = f x) (i : IntegrableOn f V μ) {g : ℤ → ℂ} {S : ℂ} (s : HasSum g S) :
    IntegrableOn (fun x => g (o x) * f x) U μ ∧ ∫ x in U, g (o x) * f x ∂μ = S * ∫ x in V, f x ∂μ := by
  let A : ℤ → Set G := fun n => (t n * ·) ⁻¹' V
  have eU : U = ⋃ n, A n := Set.ext fun x => ⟨fun hx => mem_iUnion.2 ⟨o x, (h _ _).2 ⟨hx, rfl⟩⟩,
    fun hx => let ⟨n, e⟩ := mem_iUnion.1 hx; ((h n x).1 e).1⟩
  have mA : ∀ n, MeasurableSet (A n) := fun n => measurable_const_mul _ hV
  have P := fun n => measurePreserving_mul_left μ (t n)
  have E := fun n => measurableEmbedding_mulLeft (t n)
  have e : ∀ n, EqOn (fun x => g n * f (t n * x)) (fun x => g (o x) * f x) (A n) := fun n x hx => by
    simp only [hf, ((h n x).1 hx).2]
  have i1 : ∀ n, IntegrableOn (fun x => g (o x) * f x) (A n) μ := fun n =>
    IntegrableOn.congr_fun ((((P n).integrableOn_comp_preimage (E n)).2 i).const_mul (g n)) (e n) (mA n)
  have v1 : ∀ n, ∫ x in A n, g (o x) * f x ∂μ = g n * ∫ x in V, f x ∂μ := fun n => by
    rw [← setIntegral_congr_fun (mA n) (e n), integral_const_mul, (P n).setIntegral_preimage_emb (E n)]
  have v2 : ∀ n, ∫ x in A n, ‖g (o x) * f x‖ ∂μ = ‖g n‖ * ∫ x in V, ‖f x‖ ∂μ := fun n => by
    rw [← setIntegral_congr_fun (f := fun x => ‖g n‖ * ‖f (t n * x)‖) (mA n) fun x hx => by
      exact (norm_mul _ _).symm.trans (congrArg Norm.norm (e n hx)), integral_const_mul, (P n).setIntegral_preimage_emb (E n) fun x => ‖f x‖]
  have I : IntegrableOn (fun x => g (o x) * f x) (⋃ n, A n) μ :=
    integrableOn_iUnion_of_summable_integral_norm i1 (by simp only [v2]; exact s.summable.norm.mul_right _)
  rw [eU]
  refine ⟨I, (hasSum_integral_iUnion mA (fun a b n => Set.disjoint_left.2 fun x p q =>
    n (((h a x).1 p).2.symm.trans ((h b x).1 q).2)) I).unique ?_⟩
  simp only [v1]; exact s.mul_right _
instance emp {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] : IsEmpty (RP K) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
section fin
variable {L : CharactersWithLocalConditions.Fld} [NumberField L]
def eU (w : Pl L) : (FiniteAdeles₄ L)ˣ →* (ptV L w).Kˣ := Units.map (ev w).toMonoidHom
def FiniteIdelesUnitOutside (T : Finset (Pl L)) : Set (FiniteAdeles₄ L)ˣ := {x | ∀ w ∉ T, ‖ev w x.val‖ = 1}
theorem measurableSet_Uf (T : Finset (Pl L)) : MeasurableSet (FiniteIdelesUnitOutside T) := by
  refine IsClosed.measurableSet ?_
  simp only [FiniteIdelesUnitOutside, ofPred_forall]
  exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_eq ((ev_cont w).comp Units.continuous_val).norm continuous_const
theorem finiteIdelesUnitOutside_empty : FiniteIdelesUnitOutside (∅ : Finset (Pl L)) = IntegralFiniteAdeleUnits L := Set.ext fun x => by
  have k : ∀ w, ‖ev w x.val‖ * ‖ev w (x⁻¹).val‖ = 1 := fun w => by rw [← norm_mul, ← map_mul]; simp
  refine ⟨fun h => ⟨fun w => (h w (by simp)).le, fun w => ?_⟩, fun h w _ => le_antisymm (h.1 w) ?_⟩
  · have := k w; rw [h w (by simp), one_mul] at this; exact this.le
  · have := h.2 w; nlinarith [k w, norm_nonneg (ev w x.val)]
theorem od0 {x : Pt} (a : x.Kˣ) : ‖a.val‖ = 1 ↔ od a = 0 :=
  ⟨fun h => LocalCoefficients.Loc.od_eq_of_norm_eq₂ (by simpa using h), fun h => by rw [LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, h]; simp⟩
theorem evalUnit_localIdele_self (w : Pl L) (a) : eU w (localIdeleEmbedding₂ w a).2 = a := Units.ext (ev_update_self w 1 _)
theorem evalUnit_localIdele_of_ne {w u : Pl L} (h : u ≠ w) (a) : eU u (localIdeleEmbedding₂ w a).2 = 1 := Units.ext ((ev_update_ne h _ _).trans (map_one _))
theorem integral_prod_finiteIdelesUnitOutside (μ : Measure (FiniteAdeles₄ L)ˣ) [μ.IsHaarMeasure] (g : Pl L → ℤ → ℂ) (S : Pl L → ℂ) (T : Finset (Pl L))
    (h : ∀ w ∈ T, HasSum (g w) (S w)) : IntegrableOn (fun x => ∏ w ∈ T, g w (od (eU w x))) (FiniteIdelesUnitOutside T) μ ∧
    ∫ x in FiniteIdelesUnitOutside T, ∏ w ∈ T, g w (od (eU w x)) ∂μ = (∏ w ∈ T, S w) * μ.real (IntegralFiniteAdeleUnits L) := by
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, finiteIdelesUnitOutside_empty]; exact ⟨integrableOn_const isCompact_UO.measure_lt_top.ne, by simp⟩
  | insert w T hw ih =>
    obtain ⟨i, e⟩ := ih fun u hu => h u (Finset.mem_insert_of_mem hu)
    simp only [Finset.prod_insert hw, mul_assoc]
    rw [← e]
    refine step μ (fun x => od (eU w x)) (fun n => (localIdeleEmbedding₂ w (SymplecticTransfer.unif w ^ (-n))).2) (measurableSet_Uf T) (fun n x => ?_) (fun n x => ?_) i
      (h w (Finset.mem_insert_self _ _))
    · have a : ∀ u, u ≠ w → ev u ((localIdeleEmbedding₂ w (SymplecticTransfer.unif w ^ (-n))).2 * x).val = ev u x.val := fun u hu =>
        congrArg Units.val (show eU u _ = eU u x by rw [map_mul, evalUnit_localIdele_of_ne hu, one_mul])
      have b : ‖ev w ((localIdeleEmbedding₂ w (SymplecticTransfer.unif w ^ (-n))).2 * x).val‖ = 1 ↔ od (eU w x) = n := by
        refine (od0 (eU w _)).trans ?_
        rw [map_mul, evalUnit_localIdele_self, WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, show od (SymplecticTransfer.unif w) = 1 from LocalCoefficients.Loc.od_uniformizer (ptV L w)]; omega
      refine ⟨fun H => ⟨fun u hu => ?_, b.1 (H w hw)⟩, fun H u hu => ?_⟩
      · rw [Finset.mem_insert, not_or] at hu; rw [← a u hu.1]; exact H u hu.2
      · by_cases c : u = w
        · rw [c]; exact b.2 H.2
        · rw [a u c]; exact H.1 u (by simp [c, hu])
    · exact Finset.prod_congr rfl fun u hu => by rw [map_mul, evalUnit_localIdele_of_ne (show u ≠ w from fun c => hw (c ▸ hu)), one_mul]
theorem chi_fac {T : Finset (Pl L)} {α : IdeleGroup₃ L →* ℂˣ} (h : UnC T α) {x : IdeleGroup₃ L} (hx : x ∈ IdelesUnitOutside T) :
    (α x : ℂ) = α (x.1, 1) * ∏ w ∈ T, (lc1 α w (eU w x.2) : ℂ) := by
  have j : ∀ (w : Pl L) b, WeilDeligneTheory.F.atI w b = localIdeleEmbedding₂ w b := fun w b => WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_unique (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele w b) (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion w b)
  have t := ((Units.continuous_val.comp h.1).tendsto _).comp (WeilDeligneTheory.F.tends_prod (K := L) x)
  have : (α (1, x.2) : ℂ) = ∏ w ∈ T, (lc1 α w (eU w x.2) : ℂ) := by
    refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ((eventually_ge_atTop T).mono fun S hS => ?_))
    simp only [Function.comp, map_prod, Units.coe_prod, j]
    refine (Finset.prod_subset hS fun w _ hw => ?_).trans (Finset.prod_congr rfl fun w _ => rfl)
    rw [show lc1 α w (eU w x.2) = 1 from h.2.2 w hw (eU w x.2) (hx w hw), Units.val_one]
  rw [← this, ← Units.val_mul, ← map_mul]; simp
theorem ab_fac [IsTotallyComplex L] {T : Finset (Pl L)} {x : IdeleGroup₃ L} (hx : x ∈ IdelesUnitOutside T) (s : ℂ) :
    (abI x : ℂ) ^ s = (∏ w, ((‖(x.1.2 w).val‖ ^ 2 : ℝ) : ℂ) ^ s) * ∏ w ∈ T, (‖(eU w x.2).val‖ : ℂ) ^ s := by
  rw [← Lc.cpow_prod _ _ fun _ => by positivity, ← Lc.cpow_prod _ _ fun _ => norm_nonneg _,
    ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← Complex.ofReal_mul, abI,
    finprod_eq_prod_of_mulSupport_subset (s := T) _ fun w hw => by_contra fun c => hw (hx w c)]
  simp; rfl
end fin
section arch
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
def vC (x : ArchimedeanIdele K) (w : CP K) : ℂ := x.2 w
def complexInverseNormProduct (x : ArchimedeanIdele K) : ℝ := ∏ w, (‖vC x w‖ ^ 2)⁻¹
theorem vC_emb : IsOpenEmbedding (vC (K := K)) :=
  (IsOpenEmbedding.piMap fun _ : CP K => Units.isOpenEmbedding_val (R := ℂ)).comp (Homeomorph.uniqueProd (RP K → ℝˣ) _).isOpenEmbedding
theorem complexInverseNormProduct_pos (x : ArchimedeanIdele K) : 0 < complexInverseNormProduct x := Finset.prod_pos fun v _ => inv_pos.2 (pow_pos (norm_pos_iff.2 (x.2 v).ne_zero) 2)
theorem continuous_complexInverseNormProduct : Continuous (complexInverseNormProduct (K := K)) := continuous_finsetProd _ fun v _ =>
  (((continuous_apply v).comp vC_emb.continuous).norm.pow 2).inv₀ fun x => (pow_pos (norm_pos_iff.2 (x.2 v).ne_zero) 2).ne'
theorem arch : ∃ m : Measure (ArchimedeanIdele K), m.IsHaarMeasure ∧ ∀ F : CP K → ℂ → ℂ,
    ∫ x, ∏ w, F w (x.2 w) ∂m = ∏ w, ∫ z, F w z * ((‖z‖ ^ 2)⁻¹ : ℝ) := by
  refine ⟨_, RankinSelbergTheory.GodementJacquetTestFunction₂.haar_of (lam := volume) vC_emb continuous_complexInverseNormProduct complexInverseNormProduct_pos (fun a b => ?_) (L := fun A y => vC A * y)
    (fun A => measurable_const_mul _) (fun _ _ => rfl) (fun A y => funext fun w => by simp [vC]) fun A => ?_, fun F => ?_⟩
  · simp only [complexInverseNormProduct, vC, Prod.snd_mul, Pi.mul_apply, Units.val_mul, norm_mul, mul_pow, mul_inv, Finset.prod_mul_distrib]
  · let f : (CP K → ℂ) →ₗ[ℝ] CP K → ℂ := LinearMap.pi fun v => (Algebra.lmul ℝ ℂ (vC A v)).comp (LinearMap.proj v)
    have d : LinearMap.det f = (complexInverseNormProduct A)⁻¹ := by
      rw [LinearMap.det_pi, complexInverseNormProduct, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun v _ => by
        rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, inv_inv]
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (CP K → ℂ)) (f := f) (by rw [d]; exact (inv_pos.2 (complexInverseNormProduct_pos A)).ne')
    rw [d, inv_inv, abs_of_pos (complexInverseNormProduct_pos A)] at this
    exact this
  · have he := (vC_emb (K := K)).measurableEmbedding
    have Rm : Measurable fun y : CP K → ℂ => ∏ w, (‖y w‖ ^ 2)⁻¹ := by fun_prop
    have := he.integral_map (μ := RankinSelbergTheory.GodementJacquetTestFunction₂.PullbackDensityMeasure volume vC complexInverseNormProduct) fun y => ∏ w, F w (y w)
    rw [RankinSelbergTheory.GodementJacquetTestFunction₂.map_Hm_eq_withDensity (j := complexInverseNormProduct) vC_emb Rm (fun _ => rfl) (fun y hy => ?_) continuous_complexInverseNormProduct,
      integral_withDensity_eq_integral_toReal_smul Rm.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)] at this
    · refine this.symm.trans ?_
      rw [← integral_fintype_prod_volume_eq_prod]
      refine integral_congr_ae (.of_forall fun y => ?_)
      beta_reduce
      rw [ENNReal.toReal_ofReal (by positivity), Finset.prod_mul_distrib, Complex.real_smul, mul_comm]; simp
    · by_contra c
      exact hy ⟨(1, fun w => Units.mk0 (y w) fun e => c (Finset.prod_eq_zero (Finset.mem_univ w) (by simp [e]))), rfl⟩
end arch
theorem split {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsTotallyComplex L] (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] : ∃ c : ℂ, c ≠ 0 ∧
    ∀ (T : Finset (Pl L)) (F : CP L → ℂ → ℂ) (g : Pl L → ℤ → ℂ) (S : Pl L → ℂ) (f : IdeleGroup₃ L → ℂ), (∀ w ∈ T, HasSum (g w) (S w)) →
    (∀ x ∈ IdelesUnitOutside T, f x = (∏ w, F w (x.1.2 w)) * ∏ w ∈ T, g w (od (eU w x.2))) →
    ∫ x in IdelesUnitOutside T, f x ∂m = c * ((∏ w, ∫ z, F w z * ((‖z‖ ^ 2)⁻¹ : ℝ)) * ∏ w ∈ T, S w) := by
  obtain ⟨m1, _, e1⟩ := arch (K := L)
  let μ : Measure (FiniteAdeles₄ L)ˣ := Measure.haar
  obtain ⟨c, c0, e⟩ := RankinSelbergTheory.EisensteinWhittakerGL2.prodInt (mX := RankinSelbergTheory.measurableSpace_infiniteAdele) RankinSelbergTheory.EisensteinWhittakerGL2.iaM m m1 μ
  refine ⟨c * μ.real (IntegralFiniteAdeleUnits L), mul_ne_zero (by exact_mod_cast c0) (by
    exact_mod_cast (ENNReal.toReal_pos (isOpen_integralFiniteAdeleUnits.measure_ne_zero μ ⟨1, one_mem _⟩) isCompact_UO.measure_lt_top.ne).ne'),
    fun T F g S f h hf => ?_⟩
  have mU : MeasurableSet (IdelesUnitOutside T) := continuous_snd.measurable (measurableSet_Uf T)
  have := e (fun x => ∏ w, F w (x.2 w)) ((FiniteIdelesUnitOutside T).indicator fun x => ∏ w ∈ T, g w (od (eU w x)))
  rw [integral_indicator (measurableSet_Uf T), e1, (integral_prod_finiteIdelesUnitOutside μ g S T h).2] at this
  rw [setIntegral_congr_fun mU hf, ← integral_indicator mU]
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (this.trans (by ring))
  by_cases c : x ∈ IdelesUnitOutside T
  · simp only [indicator_of_mem c, indicator_of_mem (show x.2 ∈ FiniteIdelesUnitOutside T from c)]
  · simp only [indicator_of_notMem c, indicator_of_notMem (show x.2 ∉ FiniteIdelesUnitOutside T from c), mul_zero]
end CyclicBaseChange.E.TateProductIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical NNReal ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.TateProductIntegrals
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psi)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ ArchimedeanFourierTransform₂ Ff μR μF μI μf)
open RankinSelbergTheory.EisensteinWhittakerGL2 (ArchimedeanIdele)
open WeilDeligneTheory (ptV Pt)
open WeilDeligneTheory.F (od)
open scoped ContDiff FourierTransform
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel pf cS)
def IsSmoothCompactBump (f : ℂ → ℂ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f
theorem IsSmoothCompactBump.tc {f} (h : IsSmoothCompactBump f) : BaseChangeAndInduction.Pc.TC f ∧ BaseChangeAndInduction.Pc.TC (BaseChangeAndInduction.Pc.FT f) :=
  ⟨BaseChangeAndInduction.Pc.TC_of_schwartz (h.2.toSchwartzMap h.1), BaseChangeAndInduction.Pc.TC_fourier_of_schwartz (h.2.toSchwartzMap h.1)⟩
theorem IsSmoothCompactBump.inv {f} (h : IsSmoothCompactBump f) : BaseChangeAndInduction.Pc.FT (BaseChangeAndInduction.Pc.FT f) 0 = f 0 / 4 := by
  let g := h.2.toSchwartzMap h.1
  have e : BaseChangeAndInduction.Pc.FT f = fun y => (𝓕 g) (-2 * starRingEnd ℂ y) := funext (BaseChangeAndInduction.Pc.ft_eq g)
  have i := congrFun (g.continuous.fourierInv_fourier_eq g.integrable (𝓕 g).integrable) 0
  rw [Real.fourierInv_eq] at i
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at i
  have c := Complex.conjLIE.measurePreserving.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding
    fun y => (𝓕 g) ((-2 : ℝ) • y)
  replace c := c.trans (Measure.integral_comp_smul volume (fun y : ℂ => (𝓕 g) y) (-2 : ℝ))
  rw [BaseChangeAndInduction.Pc.FT, e]
  simp only [mul_zero, BaseChangeAndInduction.Pc.psi_zero, mul_one]
  refine Eq.trans (integral_congr_ae (.of_forall fun y => by simp)) (c.trans ?_)
  refine (congrArg (HSMul.hSMul _) i).trans ?_
  show _ • f 0 = _
  norm_num; ring
theorem exists_bump_tateIntegral_ne_zero (l : ℤ) (w : ℂ) : ∃ f, IsSmoothCompactBump f ∧ BaseChangeAndInduction.Pc.TT l w f ≠ 0 := by
  by_contra! n
  have := (isOpen_ne (x := (0 : ℂ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := chC l (w - 1))
    ((Loc.contDiffOn_complexCharHom l (w - 1)).continuousOn.locallyIntegrableOn isOpen_ne.measurableSet) fun g a b _ =>
      n (fun x => g x) ⟨Complex.ofRealCLM.contDiff.comp a, b.comp_left Complex.ofReal_zero⟩
  obtain ⟨z, a, b⟩ := (this.and BaseChangeAndInduction.Pc.ae_ne0).exists
  have := LocalHarmonicAnalysis.Lr.Z.chC_norm l (w - 1) b
  rw [a b, norm_zero] at this
  exact (Real.rpow_pos_of_pos (norm_pos_iff.2 b) _).ne this
section
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {ι : Type} [Fintype ι] [DecidableEq ι]
def archimedeanProductFunction₂ (f : ι → CP K → ℂ → ℂ) (x : ArchimedeanRowVector K ι) : ℂ := ∏ i, ∏ w, f i w ((x i).2 w)
theorem exists_schwartzMap_eq_aF {f : ι → CP K → ℂ → ℂ} (h : ∀ i w, IsSmoothCompactBump (f i w)) : ∃ a : SchwartzMap (ArchimedeanRowVector K ι) ℂ, ⇑a = archimedeanProductFunction₂ f := by
  have s : HasCompactSupport (archimedeanProductFunction₂ f) := HasCompactSupport.intro (isCompact_univ_pi fun i =>
    (Set.toFinite (univ : Set (RP K → ℝ))).isCompact.prod (isCompact_univ_pi fun w => (h i w).2.isCompact)) fun x hx => by
      by_contra c
      exact hx fun i _ => ⟨trivial, fun w _ => subset_tsupport _
        (Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 c i (Finset.mem_univ _)) w (Finset.mem_univ _))⟩
  exact ⟨s.toSchwartzMap (contDiff_prod fun i _ => contDiff_prod fun w _ => (h i w).1.comp (by fun_prop)), rfl⟩
def eV : ArchimedeanRowVector K (Fin 1) ≃L[ℝ] (CP K → ℂ) := (ContinuousLinearEquiv.funUnique _ ℝ _).trans (ContinuousLinearEquiv.uniqueProd ℝ _ _)
theorem exists_const_fourier_product_fin_one : ∃ c : ℂ, ∀ (f : CP K → ℂ → ℂ), ArchimedeanFourierTransform₂ (archimedeanProductFunction₂ fun _ : Fin 1 => f) = fun y => c * archimedeanProductFunction₂ (fun _ w => BaseChangeAndInduction.Pc.FT (f w)) y := by
  have := (eV (K := K)).isAddHaarMeasure_map (μI K (Fin 1))
  have h := Measure.isAddLeftInvariant_eq_smul ((μI K (Fin 1)).map eV) volume
  refine ⟨(Measure.addHaarScalarFactor ((μI K (Fin 1)).map eV) volume : ℂ), fun f => funext fun y => ?_⟩
  have k := (eV (K := K)).toHomeomorph.measurableEmbedding.integral_map (μ := μI K (Fin 1))
    fun u => ∏ w, f w (u w) * BaseChangeAndInduction.Pc.psi (u w * (y 0).2 w)
  erw [h, integral_smul_nnreal_measure, integral_fintype_prod_volume_eq_prod fun w z => f w z * BaseChangeAndInduction.Pc.psi (z * (y 0).2 w)] at k
  rw [NNReal.smul_def, Complex.real_smul] at k
  simp only [archimedeanProductFunction₂, Fin.prod_univ_one]
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) k.symm
  simp only [Finset.prod_mul_distrib, BaseChangeAndInduction.Pc.psi, ← Complex.exp_sum, ← Finset.mul_sum, Circle.coe_exp, trI, dotProduct]
  refine congrArg₂ _ (Fin.prod_univ_one _) (congrArg _ ?_)
  simp [eV, Finset.mul_sum, mul_right_comm _ Complex.I, -Finset.sum_sub_distrib]
end
section
variable {K : Type} [Field K] [NumberField K]
def F1 (f : AdeleRingProduct K → ℂ) (y : AdeleRingProduct K) : ℂ := ∫ x, f x * χK K (x * y) ∂(μR K).prod (μF K)
theorem sw_prod_eq_F1_mul_F1 (f : Fin 2 → AdeleRingProduct K → ℂ) (p) : swappedFourierTransform (fun p => ∏ i, f i (p i)) p = F1 (f 1) (p 0) * F1 (f 0) (p 1) := by
  have := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => (μR K).prod (μF K)) fun i x => f i x * χK K (x * ![p 1, p 0] i)
  simp only [Fin.prod_univ_two, cons_val_zero, cons_val_one] at this
  rw [F1, F1, mul_comm, ← this]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [Fin.prod_univ_two, AddChar.map_add_eq_mul, mul_comm (p 0)]; ring
theorem F1_mul_eq_FI_mul_Ff (a : ArchimedeanRowVector K (Fin 1) → ℂ) (b : (Fin 1 → FiniteAdeles₄ K) → ℂ) (y : AdeleRingProduct K) :
    F1 (fun x => a (fun _ => x.1) * b fun _ => x.2) y = ArchimedeanFourierTransform₂ a (fun _ => y.1) * Ff b fun _ => y.2 := by
  have := integral_fintype_prod_eq_prod (μ := fun _ : Fin 1 => (μR K).prod (μF K))
    fun i x => a (fun _ => x.1) * b (fun _ => x.2) * χK K (x * y)
  simp only [Fin.prod_univ_one] at this
  rw [F1, ← this]
  refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_)) (congrFun (RankinSelbergTheory.D.fourier_pure_tensor a b) fun _ => y)
  have e : q = fun _ => q 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [e]; simp [pureTensor₃, dotProduct]; exact .inl rfl
theorem productFunction_eq_finset_prod {Φ : ∀ v : Pl K, (Fin 1 → Fv K v) → ℂ} {T : Finset (Pl K)} (h : ∀ v ∉ T, Φ v = SymplecticTransfer.integralVectorIndicator 1 v) {y : FiniteAdeles₄ K}
    (hy : ∀ v ∉ T, ‖ev v y‖ ≤ 1) : pf Φ (fun _ => y) = ∏ v ∈ T, Φ v fun _ => ev v y :=
  finprod_eq_prod_of_mulSupport_subset _ fun v hv => by_contra fun c => hv (by
    simp only [h v c, SymplecticTransfer.integralVectorIndicator, pi_norm_const, if_pos (hy v c)])
theorem norm_eval_le_one_of_productFunction_ne_zero {Φ : ∀ v : Pl K, (Fin 1 → Fv K v) → ℂ} (a : RankinSelbergTheory.AdmΦ Φ) {T : Finset (Pl K)} (h : ∀ v ∉ T, Φ v = SymplecticTransfer.integralVectorIndicator 1 v) {y : FiniteAdeles₄ K}
    (hy : pf Φ (fun _ => y) ≠ 0) : ∀ v ∉ T, ‖ev v y‖ ≤ 1 := fun v hv => by_contra fun c =>
  hy (finprod_eq_zero _ v (by simp only [h v hv, SymplecticTransfer.integralVectorIndicator, pi_norm_const, if_neg c]) ((RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible a).fin _))
theorem finiteSchwartzBruhat_prod {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → (Fin 1 → FiniteAdeles₄ K) → ℂ} (h : ∀ i, FiniteSchwartzBruhat (b i)) :
    FiniteSchwartzBruhat fun y : ι → FiniteAdeles₄ K => ∏ i, b i fun _ => y i := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro (isCompact_univ_pi fun i =>
    (h i).2.isCompact.image (continuous_apply 0)) fun y hy => by_contra fun c => hy fun i _ =>
      ⟨_, subset_tsupport _ (Finset.prod_ne_zero_iff.1 c i (Finset.mem_univ _)), rfl⟩⟩
  filter_upwards [eventually_all.2 fun i => ((h i).1.comp_continuous (f := fun (y : ι → FiniteAdeles₄ K) _ => y i) (by fun_prop)).eventually_eq x] with y e
  exact Finset.prod_congr rfl fun i _ => e i
theorem isAdelicSchwartzBruhat_pureTensor {ι : Type} [Fintype ι] [DecidableEq ι] (a : SchwartzMap (ArchimedeanRowVector K ι) ℂ) {b} (hb : FiniteSchwartzBruhat b) : IsAdelicSchwartzBruhat (pureTensor₃ a b) := by
  obtain ⟨N, β, N0, β0, h⟩ := hb.lev
  obtain ⟨M, M0, hM⟩ := hb.inv
  refine ⟨N * M, mul_pos N0 M0, fun p e i => ?_, fun x y c hc => ?_, fun y => ?_, fun m n => ?_⟩
  · have := (h (fin p)).2 (right_ne_zero_of_mul e) i
    rw [Nat.cast_mul, mul_right_comm]; exact mul_mem this (natCast_mem _ _)
  · have : (fun i => y i + ((N * M : ℕ) : FiniteAdeles₄ K) * c i) = y + (M : FiniteAdeles₄ K) • fun i => (N : FiniteAdeles₄ K) * c i := by
      funext i; simp [Nat.cast_mul, mul_assoc, mul_left_comm]
    show a x * b _ = a x * b y
    rw [show fin (jn x fun i => y i + ((N * M : ℕ) : FiniteAdeles₄ K) * c i) = _ from this,
      hM _ (fun i => mul_mem (natCast_mem _ _) (hc i)) y]
  · show ContDiff ℝ ∞ fun x => a x * b y
    exact a.smooth'.mul contDiff_const
  · let f : Finset (ℕ × ℕ) := Finset.Iic (n, m)
    refine ⟨β * (2 ^ n * (f.sup fun q => SchwartzMap.seminorm ℝ q.1 q.2) a), fun x y => ?_⟩
    have e : (fun x => pureTensor₃ a b (jn x y)) = b y • (a : ArchimedeanRowVector K ι → ℂ) := funext fun x => mul_comm _ _
    have hs : ContDiffAt ℝ m (a : ArchimedeanRowVector K ι → ℂ) x := a.smooth'.contDiffAt.of_le (by exact_mod_cast le_top)
    rw [e, iteratedFDeriv_const_smul_apply hs, norm_smul]
    have k := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, m)) (k := n) (n := m) le_rfl le_rfl a x
    have p : 0 < 1 + ‖x‖ := by positivity
    rw [Real.rpow_neg p.le, Real.rpow_natCast, mul_assoc, ← div_eq_mul_inv]
    refine mul_le_mul (h y).1 ((le_div_iff₀ (by positivity)).2 ?_) (norm_nonneg _) β0
    rw [mul_comm]; exact k
end
theorem hh {x : Pt} {ψ : AddChar x.K Circle} (g : WeilDeligneTheory.GoodPsi x ψ) (y : Fin 1 → x.K) (hy : y 0 = 0) (F : (Fin 1 → x.K) → ℂ)
    (hF : F = fun y : Fin 1 → x.K => (((WeilDeligneTheory.sd x ψ).real x.O : ℝ) : ℂ) * ClassFieldsTheory.H.ind (WeilDeligneTheory.nPsi x ψ) (y 0)) : hat ψ F y = 1 := by
  subst hF
  exact (LocalCoefficients.Loc.hat_eq g (fun z => (((WeilDeligneTheory.sd x ψ).real x.O : ℝ) : ℂ) * ClassFieldsTheory.H.ind (WeilDeligneTheory.nPsi x ψ) z) y).trans (int2 g _ hy)
section
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsTotallyComplex L]
theorem gp (v : Pl L) : WeilDeligneTheory.GoodPsi (ptV L v) (psi v) := ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v⟩
theorem F1_eq : ∃ c : ℂ, c ^ 2 = 1 ∧ ∀ (f : CP L → ℂ → ℂ) (Φ : ∀ v : Pl L, (Fin 1 → Fv L v) → ℂ), RankinSelbergTheory.AdmΦ Φ → ∀ y,
    F1 (fun x => (∏ w, f w (x.1.2 w)) * pf Φ fun _ => x.2) y =
      c * ((∏ w, 2 * BaseChangeAndInduction.Pc.FT (f w) (y.1.2 w)) * pf (fun v => hat (psi v) (Φ v)) fun _ => y.2) := by
  obtain ⟨c, hc⟩ := exists_const_fourier_product_fin_one (K := L)
  obtain ⟨κ, -, k1, k2⟩ := RankinSelbergTheory.D.inv_ex L (Fin 1)
  have c0 := RankinSelbergTheory.D.cS_ne (K := L) 1
  have p0 : (∏ w : CP L, (2 : ℂ)) ≠ 0 := by simp
  refine ⟨c / (cS L 1 * ∏ w : CP L, 2), ?_, fun f Φ a y => ?_⟩
  · have A : RankinSelbergTheory.AdmΦ fun v : Pl L => SymplecticTransfer.integralVectorIndicator 1 v := ⟨fun v => SymplecticTransfer.integralIndicator_mem_schwartzBruhat, .of_forall fun _ => rfl⟩
    have e1 := RankinSelbergTheory.D.prod_localFourier_eq_finiteAdelicFourierTransform (RankinSelbergTheory.D.admΦ_hat A) 0
    have e2 := k2 _ (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible A).finiteSchwartzBruhat_prod₂ 0
    rw [show pf (fun v : Pl L => hat (psi v) (hat (psi v) (SymplecticTransfer.integralVectorIndicator 1 v))) 0 = 1 from finprod_eq_one_of_forall_eq_one fun v =>
      hh (gp v) _ (map_zero (ev v)) _ (hat_1 (gp v)), funext (RankinSelbergTheory.D.prod_localFourier_eq_finiteAdelicFourierTransform A)] at e1
    rw [neg_zero, show pf (fun v : Pl L => SymplecticTransfer.integralVectorIndicator 1 v) 0 = 1 from finprod_eq_one_of_forall_eq_one fun v => by simp [SymplecticTransfer.integralVectorIndicator]] at e2
    have e3 : Ff (fun y => cS L 1 * Ff (pf fun v : Pl L => SymplecticTransfer.integralVectorIndicator 1 v) y) 0 = cS L 1 * Ff (Ff (pf fun v : Pl L => SymplecticTransfer.integralVectorIndicator 1 v)) 0 := by
      simp only [Ff, mul_assoc, integral_const_mul]
    rw [e3, e2] at e1
    obtain ⟨g, -, g1, g2, -, g3⟩ := exists_contDiff_tsupport_subset (n := ⊤) (univ_mem (f := 𝓝 (0 : ℂ)))
    have B : IsSmoothCompactBump fun x => (g x : ℂ) := ⟨Complex.ofRealCLM.contDiff.comp g2, g1.comp_left Complex.ofReal_zero⟩
    obtain ⟨a, ha⟩ := exists_schwartzMap_eq_aF (K := L) (f := fun _ : Fin 1 => fun _ x => (g x : ℂ)) fun _ _ => B
    have e4 := k1 a 0
    have e5 : ∀ a' : ArchimedeanRowVector L (Fin 1) → ℂ, ArchimedeanFourierTransform₂ (fun y => c * a' y) 0 = c * ArchimedeanFourierTransform₂ a' 0 := fun a' => by
      simp only [ArchimedeanFourierTransform₂, mul_assoc, integral_const_mul]
    rw [ha, hc, e5, hc] at e4
    simp only [archimedeanProductFunction₂, neg_zero, Pi.zero_apply, Prod.snd_zero, B.inv, g3, Complex.ofReal_one, Finset.prod_const_one, Fin.prod_univ_one] at e4
    have e6 : (∏ w : CP L, (2 : ℂ)) ^ 2 * ∏ w : CP L, (1 / 4 : ℂ) = 1 := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]; norm_num
    generalize (∏ w : CP L, (2 : ℂ)) = p at *
    generalize (∏ w : CP L, (1 / 4 : ℂ)) = r at *
    field_simp
    linear_combination (cS L 1 ^ 2 * p ^ 2) * e4 - c ^ 2 * e6 + (c ^ 2 * p ^ 2 * r) * e1
  · have := F1_mul_eq_FI_mul_Ff (archimedeanProductFunction₂ fun _ : Fin 1 => f) (pf Φ) y
    rw [hc] at this
    simp only [archimedeanProductFunction₂, Fin.prod_univ_one] at this
    rw [this, RankinSelbergTheory.D.prod_localFourier_eq_finiteAdelicFourierTransform a, Finset.prod_mul_distrib]
    field_simp
end
end CyclicBaseChange.E.TateProductIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical NNReal ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.TateProductIntegrals
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psi)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ ArchimedeanFourierTransform₂ Ff μR μF μI μf)
open RankinSelbergTheory.EisensteinWhittakerGL2 (ArchimedeanIdele)
open WeilDeligneTheory (ptV Pt)
open WeilDeligneTheory.F (od)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel pf cS)
open BaseChangeAndInduction.Pc (FT)
open LocalCoefficients.Loc (P0)
open ClassFieldsTheory.H (phi)
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsTotallyComplex L]
def Z1 (T : Finset (Pl L)) (m : Measure (IdeleGroup₃ L)) (α : IdeleGroup₃ L →* ℂˣ) (f : AdeleRingProduct L → ℂ) (s : ℂ) : ℂ :=
  ∫ x in IdelesUnitOutside T, f (ideleToAdele x) * (α x * (abI x : ℂ) ^ s) ∂m
theorem ZU_eq_Z1_mul_Z1 (T : Finset (Pl L)) (m : Measure (IdeleGroup₃ L)) (α β : IdeleGroup₃ L →* ℂˣ) {Φ : V2 L → ℂ} {f g : AdeleRingProduct L → ℂ}
    (h : ∀ p, Φ p = f (p 0) * g (p 1)) (s : ℂ) : DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s = Z1 T m α f s * Z1 T m β g s := by
  rw [DoubleTateIntegral, Z1, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [Z1, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  rw [h, ideleNorm_mul₃, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (ideleNorm_pos₂ x).le (ideleNorm_pos₂ y).le]
  simp only [cons_val_zero, cons_val_one]; ring
def ArchimedeanCharacter (α : IdeleGroup₃ L →* ℂˣ) (l : CP L → ℤ) (u : CP L → ℂ) : Prop := ∀ x : CP L → ℂˣ, (α ((1, x), 1) : ℂ) = ∏ w, chC (l w) (u w) (x w)
theorem ArchimedeanCharacter.inv {α : IdeleGroup₃ L →* ℂˣ} {l u} (h : ArchimedeanCharacter α l u) : ArchimedeanCharacter α⁻¹ (fun w => -l w) fun w => -u w := fun x => by
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, h, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun w _ => inv_eq_of_mul_eq_one_right ((Loc.chC_mul _ _ _ _ (x w).ne_zero).trans (by simp [chC]))
theorem unC_inv {T : Finset (Pl L)} {α : IdeleGroup₃ L →* ℂˣ} (h : UnC T α) : UnC T α⁻¹ :=
  ⟨h.1.inv, fun a => by simp [h.2.1 a], fun w a x b => by simp [h.2.2 w a x b]⟩
theorem lc_cont {α : IdeleGroup₃ L →* ℂˣ} (h : Continuous α) (w : Pl L) : Continuous (lc1 α w) := h.comp (continuous_localIdeleInclusion w)
theorem tt_eq (F : ℂ → ℂ) (l : ℤ) (u s : ℂ) :
    ∫ z, F z * (chC l u z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s) * ((‖z‖ ^ 2)⁻¹ : ℝ) = BaseChangeAndInduction.Pc.TT l (s + u) F := by
  refine integral_congr_ae (BaseChangeAndInduction.Pc.ae_ne0.mono fun z hz => ?_)
  have n : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  beta_reduce
  rw [chC, chC, show 2 * (s + u - 1) = 2 * u + s + s - 2 by ring, Complex.cpow_sub _ _ n, Complex.cpow_add _ _ n,
    Complex.cpow_add _ _ n, Complex.cpow_two, sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  push_cast; ring
def Spl (m : Measure (IdeleGroup₃ L)) (c : ℂ) : Prop :=
  ∀ (T : Finset (Pl L)) (F : CP L → ℂ → ℂ) (g : Pl L → ℤ → ℂ) (S : Pl L → ℂ) (f : IdeleGroup₃ L → ℂ), (∀ w ∈ T, HasSum (g w) (S w)) →
    (∀ x ∈ IdelesUnitOutside T, f x = (∏ w, F w (x.1.2 w)) * ∏ w ∈ T, g w (od (eU w x.2))) →
    ∫ x in IdelesUnitOutside T, f x ∂m = c * ((∏ w, ∫ z, F w z * ((‖z‖ ^ 2)⁻¹ : ℝ)) * ∏ w ∈ T, S w)
theorem tateIntegral_eq_prod_local {m : Measure (IdeleGroup₃ L)} {c} (H : Spl m c) {T : Finset (Pl L)} {α : IdeleGroup₃ L →* ℂˣ} (h : UnC T α) {l u} (a : ArchimedeanCharacter α l u)
    {f : AdeleRingProduct L → ℂ} (F : CP L → ℂ → ℂ) (γ : ∀ w, (ptV L w).Kˣ) (d : Pl L → ℂ) (κ : ℂ) {s : ℂ} (hs : 0 < s.re)
    (hf : ∀ x ∈ IdelesUnitOutside T, f (ideleToAdele x) = κ * ((∏ w, F w (x.1.2 w)) * ∏ w ∈ T, d w * phi (lc1 α w) (γ w * eU w x.2))) :
    Z1 T m α f s = κ * c * ((∏ w, BaseChangeAndInduction.Pc.TT (l w) (s + u w) (F w)) * ∏ w ∈ T, d w * (lc1 α w (γ w) : ℂ)⁻¹ *
      ((SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ (-od (γ w)) * (evq w (P0 (lc1 α w)) s)⁻¹) := by
  have := H T (fun w z => F w z * (chC (l w) (u w) z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s)) (fun w => gl (lc1 α w) (γ w) (d w) s) _ _
    (fun w _ => (gl_sum (x := ptV L w) (fun b => h.2.1 _) (γ w) (d w) hs).2) fun _ _ => rfl
  simp only [tt_eq] at this
  rw [mul_assoc]
  refine Eq.trans ?_ (congrArg (κ * ·) this)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (continuous_snd.measurable (measurableSet_Uf T)) fun x hx => ?_
  beta_reduce
  rw [hf x hx, chi_fac h hx, ab_fac hx, show x.1 = (1, x.1.2) from Prod.ext (Subsingleton.elim _ _) rfl, a,
    ← Finset.prod_congr rfl fun w _ => gl_val (lc_cont h.1 w) (γ w) (eU w x.2) (d w) s]
  simp only [Finset.prod_mul_distrib]; ring
def ep (α : IdeleGroup₃ L →* ℂˣ) (w : Pl L) (s : ℂ) : ℂ := WeilDeligneTheory.tate _ (lc1 α w) (AutomorphicTensorProduct.ψv w) (WeilDeligneTheory.sd _ (AutomorphicTensorProduct.ψv w)) *
  ((SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ (WeilDeligneTheory.cond _ (lc1 α w) + WeilDeligneTheory.nPsi (ptV L w) (AutomorphicTensorProduct.ψv w) : ℤ)
def IsProductUnitOutside (T : Finset (Pl L)) (f : AdeleRingProduct L → ℂ) : Prop := ∃ (F : CP L → ℂ → ℂ) (Φ : ∀ v : Pl L, (Fin 1 → Fv L v) → ℂ),
  (∀ w, IsSmoothCompactBump (F w)) ∧ RankinSelbergTheory.AdmΦ Φ ∧ (∀ v ∉ T, Φ v = SymplecticTransfer.integralVectorIndicator 1 v) ∧ f = fun x => (∏ w, F w (x.1.2 w)) * pf Φ fun _ => x.2
theorem one {m : Measure (IdeleGroup₃ L)} {c} (H : Spl m c) (c0 : c ≠ 0) {κ : ℂ}
    (hκ : ∀ (f : CP L → ℂ → ℂ) (Φ : ∀ v : Pl L, (Fin 1 → Fv L v) → ℂ), RankinSelbergTheory.AdmΦ Φ → ∀ y,
    F1 (fun x => (∏ w, f w (x.1.2 w)) * pf Φ fun _ => x.2) y =
      κ * ((∏ w, 2 * FT (f w) (y.1.2 w)) * pf (fun v => hat (psi v) (Φ v)) fun _ => y.2))
    {T : Finset (Pl L)} (hT : ∀ v ∉ T, SymplecticTransfer.Unram v (psi v)) {α : IdeleGroup₃ L →* ℂˣ} (h : UnC T α) {l u} (a : ArchimedeanCharacter α l u)
    (hu : ∀ w, (u w).re = 0) {s : ℂ} (s0 : 0 < s.re) (s1 : s.re < 1) : ∃ f, IsProductUnitOutside T f ∧ Z1 T m α f s ≠ 0 ∧
    Z1 T m α⁻¹ (F1 f) (1 - s) * ∏ w ∈ T, evq w (P0 (lc1 α w)⁻¹) (1 - s) =
      κ * (∏ w, BaseChangeAndInduction.gC (l w) (u w) s) * (∏ w ∈ T, ep α w s * evq w (P0 (lc1 α w)) s) * Z1 T m α f s := by
  choose F hF tF using fun w => exists_bump_tateIntegral_ne_zero (l w) (s + u w)
  let Φ : ∀ v : Pl L, (Fin 1 → Fv L v) → ℂ := fun v => if v ∈ T then fun z => phi (lc1 α v) (z 0) else SymplecticTransfer.integralVectorIndicator 1 v
  have o : ∀ v ∉ T, Φ v = SymplecticTransfer.integralVectorIndicator 1 v := fun v hv => if_neg hv
  have i : ∀ v ∈ T, Φ v = fun z => phi (lc1 α v) (z 0) := fun v hv => if_pos hv
  have A : RankinSelbergTheory.AdmΦ Φ := ⟨fun v => by
    by_cases e : v ∈ T
    · rw [i v e]; exact LocalCoefficients.Loc.phi_mem_schwartzBruhat (lc_cont h.1 v)
    · rw [o v e]; exact SymplecticTransfer.integralIndicator_mem_schwartzBruhat, T.eventually_cofinite_notMem.mono o⟩
  choose γ d h1 h2 using fun w => local_functional_equation_testFunction (gp w) (lc_cont h.1 w)
  have s2 : 0 < (1 - s).re := by simpa using s1
  have n1 := fun w => (gl_sum (x := ptV L w) (ω := lc1 α w) (fun b => h.2.1 _) 1 1 s0).1
  have n2 := fun w => (gl_sum (x := ptV L w) (ω := (lc1 α w)⁻¹) (fun b => (unC_inv h).2.1 _) 1 1 s2).1
  have e1 := tateIntegral_eq_prod_local H h a (f := fun x => (∏ w, F w (x.1.2 w)) * pf Φ fun _ => x.2) F 1 1 1 s0 fun x hx => by
    rw [one_mul, productFunction_eq_finset_prod (y := (ideleToAdele x).2) o fun v hv => (hx v hv).le]
    exact congrArg _ (Finset.prod_congr rfl fun v hv => by rw [i v hv]; simp; rfl)
  have e2 := tateIntegral_eq_prod_local H (unC_inv h) a.inv (f := F1 fun x => (∏ w, F w (x.1.2 w)) * pf Φ fun _ => x.2)
    (fun w z => 2 * FT (F w) z) γ d κ s2 fun x hx => by
    rw [hκ F Φ A, productFunction_eq_finset_prod (y := (ideleToAdele x).2) (T := T) (fun v hv => by rw [o v hv, RankinSelbergTheory.hat_one (hT v hv)]) fun v hv => (hx v hv).le]
    exact congrArg _ (congrArg _ (Finset.prod_congr rfl fun v hv => by rw [i v hv]; exact h1 v _))
  have e3 : ∀ w, BaseChangeAndInduction.Pc.TT (-l w) (1 - s + -u w) (fun z => 2 * FT (F w) z) = BaseChangeAndInduction.gC (l w) (u w) s * BaseChangeAndInduction.Pc.TT (l w) (s + u w) (F w) := fun w => by
    have := BaseChangeAndInduction.Pc.tate (hF w).tc.1 (hF w).tc.2 (l w) (w := s + u w) (by simpa [hu] using s0) (by simpa [hu] using s1)
    rw [show 1 - s + -u w = 1 - (s + u w) by ring, BaseChangeAndInduction.Pc.TT]
    simp only [mul_assoc]
    rw [integral_const_mul, ← BaseChangeAndInduction.Pc.TT, this, BaseChangeAndInduction.gC, BaseChangeAndInduction.gC]
    simp only [add_zero, sub_zero, sub_sub]; ring
  have e4 : ∏ w ∈ T, d w * (lc1 α⁻¹ w (γ w) : ℂ)⁻¹ * ((SymplecticTransfer.qv w : ℂ) ^ (-(1 - s))) ^ (-od (γ w)) * (evq w (P0 (lc1 α⁻¹ w)) (1 - s))⁻¹ =
      (∏ w ∈ T, ep α w s) * (∏ w ∈ T, evq w (P0 (lc1 α w)⁻¹) (1 - s))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => congrArg₂ _ (by rw [ep, local_additive_character_eq]; exact h2 w s) rfl
  have e5 : ∏ w ∈ T, (1 : Pl L → ℂ) w * (lc1 α w ((1 : ∀ w, (ptV L w).Kˣ) w) : ℂ)⁻¹ *
      ((SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ (-od ((1 : ∀ w, (ptV L w).Kˣ) w)) * (evq w (P0 (lc1 α w)) s)⁻¹ = (∏ w ∈ T, evq w (P0 (lc1 α w)) s)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun w _ => by rw [Pi.one_apply, Pi.one_apply, map_one, (od0 (x := ptV L w) 1).1 norm_one]; simp
  have m1 : ∏ w ∈ T, evq w (P0 (lc1 α w)) s ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => n1 w
  have m2 : ∏ w ∈ T, evq w (P0 (lc1 α w)⁻¹) (1 - s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => n2 w
  have m3 : ∏ w, BaseChangeAndInduction.Pc.TT (l w) (s + u w) (F w) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => tF w
  rw [e5] at e1
  rw [e4] at e2
  simp only [e3] at e2
  refine ⟨_, ⟨F, Φ, hF, A, o, rfl⟩, by rw [e1]; simp [c0, m1, m3], ?_⟩
  rw [e1, e2, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  field_simp
theorem schwartz_and_SphO_prod {T : Finset (Pl L)} {f : Fin 2 → AdeleRingProduct L → ℂ} (h : ∀ i, IsProductUnitOutside T (f i)) {Φ : V2 L → ℂ} (hΦ : IsSphericalOutside T Φ) :
    IsAdelicSchwartzBruhat (fun p : V2 L => ∏ i, f i (p i)) ∧ IsSphericalOutside T fun p : V2 L => ∏ i, f i (p i) := by
  choose F Ψ b A o e using h
  obtain rfl : f = _ := funext e
  refine ⟨?_, hΦ.1, fun p hp w hw => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => norm_eval_le_one_of_productFunction_ne_zero (A i) (o i)
    (right_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 hp i (Finset.mem_univ _))) w hw, fun p q a c d => Finset.prod_congr rfl fun i _ => ?_⟩
  · obtain ⟨a, ha⟩ := exists_schwartzMap_eq_aF b
    have := isAdelicSchwartzBruhat_pureTensor a (finiteSchwartzBruhat_prod fun i => (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible (A i)).finiteSchwartzBruhat_prod₂)
    rw [ha] at this
    convert this using 2 with p
    rw [Finset.prod_mul_distrib]; rfl
  · beta_reduce
    rw [productFunction_eq_finset_prod (o i) fun w hw => (norm_le_pi_norm (cv w p) i).trans (d w hw).1,
      productFunction_eq_finset_prod (o i) fun w hw => (norm_le_pi_norm (cv w q) i).trans (d w hw).2, show (p i).1 = (q i).1 from congrFun a i]
    exact congrArg _ (Finset.prod_congr rfl fun w hw => by rw [show ev w (p i).2 = ev w (q i).2 from congrFun (c w hw) i])
theorem unr {w : Pl L} (h : ∀ x, (∀ y, ‖y‖ ≤ 1 → psi w (x * y) = 1) ↔ ‖x‖ ≤ 1) : SymplecticTransfer.Unram w (psi w) := by
  refine ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv w, ?_⟩
  have u : ‖((SymplecticTransfer.unif w)⁻¹ : (Fv L w)ˣ).val‖ = SymplecticTransfer.qv w := by rw [Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif, inv_inv]
  by_contra! n
  have := (h ((SymplecticTransfer.unif w)⁻¹ : (Fv L w)ˣ).val).1 fun y hy => n _ (by
    rw [norm_mul, u]; exact mul_le_of_le_one_right (SymplecticTransfer.residueCard_pos₃ _).le hy)
  rw [u] at this
  exact (SymplecticTransfer.one_lt_residueCard₇ w).not_ge this
theorem two {T : Finset (Pl L)} {ν : Hecke L} (h : UnC T ν.χ) {l' e' t' r'} (a : BaseChangeAndInduction.AtInf ν e' t' l' r') {χ : IdeleGroup₃ L →* ℂˣ}
    (c : Continuous χ) (u : ∀ a, ‖(χ a : ℂ)‖ = 1) (r : ∀ v (x : (Fv L v)ˣ), ‖x.val‖ = 1 → χ (localIdeleEmbedding₂ v x) = 1) {l : CP L → ℤ} {t : CP L → ℝ}
    (b : ArchimedeanCharacter χ l fun w => t w * Complex.I) :
    UnC T (χ * ν.χ) ∧ ArchimedeanCharacter (χ * ν.χ) (fun w => l w + l' w) (fun w => (t w + r' w) * Complex.I) ∧
    ∀ w P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ν.cusp.loc w) (BaseChangeAndInduction.ch (lc1 χ w)).out.2 (AutomorphicTensorProduct.ψv w) P Pd ε →
      P = P0 (lc1 (χ * ν.χ) w) ∧ Pd = P0 (lc1 (χ * ν.χ) w)⁻¹ ∧ ∀ s, ε s = ep (χ * ν.χ) w s := by
  refine ⟨⟨c.mul h.1, fun a => by simp [u a, h.2.1 a], fun w hw x hx => by simp [r w x hx, h.2.2 w hw x hx]⟩, fun x => ?_,
    fun w P Pd ε H => data ν w (lc_cont c w) H (MonoidHom.ext fun x => congrArg (χ (localIdeleEmbedding₂ w x) * ·) (ν.loc_apply w x).symm)⟩
  have : (ν.χ ((1, x), 1) : ℂ) = ∏ w, chC (l' w) (r' w * Complex.I) (x w) := by
    have e := map_prod (ν.χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))) (fun w => Pi.mulSingle w (x w)) Finset.univ
    rw [Finset.univ_prod_mulSingle] at e
    refine (congrArg Units.val e).trans ?_
    rw [Units.coe_prod]
    exact Finset.prod_congr rfl fun w _ => a.2 w (x w)
  rw [MonoidHom.mul_apply, Units.val_mul, b, this, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => by rw [Loc.chC_mul _ _ _ _ (x w).ne_zero]; simp only [add_mul]
theorem tateLocalFunctionalEquations_of_eulerProduct (fz : DoubleTateEulerProduct) : TateLocalFunctionalEquations := by
  intro L _ _ C l t ν e' t' l' r' T m P Pd ε hC uν aν hm hν hL Φ sΦ oΦ s s0 s1
  obtain ⟨c, c0, H⟩ := split m
  obtain ⟨κ, κ2, hκ⟩ := F1_eq (L := L)
  obtain ⟨u1, a1, d1⟩ := two hν aν C.c₁ C.u₁ (fun v x h => (C.unr v x h).1) (l := l 0) (t := t 0) fun x => (hC x).1
  obtain ⟨u2, a2, d2⟩ := two hν aν C.c₂ C.u₂ (fun v x h => (C.unr v x h).2) (l := l 1) (t := t 1) fun x => (hC x).2
  have hT := fun v hv => unr (oΦ.1 v hv)
  obtain ⟨f, tf, nf, ef⟩ := one H c0 hκ hT u1 a1 (by simp) s0 s1
  obtain ⟨g, tg, ng, eg⟩ := one H c0 hκ hT u2 a2 (by simp) s0 s1
  obtain ⟨S, O⟩ := schwartz_and_SphO_prod (f := ![f, g]) (Fin.forall_fin_two.2 ⟨tf, tg⟩) oΦ
  have X := (fz L T m _ _ Φ hm u1 u2 sΦ oΦ).2.2.2 _ S O s s0 s1
  rw [ZU_eq_Z1_mul_Z1 T m _ _ (sw_prod_eq_F1_mul_F1 ![f, g]), ZU_eq_Z1_mul_Z1 T m _ _ (Φ := fun p => ∏ i, ![f, g] i (p i)) (f := f) (g := g) fun p => Fin.prod_univ_two _] at X
  simp only [cons_val_zero, cons_val_one] at X
  rw [← Finset.prod_congr rfl fun w hw => congrArg (evq w · (1 - s)) (d1 w _ _ _ (hL w hw).1).2.1,
    ← Finset.prod_congr rfl fun w hw => congrArg₂ (· * evq w · s) ((d1 w _ _ _ (hL w hw).1).2.2 s) (d1 w _ _ _ (hL w hw).1).1] at ef
  rw [← Finset.prod_congr rfl fun w hw => congrArg (evq w · (1 - s)) (d2 w _ _ _ (hL w hw).2).2.1,
    ← Finset.prod_congr rfl fun w hw => congrArg₂ (· * evq w · s) ((d2 w _ _ _ (hL w hw).2).2.2 s) (d2 w _ _ _ (hL w hw).2).1] at eg
  refine mul_right_cancel₀ (mul_ne_zero nf ng) ?_
  simp only [Fin.prod_univ_two, Finset.prod_mul_distrib] at ef eg ⊢
  generalize ∏ w ∈ T, evq w (Pd 0 w) (1 - s) = p0 at *
  generalize ∏ w ∈ T, evq w (Pd 1 w) (1 - s) = p1 at *
  have := congrArg₂ (· * ·) ef eg
  beta_reduce at this
  rw [mul_right_comm _ (p0 * p1), ← X]
  linear_combination DoubleTateIntegral (IdelesUnitOutside T) m (C.χ₁ * ν.χ) (C.χ₂ * ν.χ) Φ s * this + DoubleTateIntegral (IdelesUnitOutside T) m (C.χ₁ * ν.χ) (C.χ₂ * ν.χ) Φ s *
    ((∏ w, BaseChangeAndInduction.gC (l 0 w + l' w) ((t 0 w + r' w) * Complex.I) s) * ((∏ w ∈ T, ε 0 w s) * ∏ w ∈ T, evq w (P 0 w) s) * Z1 T m (C.χ₁ * ν.χ) f s) *
    ((∏ w, BaseChangeAndInduction.gC (l 1 w + l' w) ((t 1 w + r' w) * Complex.I) s) * ((∏ w ∈ T, ε 1 w s) * ∏ w ∈ T, evq w (P 1 w) s) * Z1 T m (C.χ₂ * ν.χ) g s) * κ2
end CyclicBaseChange.E.TateProductIntegrals
end
end
section
namespace CyclicBaseChange.E
theorem characterLocalFactors_of_input (_I : AutomorphicTensorProduct.In) : CharacterLocalFactors := TateProductIntegrals.characterLocalFactors_holds
theorem tateLocalFunctionalEquations_of_closure (_I : AutomorphicTensorProduct.In) (_sb : SchwartzTwoVariableClosure) (fz : DoubleTateEulerProduct) : TateLocalFunctionalEquations := TateProductIntegrals.tateLocalFunctionalEquations_of_eulerProduct fz
end CyclicBaseChange.E
end
