import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.PureTensors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.RankReduction
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.IntegralResidue
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.LandauLemma
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF Cu IsSmoothBoundedCuspidal PartialWhittakerCoefficient pW AeS)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ continuous_localComponent₂)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter qV IsArchimedeanUnitriangular)
open SymplecticTransfer (UniT supA IntegralGLSubgroup PrincipalCongruenceSubgroupGL)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem integral_tensor {X ι : Type} [MeasurableSpace X] [Fintype ι] {Y : ι → Type} [∀ i, MeasurableSpace (Y i)] {ν : Measure X} [SFinite ν]
    {m : ∀ i, Measure (Y i)} [∀ i, SigmaFinite (m i)] {f : X → ℂ} {F : ∀ i, Y i → ℂ} {c : ι → ℂ}
    (h : Integrable (fun p => f p.1 * ∏ i, F i (p.2 i)) (ν.prod (.pi m))) (hc : ∀ i, Integrable (F i) (m i) → ∫ y, F i y ∂m i = c i)
    (me : ∀ i, Measurable (F i)) : ∫ p, f p.1 * ∏ i, F i (p.2 i) ∂ν.prod (.pi m) = (∫ x, f x ∂ν) * ∏ i, c i := by
  rw [integral_prod_mul f fun y : ∀ i, Y i => ∏ i, F i (y i), integral_fintype_prod_eq_prod]
  by_cases z : ∫ p, ‖f p.1 * ∏ i, F i (p.2 i)‖ ∂ν.prod (.pi m) = 0
  · have z := ae_iff.1 ((integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) h.norm).1 z)
    have : ν.prod (.pi m) ({x | f x ≠ 0} ×ˢ univ.pi fun i => {y | F i y ≠ 0}) = 0 :=
      measure_mono_null (fun p hp => norm_ne_zero_iff.2 (mul_ne_zero hp.1 (Finset.prod_ne_zero_iff.2 fun i _ => hp.2 i trivial))) z
    rw [Measure.prod_prod, Measure.pi_pi, mul_eq_zero, Finset.prod_eq_zero_iff] at this
    rcases this with a | ⟨i, u, a⟩
    · rw [integral_eq_zero_of_ae (f := f) (ae_iff.2 a), zero_mul, zero_mul]
    · have a : F i =ᵐ[m i] 0 := ae_iff.2 a
      rw [Finset.prod_eq_zero u (integral_eq_zero_of_ae a),
        Finset.prod_eq_zero u ((hc i ((integrable_zero _ _ _).congr a.symm)).symm.trans (integral_eq_zero_of_ae a))]
  · simp only [norm_mul, norm_prod] at z
    rw [integral_prod_mul (‖f ·‖) fun y : ∀ i, Y i => ∏ i, ‖F i (y i)‖, integral_fintype_prod_eq_prod fun i y => ‖F i y‖] at z
    rw [Finset.prod_congr rfl fun i u => hc i ((integrable_norm_iff (me i).aestronglyMeasurable).1
      (.of_integral_ne_zero (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul z) i u)))]

open SymplecticTransfer.E2 (nd)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
open RankinSelbergTheory.EqualRankIntegral (LocalRankinSelbergIntegrand PhF)

variable (S : Finset (RankinSelbergTheory.Pl K)) (ν : Measure (ArchimedeanGL₃ K (n + 1))) (a : SchwartzMap (RankinSelbergTheory.ArchimedeanRowVector K (Fin (n + 1))) ℂ) (w w' : ArchimedeanGL₃ K (n + 1) → ℂ)
  (W W' : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin (n + 1)) v → ℂ) (σ : ℝ)

variable (n) in
abbrev Space := ArchimedeanGL₃ K (n + 1) × ∀ v : S, IwasawaCoordinates n v.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
instance (v : RankinSelbergTheory.Pl K) : SigmaFinite (iwasawaCoordinateMeasure n v) := inferInstance

def spaceMeasure : Measure (Space n S) := ν.prod (.pi fun v : S => iwasawaCoordinateMeasure n v.1)

def infFactor (x : ArchimedeanGL₃ K (n + 1)) : ℂ := w x * conj (w' x) * RankinSelbergTheory.ZetaIntegralConvergence₂.c0 a x * ((RankinSelbergTheory.adI x : ℝ) : ℂ) ^ (σ : ℂ)

def finFactor (v : RankinSelbergTheory.Pl K) (g : GLv (Fin (n + 1)) v) : ℂ := W v g * conj (W' v g) * nd (σ - 1) g

def total (p : Space n S) : ℂ := infFactor a w w' σ p.1 * ∏ v : S, iwasawaCoordFunction (fun h => finFactor W W' σ v.1 (emb n.le_succ h)) (p.2 v)

variable (n) in
def test (j : RankinSelbergTheory.Pl K → ℕ) (v : RankinSelbergTheory.Pl K) : (Fin (n + 1) → Fv K v) → ℂ := if v ∈ S then ball n (j v) v else SymplecticTransfer.integralVectorIndicator _ v

theorem adm_test (j) : RankinSelbergTheory.AdmΦ (test n S j) :=
  ⟨fun v => by unfold test; split_ifs; exacts [Subtype.prop _, RankinSelbergTheory.integralIndicator_mem_schwartzBruhat₂], S.eventually_cofinite_notMem.mono fun v h => if_neg h⟩

theorem fourierTransform_test_zero (j) : RankinSelbergTheory.FT (RankinSelbergTheory.pureTensor₃ a (PhF (test n S j))) 0 = RankinSelbergTheory.ArchimedeanFourierTransform₂ a 0 * ∏ v ∈ S, ∫ x, ball n (j v) v x ∂SymplecticTransfer.integralVectorHaar _ v := by
  rw [RankinSelbergTheory.D.fourier_pure_tensor]
  refine congrArg (RankinSelbergTheory.ArchimedeanFourierTransform₂ a 0 * ·) ((RankinSelbergTheory.D.finite_fourier_eq_finprod_local (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible (adm_test S j)) (fun v => SymplecticTransfer.integralVectorHaar _ v) (fun _ => SymplecticTransfer.vectorVolume_unitBall) 0).trans ?_)
  simp only [Pi.zero_apply, map_zero, dotProduct_zero', AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v h => by_contra fun m => h ?_]
  · exact Finset.prod_congr rfl fun v m => by rw [test, if_pos m]
  · have : test n S j v = indicator {x | ‖x‖ ≤ 1} fun _ => 1 := (if_neg m).trans (funext fun x => by simp [SymplecticTransfer.integralVectorIndicator, indicator])
    rw [this, integral_indicator_const _ (isClosed_le continuous_norm continuous_const).measurableSet, Measure.real, SymplecticTransfer.vectorVolume_unitBall]
    simp

variable {S ν a w w' W W' σ} {χ : AddChar (AdeleRingProduct K) ℂ} {φ φ' : G K (n + 1) → ℂ}

theorem finFactor_cont (p : Pure χ φ w W) (p' : Pure χ φ' w' W') (v) : Continuous (finFactor W W' σ v) :=
  ((p.cont v).mul (p'.cont v).star).mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.continuous_normDetPow _)

theorem integral_total [SFinite ν] (p : Pure χ φ w W) (p' : Pure χ φ' w' W') (h : Integrable (total S a w w' W W' σ) (spaceMeasure S ν)) :
    ∫ x, total S a w w' W W' σ x ∂spaceMeasure S ν = (∫ x, infFactor a w w' σ x ∂ν) * ∏ v ∈ S, intN fun h => finFactor W W' σ v (emb n.le_succ h) := by
  rw [← Finset.prod_coe_sort]
  refine integral_tensor (F := fun v : S => iwasawaCoordFunction fun h => finFactor W W' σ v.1 (emb n.le_succ h)) h (fun v => integral_iwasawa_eq) fun v =>
    measurable_from_prod_countable_right fun μ => Continuous.measurable ?_
  have := finFactor_cont (σ := σ) p p' v.1
  have := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont (v := v.1) n.le_succ
  unfold iwasawaCoordFunction; dsimp only; fun_prop

variable (n S χ) in
structure Unram where
  ψ : ∀ v : RankinSelbergTheory.Pl K, AddChar (Fv K v) Circle
  loc : ∀ v (u : GLv (Fin (n + 1)) v), χ (supA (jG (finitePlaceEmbeddingGL v u)).val) = ψ v (supA u.val)
  α : RankinSelbergTheory.Pl K → Fin (n + 1) → ℂ
  temp : ∀ v ∉ S, ∀ i, 0 < ‖α v i‖ ∧ ‖α v i‖ ^ 2 < SymplecticTransfer.qv v
  Λ : ℂ → ℂ
  euler : RankinSelbergTheory.IsPartialRankinSelbergL S α (star α) Λ
  r : ℂ
  ne : r ≠ 0
  lim : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * Λ σ) (𝓝[>] 1) (𝓝 r)

def Unram.IsCasselmanShalikaOutside (U : Unram n S χ) (W : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin (n + 1)) v → ℂ) : Prop := ∀ v ∉ S, SymplecticTransfer.IsCasselmanShalika (U.ψ v) (U.α v) (W v)

set_option maxHeartbeats 1000000 in
theorem unfolded_eq [SFinite ν] {μ : Measure (G K (n + 1))} {DN c} (E : RankinSelbergTheory.LocalIntegrandEulerProduct.IsEulerConstant μ DN ν c) (U : Unram n S χ) (p : Pure χ φ w W) (p' : Pure χ φ' w' W')
    (cs : U.IsCasselmanShalikaOutside W) (cs' : U.IsCasselmanShalikaOutside W') {j : RankinSelbergTheory.Pl K → ℕ} (j0 : ∀ v, 0 < j v)
    (lev : ∀ v, ∀ κ ∈ PrincipalCongruenceSubgroupGL v _ (j v), ∀ g, W v (g * κ) = W v g ∧ W' v (g * κ) = W' v g) (hσ : 1 < σ)
    (int : IntegrableOn (fun g => PartialWhittakerCoefficient χ 1 φ g * conj (PartialWhittakerCoefficient χ 1 φ' g) * RankinSelbergTheory.RealPlaceExponents₃.ρΦ (RankinSelbergTheory.pureTensor₃ a (PhF (test n S j))) σ g) DN μ) :
    Integrable (total S a w w' W W' σ) (spaceMeasure S ν) ∧ ∫ g in DN, PartialWhittakerCoefficient χ 1 φ g * conj (PartialWhittakerCoefficient χ 1 φ' g) * RankinSelbergTheory.RealPlaceExponents₃.ρΦ (RankinSelbergTheory.pureTensor₃ a (PhF (test n S j))) σ g ∂μ =
      c * (∏ v ∈ S, ballMass n (j v) v) * U.Λ σ * ∫ x, total S a w w' W W' σ x ∂spaceMeasure S ν := by
  have D : RankinSelbergTheory.EqualRankIntegral.EulerProductLocalData U.ψ W (RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily W') (test n S j) := ⟨n.succ_pos, p.cont, fun v => (p'.cont v).star, fun v => ((adm_test S j).1 v).1.continuous,
    fun v u hu g => by rw [p.unip v hu, U.loc], fun v u hu g => by
      rw [RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily, p'.unip v hu, U.loc, map_mul, AddChar.inv_apply', Circle.coe_inv_eq_conj, RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily],
    p.ae, Eventually.mono p'.ae fun v h => ⟨by rw [RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily, h.1, map_one], fun k hk g => congrArg conj (h.2 k hk g)⟩, (adm_test S j).2⟩
  have eq (g) : PartialWhittakerCoefficient χ 1 φ g * conj (PartialWhittakerCoefficient χ 1 φ' g) * RankinSelbergTheory.RealPlaceExponents₃.ρΦ (RankinSelbergTheory.pureTensor₃ a (PhF (test n S j))) σ g =
      pW (infFactor a w w' σ) (LocalRankinSelbergIntegrand W (RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily W') (test n S j) σ) g := by
    rw [p.wk, p'.wk, RankinSelbergTheory.ZetaIntegralConvergence₂.conj_pW_eq_mul_finprod_conjWhittakerFamily p'.ae, RankinSelbergTheory.RealPlaceExponents₃.ρΦ, RankinSelbergTheory.pureTensor₃, RankinSelbergTheory.ZetaIntegralConvergence₂.inf_lr]
    exact D.global_integrand_eq_pureTensor_equalRank w (fun x => conj (w' x)) (RankinSelbergTheory.ZetaIntegralConvergence₂.c0 a) σ g
  simp only [eq] at int ⊢
  have fc : Continuous (infFactor a w w' σ) := ((p.cont_inf.mul p'.cont_inf.star).mul (RankinSelbergTheory.ZetaIntegralConvergence₂.c0_cont a.continuous)).mul (RankinSelbergTheory.LocalIntegrandEulerProduct.cpow_cont _)
  have unit (x) (y z : ℂ) : χ x * y * conj (χ x * z) = y * conj z := by
    rw [map_mul, mul_mul_mul_comm, Complex.mul_conj', p.ps.nrm]; simp
  have fN (u) (hu : IsArchimedeanUnitriangular u) (x) : infFactor a w w' σ (u * x) = infFactor a w w' σ x := by
    have := RankinSelbergTheory.C2.lr_N n.succ_pos ((u, 1) : G K (n + 1)) (RankinSelbergTheory.Eu.uniT_jG_iff_mem_UA.2 (RankinSelbergTheory.Eu.mem_UA_iff.2 ⟨hu, SymplecticTransfer.UniT.one⟩)) (x, 1)
    rw [Prod.mk_mul_mk u x, one_mul] at this
    simp only [infFactor, p.unip_inf hu, p'.unip_inf hu, unit, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent_mul hu, RankinSelbergTheory.ZetaIntegralConvergence₂.c0, this]
  have onS (v) (m : v ∈ S) : LocalRankinSelbergIntegrand W (RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily W') (test n S j) σ v = fun g => finFactor W W' σ v g * ball n (j v) v (SymplecticTransfer.eA _ _ ᵥ* g.val) * nd 1 g := by
    funext g
    have := SymplecticTransfer.E2.normDetPow_add (σ - 1) 1 g
    rw [sub_add_cancel] at this
    rw [LocalRankinSelbergIntegrand, ← nd, this, test, if_pos m, finFactor, RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily]; ring
  have lN (v : RankinSelbergTheory.Pl K) (u : GLv (Fin (n + 1)) v) (hu : UniT u) (g) : finFactor W W' σ v (u * g) = finFactor W W' σ v g := by
    simp only [finFactor, p.unip v hu, p'.unip v hu, unit, nd, Units.val_mul, det_mul, hu.det, one_mul]
  have lK (v : RankinSelbergTheory.Pl K) (κ : GLv (Fin (n + 1)) v) (m : κ ∈ PrincipalCongruenceSubgroupGL v _ (j v)) (g) : finFactor W W' σ v (g * κ) = finFactor W W' σ v g := by
    simp only [finFactor, lev v κ m, SymplecticTransfer.E2.normDetPow_mul, SymplecticTransfer.E2.normDetPow_of_mem_integralGL _ (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ m), mul_one]
  have it : Integrable (total S a w w' W W' σ) (spaceMeasure S ν) := by
    by_cases z : total S a w w' W W' σ = 0
    · rw [z]; exact integrable_zero _ _ _
    obtain ⟨x, hx⟩ := Function.ne_iff.1 z
    obtain ⟨i, l, -⟩ := (E _ _ fc fN (D.continuous_localRankinSelbergIntegrand σ) (fun v u hu => D.localRankinSelbergIntegrand_unipotent_mul σ v hu) (D.FF_almostEverywhereSpherical σ)).1 int
      (Function.ne_iff.2 ⟨x.1, left_ne_zero_of_mul hx⟩) fun v => by
      by_cases m : v ∈ S
      · rw [onS v m]
        refine Function.ne_iff.2 ⟨_, mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul
          (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) ⟨v, m⟩ (Finset.mem_univ _))) ?_) (SymplecticTransfer.E2.normDetPow_ne_zero _ _)⟩
        rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.eA_vecMul_emb, ball, LocalHarmonicAnalysis.MirabolicRankinSelberg.ballIndicator_apply, sub_self, norm_zero, if_pos (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _).le]
        exact one_ne_zero
      · have : ‖SymplecticTransfer.eA (n + 1) (Fv K v)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by unfold SymplecticTransfer.eA; split_ifs <;> simp
        exact Function.ne_iff.2 ⟨1, by simp [LocalRankinSelbergIntegrand, RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily, RankinSelbergTheory.cs_one (cs v m), RankinSelbergTheory.cs_one (cs' v m), test, m, SymplecticTransfer.integralVectorIndicator, this]⟩
    exact i.mul_prod (Integrable.fintype_prod_dep fun v : S =>
      integrable_of_ball (j0 v) (finFactor_cont p p' v.1) (lN v) (lK v) (onS v v.2 ▸ l v))
  refine ⟨it, ?_⟩
  have off (v) (m : v ∉ S) : PsiE (W v) (RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily W' v) (test n S j v) σ = (RankinSelbergTheory.eul (U.α v) (star U.α v) ((SymplecticTransfer.qv v : ℂ) ^ (-(σ : ℂ))))⁻¹ := by
    have ne (i) : U.α v i ≠ 0 := norm_pos_iff.1 (U.temp v m i).1
    rw [test, if_neg m]
    exact RankinSelbergTheory.psiE_eq_inv_eulerFactor (cs v m) (RankinSelbergTheory.WhittakerEstimates.cs_conj (cs' v m)) ne (fun i => by simpa using ne i) fun i k => by
      have : ‖U.α v i‖ * ‖U.α v k‖ < SymplecticTransfer.qv v := by linarith [(U.temp v m i).2, (U.temp v m k).2, sq_nonneg (‖U.α v i‖ - ‖U.α v k‖)]
      simpa using this.trans (Real.self_lt_rpow_of_one_lt (SymplecticTransfer.one_lt_residueCard₇ v) hσ)
  have hp : HasProd (fun v => PsiE (W v) (RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily W' v) (test n S j v) σ) ((∏ v ∈ S, PsiE (W v) (RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily W' v) (test n S j v) σ) * U.Λ σ) :=
    (S.hasProd _).mul_compl ((U.euler σ (by simpa using hσ)).congr_fun fun v => off v.1 v.2)
  have on (v) (m : v ∈ S) : PsiE (W v) (RankinSelbergTheory.ZetaIntegralConvergence₂.ConjWhittakerFamily W' v) (test n S j v) σ = _ :=
    (congrArg intN (onS v m)).trans (unipotentQuotientIntegral_ball (j0 v) (finFactor_cont p p' v) (lN v) (lK v))
  rw [D.euler' E σ (fun _ => ⟨fc, fN⟩) int _ hp, integral_total p p' it, Finset.prod_congr rfl on, Finset.prod_mul_distrib]
  ring

variable (S) in
theorem exists_limit (hν : RankinSelbergTheory.IsSec ν) (a0 : RankinSelbergTheory.ArchimedeanFourierTransform₂ a 0 ≠ 0) {μ₁ : Measure (G1 K (Fin (n + 1)))} {D₁} (hμ₁ : μ₁.IsHaarMeasure)
    (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K _) D₁ μ₁) : ∃ c : ℂ, c ≠ 0 ∧ ∀ {χ} (U : Unram n S χ) {φ φ' w w' W W'} (ω : ℝ → Circle), Pure χ φ w W → Pure χ φ' w' W' →
      U.IsCasselmanShalikaOutside W → U.IsCasselmanShalikaOutside W' → (IsSmoothBoundedCuspidal φ ∧ ∀ v, Lev (W v)) → (IsSmoothBoundedCuspidal φ' ∧ ∀ v, Lev (W' v)) →
      (∀ τ g, φ (scA (aI τ) * g) = ω τ * φ g) → (∀ τ g, φ' (scA (aI τ) * g) = ω τ * φ' g) →
      (∀ σ : ℝ, 1 < σ → Integrable (total S a w w' W W' σ) (spaceMeasure S ν)) ∧
      Tendsto (fun σ => ∫ x, total S a w w' W W' σ x ∂spaceMeasure S ν) (𝓝[>] 1) (𝓝 (c / U.r * ∫ g in D₁, φ g.1 * conj (φ' g.1) ∂μ₁)) := by
  have := hν.1
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (G K (n + 1)), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨DN, hN⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds K _ μ hμ).1 0
  obtain ⟨c, c0, E⟩ := RankinSelbergTheory.Eu.euler K _ μ DN ν hμ hN hν
  replace c0 : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  obtain ⟨d, d0, res⟩ := exists_residue n.succ_pos hμ hN hμ₁ hD
  choose o o0 ho using fun v : RankinSelbergTheory.Pl K => exists_ballMass n v
  refine ⟨d * RankinSelbergTheory.ArchimedeanFourierTransform₂ a 0 * (∏ v ∈ S, o v) / c, div_ne_zero (mul_ne_zero (mul_ne_zero d0 a0) (Finset.prod_ne_zero_iff.2 fun v _ => o0 v)) c0, ?_⟩
  intro χ U φ φ' w w' W W' ω p p' cs cs' s s' z z'
  have (v : RankinSelbergTheory.Pl K) : ∃ j, 0 < j ∧ ∀ κ ∈ PrincipalCongruenceSubgroupGL v _ j, ∀ g, W v (g * κ) = W v g ∧ W' v (g * κ) = W' v g := by
    obtain ⟨i, i0, hi⟩ := s.2 v
    obtain ⟨k, -, hk⟩ := s'.2 v
    exact ⟨i + k, by omega, fun κ m g => ⟨hi κ (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) m) g, hk κ (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) m) g⟩⟩
  choose j j0 lev using this
  obtain ⟨int, lim⟩ := res χ φ φ' (RankinSelbergTheory.pureTensor₃ a (PhF (test n S j))) ω p.ps s.1 s'.1 (RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor a (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible (adm_test S j)).finiteSchwartzBruhat_prod₂) z z'
  have key (σ : ℝ) (h : 1 < σ) := unfolded_eq E U p p' cs cs' j0 lev h (int σ h)
  refine ⟨fun σ h => (key σ h).1, ?_⟩
  have m0 : ∏ v ∈ S, ballMass n (j v) v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => LocalHarmonicAnalysis.WhittakerTypeLFactors.integral_ballIndicator_ne_zero (j0 v)
  rw [fourierTransform_test_zero, Finset.prod_congr rfl fun v _ => ho v _ (j0 v), Finset.prod_mul_distrib] at lim
  generalize ∏ v ∈ S, ballMass n (j v) v = m at *
  have alg (A O P : ℂ) : d * A * O / c / U.r * P = d * (A * (O * m)) * P / (c * m * U.r) := by have := U.ne; field_simp
  have ne := mul_ne_zero (mul_ne_zero c0 m0) U.ne
  rw [alg]
  refine (lim.div (U.lim.const_mul (c * m)) ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin, (U.lim.const_mul (c * m)).eventually_ne ne] with σ h ne
  rw [Pi.div_apply, (key σ h).2, div_eq_iff ne]
  ring

end ArtinSoluble.X.A12.Norm
