import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Complex.Basic
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.KirillovKernel
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.AdelicCharacters
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.HolomorphyRightOfOne
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SymmetricExteriorSquareAsai
section
open MeasureTheory Filter Set
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergGlobalMeasure
variable {X H V G' : Type} [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace V] [MeasurableSpace G']
  {μ : Measure X} {η : Measure H} {ν : Measure V} [SFinite μ] [SFinite η] [SFinite ν]
def shear (l : X → ℝ) (hl : Measurable l) : (X × H) × ℝ ≃ᵐ (X × H) × ℝ where
  toFun p := (p.1, p.2 + l p.1.1)
  invFun p := (p.1, p.2 - l p.1.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hl.comp measurable_fst.fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hl.comp measurable_fst.fst))
theorem shear_mp (l : X → ℝ) (hl : Measurable l) :
    MeasurePreserving (shear (H := H) l hl) ((μ.prod η).prod volume) ((μ.prod η).prod volume) :=
  (MeasurePreserving.id (μ.prod η)).skew_product (g := fun (p : X × H) (t : ℝ) => t + l p.1)
    (measurable_snd.add (hl.comp measurable_fst.fst)) (.of_forall fun p => map_add_right_eq_self _ _)
theorem assoc {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {a : Measure A} {b : Measure B} {c : Measure C}
    [SFinite a] [SFinite b] [SFinite c] {f : A × (B × C) → ℂ} (i : Integrable f (a.prod (b.prod c))) :
    Integrable (fun p : (A × B) × C => f (p.1.1, p.1.2, p.2)) ((a.prod b).prod c) ∧
      ∫ p, f p ∂a.prod (b.prod c) = ∫ p : (A × B) × C, f (p.1.1, p.1.2, p.2) ∂(a.prod b).prod c :=
  ⟨((measurePreserving_prodAssoc a b c).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 i,
    ((measurePreserving_prodAssoc a b c).integral_comp' f).symm⟩
theorem fubini_integrable_and_integral_prod_shear {f : X × ((H × ℝ) × V) → ℂ} (i : Integrable f (μ.prod ((η.prod volume).prod ν))) {l : X → ℝ} (hl : Measurable l)
    {F : (X × H) × ℝ → ℂ} (e : ∀ x h τ, ∫ v, f (x, (h, τ), v) ∂ν = F ((x, h), τ + l x)) :
    Integrable F ((μ.prod η).prod volume) ∧ ∫ x, ∫ y, f (x, y) ∂(η.prod volume).prod ν ∂μ = ∫ p, F p ∂(μ.prod η).prod volume := by
  obtain ⟨i1, e1⟩ := assoc i
  obtain ⟨i2, e2⟩ := assoc i1.integral_prod_left
  have q : (fun p : (X × H) × ℝ => ∫ v, f (p.1.1, (p.1.2, p.2), v) ∂ν) = F ∘ shear l hl := funext fun p => e _ _ _
  refine ⟨((shear_mp l hl).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 (q ▸ i2), ?_⟩
  rw [← integral_prod _ i, e1, integral_prod _ i1, e2, ← (shear_mp l hl).integral_comp' F]
  exact congrArg _ q
theorem fubini_integrable_and_integral_prod_change_of_variables {B : X × G' → ℂ} (hB : Measurable B) {ρ : Measure G'} {e : H × ℝ → G'} (he : Measurable e) {c : NNReal} (c0 : c ≠ 0)
    (h : ρ = c • (η.prod volume).map e) (i : Integrable B (μ.prod ρ)) :
    Integrable (fun p : (X × H) × ℝ => B (p.1.1, e (p.1.2, p.2))) ((μ.prod η).prod volume) ∧
      ∫ p, B p ∂μ.prod ρ = c * ∫ p : (X × H) × ℝ, B (p.1.1, e (p.1.2, p.2)) ∂(μ.prod η).prod volume := by
  have m : Measurable (Prod.map (id : X → X) e) := measurable_id.prodMap he
  have q : μ.prod ρ = c • (μ.prod (η.prod volume)).map (Prod.map id e) := by
    rw [h, ← Measure.map_prod_map _ _ measurable_id he, Measure.map_id]
    exact Measure.prod_smul_right _
  rw [q] at i ⊢
  have i' := (integrable_smul_measure (c := (c : ENNReal)) (by simpa using c0) (by simp)).1 i
  obtain ⟨i1, e1⟩ := assoc (i'.comp_measurable m)
  refine ⟨i1, ?_⟩
  rw [integral_smul_nnreal_measure, integral_map m.aemeasurable hB.aestronglyMeasurable]
  simp only [Function.comp_def] at e1
  rw [e1]; simp [NNReal.smul_def]
theorem integral_prod_fundamentalDomain_eq {Γ : Type} [Group Γ] [Countable Γ] [MulAction Γ G'] [MeasurableConstSMul Γ G'] {ρ : Measure G'} [SFinite ρ]
    [SMulInvariantMeasure Γ G' ρ] {D D' : Set G'} (d : IsFundamentalDomain Γ D ρ) (d' : IsFundamentalDomain Γ D' ρ)
    {B : X × G' → ℂ} (hB : Measurable B) (inv : ∀ x (γ : Γ) g, B (x, γ • g) = B (x, g)) (i : Integrable B (μ.prod (ρ.restrict D))) :
    Integrable B (μ.prod (ρ.restrict D')) ∧ ∫ p, B p ∂μ.prod (ρ.restrict D) = ∫ p, B p ∂μ.prod (ρ.restrict D') := by
  have i' : Integrable B (μ.prod (ρ.restrict D')) := by
    obtain ⟨a, b⟩ := (integrable_prod_iff hB.aestronglyMeasurable).1 i
    refine (integrable_prod_iff hB.aestronglyMeasurable).2 ⟨a.mono fun x hx => (d.integrableOn_iff d' (inv x)).1 hx, ?_⟩
    refine b.congr (.of_forall fun x => d.setIntegral_eq d' fun γ g => by rw [inv])
  refine ⟨i', ?_⟩
  rw [integral_prod _ i, integral_prod _ i']
  exact integral_congr_ae (.of_forall fun x => d.setIntegral_eq d' (inv x))
theorem fibre {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q] {a : Measure P} {b : Measure Q} [SFinite a] [SFinite b]
    {F : P × ℝ → ℂ} {B : Q × ℝ → ℂ} (iF : Integrable F (a.prod volume)) (iB : Integrable B (b.prod volume))
    (h : ∀ τ, Integrable (fun p => F (p, τ)) a → Integrable (fun p => B (p, τ)) b → ∫ p, F (p, τ) ∂a = ∫ p, B (p, τ) ∂b) :
    ∫ p, F p ∂a.prod volume = ∫ p, B p ∂b.prod volume := by
  rw [integral_prod_symm _ iF, integral_prod_symm _ iB]
  refine integral_congr_ae ?_
  filter_upwards [iF.prod_left_ae, iB.prod_left_ae] with τ x y using h τ x y
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergGlobalMeasure
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory
open CMBaseChange (IsNormOneFundamentalDomain m1 IsKirillovTestFunction)
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
namespace BumpFriedbergGlobalMeasure
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main CMBaseChange.AsaiHolomorphy
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ}
def bf (Φ : ∀ v : Pl K, (Fin a → Fv K v) → ℂ) (g : G K a) : ℂ := pf Φ (fin (lr g))
def ExteriorSquareGlobalIntegrand (σ : Fin a ⊕ Fin b ≃ Fin k) (χ : Hecke K) (A : G K k → ℂ) (Φ : ∀ v : Pl K, (Fin a → Fv K v) → ℂ) (s t : ℂ)
    (p : G K a × G K b) : ℂ := A (AdelicBlockEmbedding σ p.1 p.2) * bf Φ p.1 * (ad p.1 : ℂ) ^ s * (cD χ p.2 * (ad p.2 : ℂ) ^ t)
theorem continuous_bf_of_admissible {Φ : ∀ v : Pl K, (Fin a → Fv K v) → ℂ} (hΦ : AdmΦ Φ) : Continuous (bf Φ) :=
  (isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂.1.continuous.comp (continuous_pi fun i => ((continuous_apply i).comp lr_cont).snd)
theorem continuous_global_integrand (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (χ : Hecke K) {A : G K k → ℂ} (cA : Continuous A) {Φ} (hΦ : AdmΦ Φ)
    (s t : ℂ) : Continuous (ExteriorSquareGlobalIntegrand σ χ A Φ s t) := by
  obtain ⟨c1, -, -, -, -, -, -, -, c9⟩ := hG K a b k σ hσ
  exact (((cA.comp c1).mul ((continuous_bf_of_admissible hΦ).comp continuous_fst)).mul ((ad_cpow_cont s).comp continuous_fst)).mul
    (((c9 χ).1.mul (ad_cpow_cont t)).comp continuous_snd)
theorem eB (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (ha : 0 < a) (χ : Hecke K) {f w : ArchimedeanGL₃ K k → ℂ} {W} (hW : AeS W)
    {Φ : ∀ v : Pl K, (Fin a → Fv K v) → ℂ} (hΦ : AdmΦ Φ) (w1 : w 1 = 1) {φ A : G K k → ℂ} (eφ : PartialWhittakerCoefficient (χK K) 1 φ = pW w W)
    (wA : ∀ h r, PartialWhittakerCoefficient (χK K) 1 A (h, r) = f h * PartialWhittakerCoefficient (χK K) 1 φ (1, r)) (s t : ℂ) :
    pairPureTensor (fI σ f χ s t) (fun v => Fl σ (W v) (Φ v) (cL χ v) s t) = ExteriorSquareGlobalIntegrand σ χ (PartialWhittakerCoefficient (χK K) 1 A) Φ s t := by
  funext p
  obtain ⟨-, -, -, -, -, c6, -, -, c9⟩ := hG K a b k σ hσ
  obtain ⟨-, -, d3, d4, -⟩ := c6 p.1 p.2
  obtain ⟨-, -, -, -, -, e6, e7, -⟩ := c9 χ
  have le : EqualRankIntegral.EulerProductLocalData (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1) Φ := ⟨ha, fun _ => continuous_const, fun _ => continuous_const,
    fun v => ((isLocalBruhatFamily_of_admissible hΦ).1 v).1.continuous, fun v a ha g => by simp, fun v a ha g => by simp,
    .of_forall fun _ => ⟨rfl, fun _ _ _ => rfl⟩, .of_forall fun _ => ⟨rfl, fun _ _ _ => rfl⟩, hΦ.2⟩
  have h1 : (Function.mulSupport fun v => W v (BlockEmbedding σ (cp v p.1.2) (cp v p.2.2))).Finite := by
    simpa only [d4] using LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS hW (AdelicBlockEmbedding σ p.1 p.2).2
  have h2 := LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS le.aeS_PE p.1.2
  have h3 := LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS (LocalIntegrandEulerProduct.localFactor_aestronglyMeasurable s) p.1.2
  have h4 : (Function.mulSupport fun v => cL χ v (GeneralLinearGroup.det (cp v p.2.2))).Finite :=
    (Filter.eventually_cofinite.1 (e6.and (AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ p.2.2))).subset fun v hv hp => hv (hp.1 _ (SymplecticTransfer.norm_det_K hp.2))
  have h5 := LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS (LocalIntegrandEulerProduct.localFactor_aestronglyMeasurable t) p.2.2
  have e : bf Φ p.1 = ∏ᶠ v, LastRowEvaluation₂ Φ v (cp v p.1.2) := finprod_congr fun v => by rw [fin_lr ha]; rfl
  have h12 := (h1.union h2).subset (Function.mulSupport_mul _ _)
  have q : ∏ᶠ v, Fl σ (W v) (Φ v) (cL χ v) s t (cp v p.1.2, cp v p.2.2) = (∏ᶠ v, W v (BlockEmbedding σ (cp v p.1.2) (cp v p.2.2))) *
      (∏ᶠ v, LastRowEvaluation₂ Φ v (cp v p.1.2)) * (∏ᶠ v, LocalIntegrandEulerProduct.DetNormPower₂ s v (cp v p.1.2)) *
      ((∏ᶠ v, cL χ v (GeneralLinearGroup.det (cp v p.2.2))) * ∏ᶠ v, LocalIntegrandEulerProduct.DetNormPower₂ t v (cp v p.2.2)) := by
    rw [← finprod_mul_distrib h1 h2, ← finprod_mul_distrib h12 h3, ← finprod_mul_distrib h4 h5,
      ← finprod_mul_distrib ((h12.union h3).subset (Function.mulSupport_mul _ _)) ((h4.union h5).subset (Function.mulSupport_mul _ _))]
    rfl
  rw [pairPureTensor, q, ExteriorSquareGlobalIntegrand, show AdelicBlockEmbedding σ p.1 p.2 = ((AdelicBlockEmbedding σ p.1 p.2).1, (AdelicBlockEmbedding σ p.1 p.2).2) from rfl, wA, eφ, pW, w1, e7 p.2, LocalIntegrandEulerProduct.ad_cpow p.1,
    LocalIntegrandEulerProduct.ad_cpow p.2, e, d3, fI]
  simp only [d4]
  ring
theorem unitriangular_one₂ {A : Type} [CommRing A] : SymplecticTransfer.UniT (1 : GL (Fin b) A) := fun i j h => rfl
set_option maxHeartbeats 800000 in
theorem global_integral_unfolding (hM : CmM) (hG : CmG) (hU : BumpFriedbergUnfolding₂) {σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)} (hσ : IsInterleaving σ) {χ : Hecke K} (hχ : IsUnitaryHeckeCharacter₃ χ)
    {μ : Measure (G K (a + 1))} {μ' : Measure (GG K b)} {DP DN D' DN'} (hμ : μ.IsHaarMeasure) (hμ' : μ'.IsHaarMeasure)
    (dP : IsRationalFundamentalDomain a μ DP) (dN : IsRationalFundamentalDomain 0 μ DN) (d' : IsNormOneFundamentalDomain b μ' D') (dN' : IsNormOneFundamentalDomain 0 μ' DN') {Φ} (hΦ : AdmΦ Φ)
    {A : G K (k + 1) → ℂ} (cA : Continuous A) (pA : IsMirabolicRationalInvariant A)
    (qA : ∀ γ g, lr (rationalToAdelicGL₄ K _ γ * g) = lr g → A (rationalToAdelicGL₄ K _ γ * g) = A g)
    (tA : ∀ x, ∃ φ' : G K (k + 1) → ℂ, RankinSelbergTheory.IsSmoothBoundedCuspidal φ' ∧ ∀ p, lr p = lr 1 → A (p * x) = φ' p) (s t : ℂ) (z : IdeleGroup₃ K)
    (i : Integrable (fun p : G K (a + 1) × GG K b => ExteriorSquareGlobalIntegrand σ χ A Φ s t (p.1, scA z * p.2.1)) ((μ.restrict DP).prod (μ'.restrict D')))
    (j : Integrable (fun p : G K (a + 1) × GG K b => ExteriorSquareGlobalIntegrand σ χ (PartialWhittakerCoefficient (χK K) 1 A) Φ s t (p.1, scA z * p.2.1))
      ((μ.restrict DN).prod (μ'.restrict DN'))) :
    ∫ p : G K (a + 1) × GG K b, ExteriorSquareGlobalIntegrand σ χ A Φ s t (p.1, scA z * p.2.1) ∂(μ.restrict DP).prod (μ'.restrict D') =
      ∫ p : G K (a + 1) × GG K b, ExteriorSquareGlobalIntegrand σ χ (PartialWhittakerCoefficient (χK K) 1 A) Φ s t (p.1, scA z * p.2.1) ∂(μ.restrict DN).prod (μ'.restrict DN') := by
  have hn := a.succ_pos
  obtain ⟨c1, c2, c3, c4, c5, c6, -, -, c9⟩ := hG K _ _ _ σ hσ
  have m : Measurable fun p : G K (a + 1) × GG K b => ((p.1, scA z * p.2.1) : G K (a + 1) × G K b) :=
    measurable_fst.prodMk ((continuous_const.mul continuous_subtype_val).measurable.comp measurable_snd)
  have l1 : ∀ (u g : G K (a + 1)) (h : G K b), AdelicBlockEmbedding σ (u * g) h = AdelicBlockEmbedding σ u 1 * AdelicBlockEmbedding σ g h := fun u g h => by rw [← c2, one_mul]
  refine hU K a b k σ χ μ μ' DP DN D' DN' _ _ hσ hχ hμ hμ' dP dN d' dN' ((continuous_global_integrand hG hσ χ cA hΦ s t).measurable.comp m)
    ((continuous_global_integrand hG hσ χ (W_cont LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK cA 1) hΦ s t).measurable.comp m) ?_ ?_ i j fun x => ?_
  · intro h γ m g
    have lp := lr_P hn γ m g
    simp only [ExteriorSquareGlobalIntegrand, bf, lp, ad_P γ m]
    obtain ⟨γ, m, rfl⟩ := m
    have e : AdelicBlockEmbedding σ (rationalToAdelicGL₄ K _ γ * g) (scA z * h.1) = rationalToAdelicGL₄ K _ (BlockEmbedding σ γ 1) * AdelicBlockEmbedding σ g (scA z * h.1) := by
      rw [l1, ← c4, map_one]
    rw [e, qA _ _ (by rw [← e, (c6 _ _).2.2.2.2.1 hn, (c6 _ _).2.2.2.2.1 hn, lp])]
  · intro h u hu g
    simp only [ExteriorSquareGlobalIntegrand, bf, lr_N hn u hu, ad_N u hu]
    have e : jG (AdelicBlockEmbedding σ u (1 : G K b)) = BlockEmbedding σ (jG u) 1 := by rw [AdelicBlockEmbedding, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, map_one]
    obtain ⟨p, q⟩ := (hM _ _ _ _ σ hσ).2.2.2 (jG u) 1 hu unitriangular_one₂
    rw [l1, WK_mul_of_uniT (mirabolicAutomorphic_of_continuous_of_invariant cA pA) (e ▸ p), e, q, AddChar.map_zero_eq_one, one_mul]
  · obtain ⟨φ', s', e'⟩ := tA (AdelicBlockEmbedding σ x (scA z))
    refine ⟨(bf Φ x * (ad x : ℂ) ^ s * (cD χ (scA z : G K b) * (ad (scA z : G K b) : ℂ) ^ t)) • φ', sc_smul s' _, fun g h h1 h2 => ?_⟩
    have l' : lr (AdelicBlockEmbedding σ g h.1) = lr 1 := by rw [← c3, (c6 _ _).2.2.2.2.1 hn, (c6 _ _).2.2.2.2.1 hn, h1]
    have e1 : bf Φ (g * x) = bf Φ x := by simp only [bf, lr_mul h1]
    have e2 : AdelicBlockEmbedding σ (g * x) (scA z * h.1) = AdelicBlockEmbedding σ g h.1 * AdelicBlockEmbedding σ x (scA z) := by rw [← c2, adelicScalar_comm]
    have e3 : ad h.1 = 1 := mem_normOneSubgroup.1 h.2
    simp only [ExteriorSquareGlobalIntegrand, e1, e2, ad_mul, h2, e3, one_mul, mul_one, (c9 χ).2.1]
    constructor
    · simp only [e' _ l', Pi.smul_apply, smul_eq_mul]; ring
    · rw [show PartialWhittakerCoefficient (χK K) 1 A (AdelicBlockEmbedding σ g h.1 * AdelicBlockEmbedding σ x (scA z)) = PartialWhittakerCoefficient (χK K) 1 (SymplecticTransfer.rt (AdelicBlockEmbedding σ x (scA z)) A) (AdelicBlockEmbedding σ g h.1) by
          simp only [PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc], WK_congr_of_lr_eq k.succ_pos _ (a := SymplecticTransfer.rt _ A) (b := φ') (fun p hp => e' p hp) l']
      simp only [PartialWhittakerCoefficient, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring
end BumpFriedbergGlobalMeasure
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory
open CMBaseChange (IsNormOneFundamentalDomain m1 IsKirillovTestFunction)
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
namespace BumpFriedbergGlobalMeasure
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main CMBaseChange.AsaiHolomorphy
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ}
theorem sfG {n : ℕ} (μ : Measure (G K n)) (h : μ.IsHaarMeasure) : SigmaFinite μ :=
  @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ EqualRankIntegral.gSig
theorem sc1 {n : ℕ} : SecondCountableTopology (GG K n) := TopologicalSpace.Subtype.secondCountableTopology _
theorem sf1 {n : ℕ} (μ : Measure (GG K n)) (h : μ.IsHaarMeasure) : SigmaFinite μ :=
  @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ (@sigmaCompactSpace_of_locallyCompact_secondCountable _ _ locallyCompactSpace_normOne_adelic_group sc1)
theorem exists_fundamentalDomain_one {n : ℕ} (j : ℕ) (μ : Measure (GG K n)) : ∃ D, IsNormOneFundamentalDomain j μ D := by
  have := sc1 (K := K) (n := n)
  obtain ⟨D, -, h⟩ := L2.exists_fd ((ΓR K n j).comap (G1 K (Fin n)).subtype)
  exact ⟨D, h μ⟩
theorem continuous_scalar_mul_fst [Nonempty (Fin b)] : Continuous fun p : GG K b × ℝ => (scA (aI p.2) * p.1.1 : G K b) :=
  (a_cont.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)
theorem bumpFriedberg_unfolding_identity (hM : CmM) (hG : CmG) (hU : BumpFriedbergUnfolding₂) (hN : NormOneSplittingModUnipotent) {σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)} (hσ : IsInterleaving σ) (hb : 0 < b)
    {χ : Hecke K} (hχ : IsUnitaryHeckeCharacter₃ χ) {μ : Measure (G K (a + 1))} {μ' : Measure (G K b)} {μ₁ : Measure (GG K b)} {DP DN D' DN'}
    (hμ : μ.IsHaarMeasure) (hμ' : μ'.IsHaarMeasure) (h₁ : μ₁.IsHaarMeasure)
    (dP : IsRationalFundamentalDomain a μ DP) (dN : IsRationalFundamentalDomain 0 μ DN) (d' : IsNormOneFundamentalDomain b μ₁ D') (dN' : IsRationalFundamentalDomain 0 μ' DN') {Φ} (hΦ : AdmΦ Φ)
    {A : G K (k + 1) → ℂ} (cA : Continuous A) (pA : IsMirabolicRationalInvariant A)
    (qA : ∀ γ g, lr (rationalToAdelicGL₄ K _ γ * g) = lr g → A (rationalToAdelicGL₄ K _ γ * g) = A g)
    (tA : ∀ x, ∃ φ' : G K (k + 1) → ℂ, RankinSelbergTheory.IsSmoothBoundedCuspidal φ' ∧ ∀ p, lr p = lr 1 → A (p * x) = φ' p) : ∃ c : ℂ, ∀ s t : ℂ,
    Integrable (fun p : (G K (a + 1) × GG K b) × ℝ => ExteriorSquareGlobalIntegrand σ χ A Φ s t (p.1.1, scA (aI p.2) * p.1.2.1))
      (((μ.restrict DP).prod (μ₁.restrict D')).prod volume) →
    Integrable (ExteriorSquareGlobalIntegrand σ χ (PartialWhittakerCoefficient (χK K) 1 A) Φ s t) ((μ.restrict DN).prod (μ'.restrict DN')) →
    ∫ p, ExteriorSquareGlobalIntegrand σ χ (PartialWhittakerCoefficient (χK K) 1 A) Φ s t p ∂(μ.restrict DN).prod (μ'.restrict DN') =
      c * ∫ p : (G K (a + 1) × GG K b) × ℝ, ExteriorSquareGlobalIntegrand σ χ A Φ s t (p.1.1, scA (aI p.2) * p.1.2.1)
        ∂((μ.restrict DP).prod (μ₁.restrict D')).prod volume := by
  have := sfG μ hμ; have := sfG μ' hμ'; have := sf1 μ₁ h₁; have := sc1 (K := K) (n := b)
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  obtain ⟨c, c0, hc⟩ := hN K b μ' μ₁ hb hμ' h₁
  obtain ⟨D₁, d₁⟩ := exists_fundamentalDomain_one 0 μ₁
  obtain ⟨D, d, e⟩ := hc 0 D₁ d₁
  refine ⟨c, fun s t i j => ?_⟩
  have m := (continuous_global_integrand hG hσ χ (W_cont LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK cA 1) hΦ s t).measurable
  obtain ⟨-, c2, -, -, -, -, -, -, c9⟩ := hG K _ _ _ σ hσ
  obtain ⟨j1, e1⟩ := integral_prod_fundamentalDomain_eq dN' d m (fun x γ g => by
    obtain ⟨_, δ, hδ, rfl⟩ := γ
    show ExteriorSquareGlobalIntegrand σ χ _ Φ s t (x, rationalToAdelicGL₄ K _ δ * g) = _
    have u : SymplecticTransfer.UniT (jG (rationalToAdelicGL₄ K _ δ)) := fun i j h => by
      show φK K (δ.val i j) = _
      rw [hδ i j (Nat.zero_le _) h, one_apply]; simp only [eq_comm (a := i)]; split_ifs <;> simp
    have e : jG (AdelicBlockEmbedding σ (1 : G K (a + 1)) (rationalToAdelicGL₄ K _ δ)) = BlockEmbedding σ 1 (jG (rationalToAdelicGL₄ K _ δ)) := by rw [AdelicBlockEmbedding, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, map_one]
    obtain ⟨p, q⟩ := (hM _ _ _ _ σ hσ).2.2.2 1 _ unitriangular_one₂ u
    have l : AdelicBlockEmbedding σ x (rationalToAdelicGL₄ K _ δ * g) = AdelicBlockEmbedding σ 1 (rationalToAdelicGL₄ K _ δ) * AdelicBlockEmbedding σ x g := by rw [← c2, one_mul]
    simp only [ExteriorSquareGlobalIntegrand, ad_G, (c9 χ).2.1, (c9 χ).2.2.1, one_mul]
    rw [l, WK_mul_of_uniT (mirabolicAutomorphic_of_continuous_of_invariant cA pA) (e ▸ p), e, q, AddChar.map_zero_eq_one, one_mul]) j
  obtain ⟨j2, e2⟩ := fubini_integrable_and_integral_prod_change_of_variables m continuous_scalar_mul_fst.measurable c0 e j1
  rw [e1, e2, fibre i j2 fun τ x y => global_integral_unfolding hM hG hU hσ hχ hμ h₁ dP dN d' d₁ hΦ cA pA qA tA s t (aI τ) x y]
def ll (σ : Fin a ⊕ Fin b ≃ Fin k) : ArchimedeanRowVector K (Fin a) →ₗ[ℝ] ArchimedeanRowVector K (Fin k) where
  toFun u := fun r => Sum.elim u 0 (σ.symm r)
  map_add' x y := by funext r; rcases h : σ.symm r with i | i <;> simp [h]
  map_smul' c x := by funext r; rcases h : σ.symm r with i | i <;> simp [h]
theorem inf_sum_elim_zero_eq_ll (σ : Fin a ⊕ Fin b ≃ Fin k) (x : AdelicRowVector K (Fin a)) : inf (fun r => Sum.elim x 0 (σ.symm r)) = ll σ (inf x) := by
  funext r
  show (Sum.elim x 0 (σ.symm r)).1 = Sum.elim (inf x) 0 (σ.symm r)
  rcases σ.symm r with i | i <;> rfl
theorem norm_le_one_add_norm_ll_pow (σ : Fin a ⊕ Fin b ≃ Fin k) : ∃ (m : ℕ) (C : ℝ), ∀ u : ArchimedeanRowVector K (Fin a), ‖u‖ ≤ C * (1 + ‖(ll σ).toContinuousLinearMap u‖) ^ m := by
  refine ⟨1, 1, fun u => ?_⟩
  have e : ‖u‖ ≤ ‖(ll σ).toContinuousLinearMap u‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    have := norm_le_pi_norm ((ll σ).toContinuousLinearMap u) (σ (.inl i))
    have q : (ll σ).toContinuousLinearMap u (σ (.inl i)) = u i := by
      show Sum.elim u 0 (σ.symm (σ (.inl i))) = u i
      rw [Equiv.symm_apply_apply]; rfl
    rwa [q] at this
  rw [pow_one]; linarith
def pb (σ : Fin a ⊕ Fin b ≃ Fin k) : SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ →L[ℂ] SchwartzMap (ArchimedeanRowVector K (Fin a)) ℂ :=
  SchwartzMap.compCLM ℂ (ll (K := K) σ).toContinuousLinearMap.hasTemperateGrowth (norm_le_one_add_norm_ll_pow (K := K) σ)
theorem schwartz_block_pullback_apply (σ : Fin a ⊕ Fin b ≃ Fin k) (f : SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ) (u) : pb σ f u = f (ll σ u) := rfl
theorem schwartz_seminorm_bound_of_clm (T : SchwartzMap (ArchimedeanRowVector K (Fin b)) ℂ →L[ℂ] SchwartzMap (ArchimedeanRowVector K (Fin a)) ℂ) (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f B, SchwartzSeminormsBounded m B f → SchwartzSeminormsBounded k (C * B) (T f) := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (ArchimedeanRowVector K (Fin b)) ℂ)
    (((Finset.Iic (k, k)).sup (schwartzSeminormFamily ℝ (ArchimedeanRowVector K (Fin a)) ℂ)).comp (T.restrictScalars ℝ).toLinearMap)
    ((Seminorm.continuous_finsetSup fun p _ => (schwartz_withSeminorms ℝ (ArchimedeanRowVector K (Fin a)) ℂ).continuous_seminorm p).comp T.continuous)
  refine ⟨s.sup fun p => max p.1 p.2, C, C.2, fun f B hB i hi j hj => ((Seminorm.le_finset_sup_apply
    (p := schwartzSeminormFamily ℝ (ArchimedeanRowVector K (Fin a)) ℂ) (i := (i, j)) (s := Finset.Iic (k, k)) (Finset.mem_Iic.2 ⟨hi, hj⟩)).trans (h f)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le hB.nonneg fun p hp => ?_) C.2
  have := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
  exact hB _ ((le_max_left _ _).trans this) _ ((le_max_right _ _).trans this)
theorem norm_le_one_add_norm_rpow_neg_mul (hn : 0 < k) {Ψ : ArchimedeanRowVector K (Fin k) → G K k → ℂ} {f} (h : KirillovKernel.KirillovKernelFamily Ψ f) (N M : ℕ) :
    ∃ C : ℝ, ∀ y g, ‖Ψ y g‖ ≤ C * (1 + ‖y‖) ^ (-(M : ℝ)) * m1 g ^ N := by
  obtain ⟨U, hU, hf⟩ := h.lev
  obtain ⟨kd, Cd, hd⟩ := A2.decay K k U N hn hU
  obtain ⟨β, hβ⟩ := h.sem kd M
  exact ⟨Cd * β, fun y g => (hd _ _ (h.sc y) (hf y) (hβ y) g).trans_eq (by rw [m1]; ring)⟩
theorem num {C c : ℝ} (c0 : 0 < c) (N : ℕ) (B : ℝ) : ∃ (M : ℕ) (E : ℝ), ∀ x y τ : ℝ, 0 ≤ x → x ^ 2 ≤ C * y → x ≤ C * Real.exp (-c * |τ|) →
    x ^ M * Real.exp (B * τ) ≤ E * Real.exp (-1 * |τ|) * y ^ N := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((|B| + 1) / c)
  rw [div_le_iff₀ c0] at hM
  refine ⟨2 * N + M, C ^ N * C ^ M, fun x y τ x0 h1 h2 => ?_⟩
  have p1 := pow_le_pow_left₀ (sq_nonneg x) h1 N
  have p2 := pow_le_pow_left₀ x0 h2 M
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left (x0.trans h2) (Real.exp_pos _)
  have q : Real.exp (-c * |τ|) ^ M * Real.exp (B * τ) ≤ Real.exp (-1 * |τ|) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : B * τ ≤ |B| * |τ| := by rw [← abs_mul]; exact le_abs_self _
    have := mul_le_mul_of_nonneg_right hM (abs_nonneg τ)
    exact Real.exp_le_exp.2 (by nlinarith)
  have y0 := (pow_nonneg (sq_nonneg x) N).trans p1
  calc _ = (x ^ 2) ^ N * (x ^ M * Real.exp (B * τ)) := by rw [pow_add, pow_mul]; ring
    _ ≤ (C * y) ^ N * ((C * Real.exp (-c * |τ|)) ^ M * Real.exp (B * τ)) :=
      mul_le_mul p1 (mul_le_mul_of_nonneg_right p2 (Real.exp_pos _).le) (by positivity) y0
    _ = (C * y) ^ N * C ^ M * (Real.exp (-c * |τ|) ^ M * Real.exp (B * τ)) := by rw [mul_pow C (Real.exp _)]; ring
    _ ≤ (C * y) ^ N * C ^ M * Real.exp (-1 * |τ|) := mul_le_mul_of_nonneg_left q (mul_nonneg y0 (pow_nonneg C0 _))
    _ = _ := by rw [mul_pow]; ring
theorem fubini_integrable_family_integrand {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {n : ℕ} (hn : 0 < n) {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure)
    {DP} (hP : IsRationalFundamentalDomain (n - 1) μ DP) {F : Y → G K n → ℂ} {Φ : Y → AdelicRowVector K (Fin n) → ℂ} {L : ℕ} (hL : 0 < L) {s : ℂ} (hs : 1 < s.re)
    (m0 : Measurable fun p : G K n × Y => F p.2 p.1 * Φ p.2 (lr p.1) * (ad p.1 : ℂ) ^ s)
    (hb : ∀ k : ℕ, ∃ α β : Y → ℝ, Integrable (fun y => β y * α y) ν ∧ ∀ y, (∀ g, ‖F y g‖ ≤ β y * m1 g ^ k) ∧
      Bd L k (α y) (Φ y) ∧ Bd L k (α y) (FT (Φ y))) :
    Integrable (fun p : G K n × Y => F p.2 p.1 * Φ p.2 (lr p.1) * (ad p.1 : ℂ) ^ s) ((μ.restrict DP).prod ν) := by
  have : NeZero n := ⟨hn.ne'⟩
  have := sfG μ hμ
  obtain ⟨N, hN⟩ := KirillovKernel.fin_int hP hL hs
  obtain ⟨α, β, αi, hb⟩ := hb N
  have m : Measurable fun g : G K n => KirillovKernel.mF N g * (((wt L N (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (s.re : ℂ)) :=
    (KirillovKernel.measurable_mF N).mul ((Complex.measurable_ofReal.comp (C2.wt_meas L N)).mul (EqualRankIntegral.ad_cpow_cont _).measurable)
  have i : Integrable (fun g : G K n => KirillovKernel.mF N g * (((wt L N (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (s.re : ℂ))) (μ.restrict DP) :=
    ⟨m.aestronglyMeasurable, hN⟩
  refine (i.norm.mul_prod αi).mono' m0.aestronglyMeasurable (.of_forall fun p => ?_)
  have a := (hb p.2).1 p.1
  have b := (hb p.2).2.1.le (lr p.1)
  have a0 : 0 ≤ ad p.1 ^ s.re := (Real.rpow_pos_of_pos (RankinSelbergTheory.ad_pos p.1) _).le
  rw [norm_mul, norm_mul, norm_mul, norm_mul, KirillovKernel.norm_mF_eq_pow, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _),
    EqualRankIntegral.norm_cpow_ad, EqualRankIntegral.norm_cpow_ad, Complex.ofReal_re]
  calc _ ≤ (β p.2 * m1 p.1 ^ N) * (α p.2 * wt L N (lr p.1)) * ad p.1 ^ s.re :=
        mul_le_mul_of_nonneg_right (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)) a0
    _ = _ := by ring
theorem exp_cpow (x : ℝ) (s : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ s = Complex.exp (x * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'), ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
theorem shift (g : G K (a + 1)) (h : GG K b) (τ β : ℝ) (s : ℂ) :
    (Real.exp (nd K (Fin b) * β * τ) : ℂ) * (ad g : ℂ) ^ (s + b * β / (a + 1)) =
      (ad g : ℂ) ^ s * (ad (scA (aI (τ + lg g)) * h.1 : G K b) : ℂ) ^ (β : ℂ) := by
  have e3 : ad h.1 = 1 := mem_normOneSubgroup.1 h.2
  rw [ad_mul, e3, mul_one, ad_a, ad_eq g, exp_cpow, exp_cpow, exp_cpow, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    show lg g = tG g from rfl]
  congr 1
  have : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast a.succ_ne_zero
  simp only [nd, Fintype.card_fin]
  push_cast
  field_simp
  ring
end BumpFriedbergGlobalMeasure
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory
open CMBaseChange (IsNormOneFundamentalDomain m1 IsKirillovTestFunction)
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
namespace BumpFriedbergGlobalMeasure
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main CMBaseChange.AsaiHolomorphy
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ}
def sp (p : GG K b × ℝ) (g : G K a) : G K b := scA (aI (p.2 + lg g)) * p.1.1
theorem sp_ratG_mul (p : GG K b × ℝ) (γ) (g : G K a) : sp p (rationalToAdelicGL₄ K _ γ * g) = sp p g := by simp only [sp, lg, ad_G]
theorem sp_scA_mul [Nonempty (Fin b)] (p : GG K b × ℝ) (τ : ℝ) (g : G K (a + 1)) : sp p (scA (aI τ) * g) = scA (aI τ) * sp p g := by
  have : lg (scA (aI τ) * g) = τ + lg g := by
    show tG _ = τ + tG g
    rw [logNormDet_mul, tG_scA_aI]
  rw [sp, sp, a_mul, this]; congr 3; ring
def BumpFriedbergFamily (σ : Fin a ⊕ Fin b ≃ Fin k) (χ : Hecke K) (Ψ : ArchimedeanRowVector K (Fin k) → G K k → ℂ) (β : ℝ) (y : (GG K b × ℝ) × ArchimedeanRowVector K (Fin k)) (g : G K a) : ℂ :=
  Ψ y.2 (AdelicBlockEmbedding σ g (sp y.1 g)) * (cD χ (sp y.1 g) * (Real.exp (nd K (Fin b) * β * y.1.2) : ℂ))
theorem norm_bumpFriedbergFamily_le (hD : Dec) {σ : Fin a ⊕ Fin b ≃ Fin (k + 1)} (hσ : IsInterleaving σ) (hb : 0 < b) {χ : Hecke K} (hχ : IsUnitaryHeckeCharacter₃ χ)
    {Ψ : ArchimedeanRowVector K (Fin (k + 1)) → G K (k + 1) → ℂ} {f} (h : KirillovKernel.KirillovKernelFamily Ψ f) (β : ℝ) (N M : ℕ) : ∃ C : ℝ, ∀ y (g : G K a),
    ‖BumpFriedbergFamily σ χ Ψ β y g‖ ≤ C * Real.exp (-1 * |y.1.2|) * (1 + ‖y.2‖) ^ (-(M : ℝ)) * m1 g ^ N := by
  obtain ⟨C, c, c0, hC⟩ := hD K a b _ σ hσ hb
  obtain ⟨N', E, hE⟩ := num (C := C) c0 N (nd K (Fin b) * β)
  obtain ⟨B, hB⟩ := norm_le_one_add_norm_rpow_neg_mul k.succ_pos h N' M
  refine ⟨B * E, fun y g => ?_⟩
  have p := KirillovKernel.m1_pos (AdelicBlockEmbedding σ g (sp y.1 g))
  have e1 := hB y.2 (AdelicBlockEmbedding σ g (sp y.1 g))
  have e2 := hE _ _ _ p.le (hC g y.1.2 y.1.1).1 (hC g y.1.2 y.1.1).2
  have b0 : 0 ≤ B * (1 + ‖y.2‖) ^ (-(M : ℝ)) := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans e1) (pow_pos p _)
  rw [BumpFriedbergFamily, norm_mul, norm_mul, cD, hχ, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ B * (1 + ‖y.2‖) ^ (-(M : ℝ)) * (m1 (AdelicBlockEmbedding σ g (sp y.1 g)) ^ N' * Real.exp (nd K (Fin b) * β * y.1.2)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 b0
    _ = _ := by ring
theorem continuous_bumpFriedbergFamily (hG : CmG) {σ : Fin a ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (hb : 0 < b) (χ : Hecke K)
    {Ψ : ArchimedeanRowVector K (Fin k) → G K k → ℂ} {f} (h : KirillovKernel.KirillovKernelFamily Ψ f) (β : ℝ) :
    Continuous fun p : ((GG K b × ℝ) × ArchimedeanRowVector K (Fin k)) × G K a => BumpFriedbergFamily σ χ Ψ β p.1 p.2 := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  obtain ⟨c1, -, -, -, -, -, -, -, c9⟩ := hG K _ _ _ σ hσ
  have l : Continuous (lg : G K a → ℝ) := continuous_logNormDet
  have s0 : Continuous fun p : ((GG K b × ℝ) × ArchimedeanRowVector K (Fin k)) × G K a => (scA (aI (p.1.1.2 + lg p.2)) : G K b) :=
    a_cont.comp (continuous_fst.fst.snd.add (l.comp continuous_snd))
  have s1 : Continuous fun p : ((GG K b × ℝ) × ArchimedeanRowVector K (Fin k)) × G K a => (p.1.1.1.1 : G K b) :=
    continuous_subtype_val.comp continuous_fst.fst.fst
  have s : Continuous fun p : ((GG K b × ℝ) × ArchimedeanRowVector K (Fin k)) × G K a => sp p.1.1 p.2 := s0.mul s1
  have j : Continuous fun p : ((GG K b × ℝ) × ArchimedeanRowVector K (Fin k)) × G K a => AdelicBlockEmbedding σ p.2 (sp p.1.1 p.2) :=
    c1.comp (f := fun p : ((GG K b × ℝ) × ArchimedeanRowVector K (Fin k)) × G K a => (p.2, sp p.1.1 p.2)) (continuous_snd.prodMk s)
  have j2 : Continuous fun p : ((GG K b × ℝ) × ArchimedeanRowVector K (Fin k)) × G K a => Ψ p.1.2 (AdelicBlockEmbedding σ p.2 (sp p.1.1 p.2)) :=
    h.joint.comp (f := fun p : ((GG K b × ℝ) × ArchimedeanRowVector K (Fin k)) × G K a => (p.1.2, AdelicBlockEmbedding σ p.2 (sp p.1.1 p.2))) (continuous_fst.snd.prodMk j)
  exact j2.mul (((c9 χ).1.comp s).mul
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_fst.fst.snd))))
theorem Φ_cont {Z : Type} [TopologicalSpace Z] (σ : Fin a ⊕ Fin b ≃ Fin k) {aa : ArchimedeanRowVector K (Fin k) → SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ}
    (ac : Continuous fun p : ArchimedeanRowVector K (Fin k) × ArchimedeanRowVector K (Fin k) => aa p.1 p.2) {Φ : ∀ v : Pl K, (Fin a → Fv K v) → ℂ} (hΦ : AdmΦ Φ) :
    Continuous fun p : (Z × ArchimedeanRowVector K (Fin k)) × AdelicRowVector K (Fin a) => pureTensor₃ (pb σ (aa p.1.2)) (pf Φ) p.2 :=
  (ac.comp (continuous_fst.snd.prodMk (((ll σ).continuous_of_finiteDimensional.comp EqualRankIntegral.inf_cont).comp continuous_snd))).mul
    (((isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂.1.continuous.comp EqualRankIntegral.fin_cont).comp continuous_snd)
theorem bumpFriedbergFamily_bounds (hD : Dec) {σ : Fin a ⊕ Fin b ≃ Fin (k + 1)} (hσ : IsInterleaving σ) (hb : 0 < b) {χ : Hecke K} (hχ : IsUnitaryHeckeCharacter₃ χ)
    {Ψ : ArchimedeanRowVector K (Fin (k + 1)) → G K (k + 1) → ℂ} {f} (hk : KirillovKernel.KirillovKernelFamily Ψ f) (β : ℝ) {aa : ArchimedeanRowVector K (Fin (k + 1)) → SchwartzMap (ArchimedeanRowVector K (Fin (k + 1))) ℂ}
    (as : ∀ k l, ∃ (C : ℝ) (N : ℕ), ∀ y, SchwartzMap.seminorm ℝ k l (aa y) ≤ C * (1 + ‖y‖) ^ N)
    {Φ : ∀ v : Pl K, (Fin a → Fv K v) → ℂ} (hΦ : AdmΦ Φ) (η : Measure (GG K b)) [IsFiniteMeasure η] :
    ∃ Lt, 0 < Lt ∧ ∀ j : ℕ, ∃ α γ : (GG K b × ℝ) × ArchimedeanRowVector K (Fin (k + 1)) → ℝ,
      Integrable (fun y => γ y * α y) ((η.prod volume).prod (μI K _)) ∧ ∀ y, (∀ g, ‖BumpFriedbergFamily σ χ Ψ β y g‖ ≤ γ y * m1 g ^ j) ∧
      Bd Lt j (α y) (pureTensor₃ (pb σ (aa y.2)) (pf Φ)) ∧ Bd Lt j (α y) (FT (pureTensor₃ (pb σ (aa y.2)) (pf Φ))) := by
  have : SigmaFinite (μI K (Fin (k + 1))) := by unfold μI; infer_instance
  have : SFinite (μI K (Fin (k + 1))) := by first | exact instSFiniteOfSigmaFinite | infer_instance
  obtain ⟨Lt, Lt0, hten⟩ := pureTensor_bound_of_seminorms (isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  refine ⟨Lt, Lt0, fun j => ?_⟩
  obtain ⟨m, C₂, -, h2⟩ := hten j
  obtain ⟨m', C₁, -, h1⟩ := schwartz_seminorm_bound_of_clm (pb (K := K) σ) m
  obtain ⟨C₃, N, h3⟩ := exists_seminorm_polynomial_bound as m'
  set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin (k + 1))) + 1
  obtain ⟨C, hC⟩ := norm_bumpFriedbergFamily_le hD hσ hb hχ hk β j (N + r)
  refine ⟨fun y => C₂ * (C₁ * (C₃ * (1 + ‖y.2‖) ^ N)), fun y => C * Real.exp (-1 * |y.1.2|) * (1 + ‖y.2‖) ^ (-((N + r : ℕ) : ℝ)), ?_,
    fun y => ⟨hC y, h2 _ _ (h1 _ _ (h3 y.2))⟩⟩
  refine (((integrable_const (μ := η) (C * C₂ * C₁ * C₃)).mul_prod (exp_abs_int one_pos)).mul_prod
    (y_int (K := K) (n := k + 1) r (by omega))).congr (.of_forall fun y => ?_)
  beta_reduce
  rw [← KirillovKernel.one_add_norm_rpow_neg_add_mul y.2 N r, Real.rpow_natCast]; ring
theorem inner (hG : CmG) {σ : Fin (a + 1) ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (χ : Hecke K) (Ψ : ArchimedeanRowVector K (Fin k) → G K k → ℂ) (β : ℝ)
    (aa : ArchimedeanRowVector K (Fin k) → SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ) (Φ : ∀ v : Pl K, (Fin (a + 1) → Fv K v) → ℂ) (s : ℂ) (g : G K (a + 1))
    (h : GG K b) (τ : ℝ) :
    ∫ v, BumpFriedbergFamily σ χ Ψ β ((h, τ), v) g * pureTensor₃ (pb σ (aa v)) (pf Φ) (lr g) * (ad g : ℂ) ^ (s + b * β / (a + 1)) ∂μI K _ =
      ExteriorSquareGlobalIntegrand σ χ (AK' Ψ fun y x => aa y x) Φ s β (g, scA (aI (τ + lg g)) * h.1) := by
  obtain ⟨-, -, -, -, -, c6, -⟩ := hG K _ _ _ σ hσ
  have q := shift g h τ β s
  rw [mul_assoc (nd K (Fin b))] at q
  have l : ll σ (inf (lr g)) = inf (lr (AdelicBlockEmbedding σ g (scA (aI (τ + lg g)) * h.1))) := by rw [(c6 _ _).2.2.2.2.1 a.succ_pos, inf_sum_elim_zero_eq_ll]
  simp only [ExteriorSquareGlobalIntegrand, AK', BumpFriedbergFamily, sp, pureTensor₃, schwartz_block_pullback_apply, l, bf, mul_assoc, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  linear_combination (Ψ y (AdelicBlockEmbedding σ g (scA (aI (τ + lg g)) * h.1)) * cD χ (scA (aI (τ + lg g)) * h.1) *
    aa y (inf (lr (AdelicBlockEmbedding σ g (scA (aI (τ + lg g)) * h.1)))) * pf Φ (RankinSelbergTheory.fin (lr g))) * q
end BumpFriedbergGlobalMeasure
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory
open CMBaseChange (IsNormOneFundamentalDomain m1 IsKirillovTestFunction)
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
namespace BumpFriedbergGlobalMeasure
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main CMBaseChange.AsaiHolomorphy
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ}
theorem fubini_measurable_family_integrand {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {n : ℕ}
    {F : Y → G K n → ℂ} {Φ : Y → AdelicRowVector K (Fin n) → ℂ} (cF : Continuous fun p : Y × G K n => F p.1 p.2)
    (cΦ : Continuous fun p : Y × AdelicRowVector K (Fin n) => Φ p.1 p.2) (s : ℂ) :
    Measurable fun p : G K n × Y => F p.2 p.1 * Φ p.2 (lr p.1) * (ad p.1 : ℂ) ^ s :=
  (((cF.comp continuous_swap).mul (cΦ.comp (continuous_snd.prodMk (lr_cont.comp continuous_fst)))).mul
    ((ad_cpow_cont _).comp continuous_fst)).measurable
theorem outer (hG : CmG) {σ : Fin (a + 1) ⊕ Fin b ≃ Fin k} (hσ : IsInterleaving σ) (χ : Hecke K) (Ψ : ArchimedeanRowVector K (Fin k) → G K k → ℂ) (β : ℝ)
    (aa : ArchimedeanRowVector K (Fin k) → SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ) (Φ : ∀ v : Pl K, (Fin (a + 1) → Fv K v) → ℂ) (s : ℂ)
    {μ : Measure (G K (a + 1))} [SFinite μ] {η : Measure (GG K b)} [SFinite η] [SFinite (μI K (Fin k))]
    (i : Integrable (fun p : G K (a + 1) × ((GG K b × ℝ) × ArchimedeanRowVector K (Fin k)) => BumpFriedbergFamily σ χ Ψ β p.2 p.1 * pureTensor₃ (pb σ (aa p.2.2)) (pf Φ) (lr p.1) *
      (ad p.1 : ℂ) ^ (s + b * β / (a + 1))) (μ.prod ((η.prod volume).prod (μI K _)))) :
    Integrable (fun p : (G K (a + 1) × GG K b) × ℝ => ExteriorSquareGlobalIntegrand σ χ (AK' Ψ fun y x => aa y x) Φ s β (p.1.1, scA (aI p.2) * p.1.2.1))
      ((μ.prod η).prod volume) ∧
    ∫ g, (∫ y : (GG K b × ℝ) × ArchimedeanRowVector K (Fin k), BumpFriedbergFamily σ χ Ψ β y g * pureTensor₃ (pb σ (aa y.2)) (pf Φ) (lr g) ∂(η.prod volume).prod (μI K _)) *
      (ad g : ℂ) ^ (s + b * β / (a + 1)) ∂μ =
    ∫ p : (G K (a + 1) × GG K b) × ℝ, ExteriorSquareGlobalIntegrand σ χ (AK' Ψ fun y x => aa y x) Φ s β (p.1.1, scA (aI p.2) * p.1.2.1) ∂(μ.prod η).prod volume := by
  have l : Measurable (lg : G K (a + 1) → ℝ) := (show Continuous (lg : G K (a + 1) → ℝ) from continuous_logNormDet).measurable
  obtain ⟨i2, e2⟩ := fubini_integrable_and_integral_prod_shear i l
    (F := fun p => ExteriorSquareGlobalIntegrand σ χ (AK' Ψ fun y x => aa y x) Φ s β (p.1.1, scA (aI p.2) * p.1.2.1)) fun g h τ => inner hG hσ χ Ψ β aa Φ s g h τ
  refine ⟨i2, ?_⟩
  rw [← e2]
  simp only [integral_mul_const]
end BumpFriedbergGlobalMeasure
open BumpFriedbergGlobalMeasure RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main CMBaseChange.AsaiHolomorphy in
set_option maxHeartbeats 400000 in
theorem glob (hE : InterleavingExists) (hM : CmM) (hG : CmG) (hD : Dec) (hU : BumpFriedbergUnfolding₂) (hN : NormOneSplittingModUnipotent) (hJ : CyclicBaseChange.A.DominatedFamilyContinuation) : Glob := by
  intro K _ _ a b k σ π χ hσ hb u hχ
  have hn := a.succ_pos
  have hk1 := k.succ_pos
  obtain ⟨z, z0, hz⟩ := id u
  obtain ⟨c1, c2, c3, c4, c5, c6, -, -, c9⟩ := hG K _ _ _ σ hσ
  obtain ⟨x, x0, hx⟩ := (c9 χ).2.2.2.2.2.2.2 hχ
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin (a + 1))
  have nc : (nd K (Fin (a + 1)) : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  refine ⟨-((z + b * x) / nd K (Fin (a + 1))), by simp [Complex.div_ofReal_re, z0, x0], fun μ μ' DN DN' hμ hμ' dN dN' Ω hΩ => ?_⟩
  obtain ⟨f, T, aa, fc, f1, fN, fS, Tg, a0, ac, as, TW, Tb⟩ := A1.kirillovKernelEqualRank_holds K (k + 1) true hk1 Ω hΩ
  refine ⟨f, ⟨fc, f1, fN, fS⟩, fun W Φ β hW hΦ => ?_⟩
  obtain ⟨w, -, w1, -, fa⟩ := (facEx K (k + 1) π true hk1 u).2.2
  obtain ⟨φ, φm, hφ, eφ⟩ := fa π u (facEx K (k + 1) π true hk1 u).2.1 W hW
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ArchimedeanRowVector K (Fin (k + 1)) → G K (k + 1) → ℂ, Ψ = fun y => lift (T 0 y) φ := ⟨_, rfl⟩
  have hk : KirillovKernel.KirillovKernelFamily Ψ (fun y x => aa y x) := hΨ ▸
    { joint := (TW 0 φ hφ).1
      sc := fun y => (Tg 0 y).sc φ hφ
      lev := let ⟨U, hU, h⟩ := hφ.lev; ⟨U, hU, fun y => LocalIntegrandEulerProduct.fix_lift h⟩
      sem := fun k M => by
        obtain ⟨k', N, C, h⟩ := Tb k M
        obtain ⟨B, hB⟩ := hφ.bd k'
        refine ⟨C * (1 + |(0 : ℝ)|) ^ N * B, fun y => ?_⟩
        have := h 0 y φ B hφ hB
        rwa [show C * (1 + |(0 : ℝ)|) ^ N * (1 + ‖y‖) ^ (-(M : ℝ)) * B = C * (1 + |(0 : ℝ)|) ^ N * B * (1 + ‖y‖) ^ (-(M : ℝ)) by ring] at this
      ja := ac
      ab := EqualRankIntegral.ab_of as }
  have Ψm : ∀ y, Ψ y ∈ π.1 := fun y => hΨ ▸ (Tg 0 y).mem π u φ φm hφ
  have wA : ∀ h r, PartialWhittakerCoefficient (χK K) 1 (AK' Ψ fun y x => aa y x) (h, r) = f h * PartialWhittakerCoefficient (χK K) 1 φ (1, r) := fun h r => by
    have := (TW 0 φ hφ).2 h r
    have e : AK' Ψ (fun y x => aa y x) = fun g => ∫ y, lift (T 0 y) φ g * aa y (inf (lr g)) ∂μI K (Fin (k + 1)) := hΨ ▸ rfl
    rw [e]
    simpa [χb] using this
  obtain ⟨DP, dP⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds K (a + 1) μ hμ).1 a
  let μ₁ : Measure (G1 K (Fin (a + 1))) := Measure.haar
  have h₁ : μ₁.IsHaarMeasure := inferInstance
  obtain ⟨D₁, d₁⟩ := exists_fundamentalDomain_one (a + 1) μ₁
  have d₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin (a + 1))) D₁ μ₁ := RankinSelbergTheory.AdelicCharacters.Γtop (K := K) (n := a + 1) ▸ d₁
  let μ₂ : Measure (G1 K (Fin b)) := Measure.haar
  have h₂ : μ₂.IsHaarMeasure := inferInstance
  obtain ⟨D₂, d₂⟩ := exists_fundamentalDomain_one b μ₂
  have fin : μ₂ D₂ < ⊤ := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K b μ₂ D₂ h₂ (RankinSelbergTheory.AdelicCharacters.Γtop (K := K) (n := b) ▸ d₂)).1
  have : IsFiniteMeasure (μ₂.restrict D₂) := ⟨by simpa using fin⟩
  have := sfG μ hμ; have := sc1 (K := K) (n := b)
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have sb := (isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  have : SigmaFinite (μI K (Fin (k + 1))) := by unfold μI; infer_instance
  obtain ⟨Lt, Lt0, bd⟩ := bumpFriedbergFamily_bounds hD hσ hb hχ hk β as hΦ (μ₂.restrict D₂)
  have cF := continuous_bumpFriedbergFamily hG hσ hb χ hk β
  have cΦ := Φ_cont (Z := GG K b × ℝ) σ ac hΦ
  obtain ⟨I, dI, eI, -⟩ := hJ K (a + 1) μ DP μ₁ D₁ ((GG K b × ℝ) × ArchimedeanRowVector K (Fin (k + 1))) (((μ₂.restrict D₂).prod volume).prod (μI K _))
    (BumpFriedbergFamily σ χ Ψ β) (fun y => pureTensor₃ (pb σ (aa y.2)) (pf Φ)) (z + b * x) Lt hn hμ dP h₁ d₁ Lt0 (by simp [z0, x0]) cF cΦ
    (fun y γ g => by
      have e : AdelicBlockEmbedding σ (rationalToAdelicGL₄ K _ γ * g) (sp y.1 g) = rationalToAdelicGL₄ K _ (BlockEmbedding σ γ 1) * AdelicBlockEmbedding σ g (sp y.1 g) := by rw [← c4, map_one, ← c2, one_mul]
      simp only [BumpFriedbergFamily, sp_ratG_mul, e, (hk.sc _).inv])
    (fun y τ g => by
      have e : cD χ (scA (aI τ) : G K b) = Complex.exp (b * (x * τ)) := by
        rw [cD, adelicDet_adelicScalar, map_pow, Units.val_pow_eq_pow_val, hx, Fintype.card_fin, Complex.exp_nat_mul]
      simp only [BumpFriedbergFamily, sp_scA_mul, c2, c5, hz _ (Ψm _), (c9 χ).2.1 (scA (aI τ)), e]
      rw [show (z + b * x) * τ = z * τ + b * (x * τ) by ring, Complex.exp_add]; ring)
    (fun y => ⟨sb_of_schwartzBruhat_tensor _ sb, by
      have e : inf (0 : AdelicRowVector K (Fin (a + 1))) = 0 := rfl
      simp only [pureTensor₃, e, schwartz_block_pullback_apply, map_zero, a0, zero_mul]⟩) bd
  obtain ⟨c, hc⟩ := bumpFriedberg_unfolding_identity hM hG hU hN hσ hb hχ hμ hμ' h₂ dP dN d₂ dN' hΦ hk.A_cont (hk.A_P hk1)
    (fun γ g e => by simp only [AK', e, (hk.sc _).inv]) hk.rest
  refine ⟨fun s => c / nd K (Fin (a + 1)) * I (s + b * β / (a + 1)), (dI.comp (differentiable_id.add_const _)).const_mul _,
    fun s hs hi => ?_⟩
  have hs' : 1 < (s + b * β / (a + 1)).re := by
    have : (b * β / (a + 1) : ℂ) = ((b * β / (a + 1) : ℝ) : ℂ) := by push_cast; rfl
    rwa [this, Complex.add_re, Complex.ofReal_re]
  rw [eB hG hσ hn χ hW.2 hΦ w1 eφ wA] at hi ⊢
  have m0 := fubini_measurable_family_integrand (F := BumpFriedbergFamily σ χ Ψ β) (Φ := fun y => pureTensor₃ (pb σ (aa y.2)) (pf Φ)) cF cΦ (s + b * β / (a + 1))
  have i := fubini_integrable_family_integrand (F := BumpFriedbergFamily σ χ Ψ β) (Φ := fun y => pureTensor₃ (pb σ (aa y.2)) (pf Φ)) (ν := ((μ₂.restrict D₂).prod volume).prod (μI K _))
    hn hμ dP Lt0 hs' m0 bd
  obtain ⟨i2, e2⟩ := outer hG hσ χ Ψ β aa Φ s i
  beta_reduce
  rw [(eI _ hs').2, hc s β i2 hi, e2]
  field_simp
  ring
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.FormModelCorrespondence
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
variable {n : ℕ} {ι : Type}
theorem hp_one (u : ι → ℂ) (hs : Summable fun v => ‖u v‖) (h1 : ∀ v, ‖u v‖ < 1) :
    ∃ e : ℂ, e ≠ 0 ∧ HasProd (fun v => (1 - u v)⁻¹) e := by
  have s : Summable fun v => Complex.log (1 + (-u v)) :=
    Complex.summable_log_one_add_of_summable (hs.of_norm.neg)
  have h := s.neg.hasSum.cexp
  refine ⟨Complex.exp (∑' b, -Complex.log (1 + -u b)), Complex.exp_ne_zero _, ?_⟩
  convert h using 2 with v
  have w : (1 : ℂ) + -u v ≠ 0 := fun c => by
    have : u v = 1 := by linear_combination -c
    have := h1 v
    simp_all
  simp only [Function.comp_apply, Complex.exp_neg, Complex.exp_log w, sub_eq_add_neg]
theorem hp_fin {J : Type} (I : Finset J) (F : J → ι → ℂ) (h : ∀ p ∈ I, ∃ e : ℂ, e ≠ 0 ∧ HasProd (F p) e) :
    ∃ e : ℂ, e ≠ 0 ∧ HasProd (fun v => ∏ p ∈ I, F p v) e := by
  have : ∀ p, ∃ e : ℂ, p ∈ I → e ≠ 0 ∧ HasProd (F p) e := fun p => by
    by_cases c : p ∈ I
    · obtain ⟨e, a, b⟩ := h p c
      exact ⟨e, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun d => (c d).elim⟩
  choose e he using this
  exact ⟨∏ p ∈ I, e p, Finset.prod_ne_zero_iff.2 fun p c => (he p c).1, hasProd_prod fun p c => (he p c).2⟩
theorem inverseEulerFactor_exteriorSquareProducts (α : Fin n → ℂ) (z : ℂ) : inverseEulerFactor (exteriorSquareProducts (ms α)) z = BumpFriedbergIntegral.lam α z := by
  have := pairs_prod α fun a => 1 - a * z
  simpa [inverseEulerFactor, exteriorSquareProducts, Multiset.map_map, BumpFriedbergIntegral.lam, Function.comp_def] using this
theorem inverseEulerFactor_symmetricSquareProducts (α : Fin n → ℂ) (z : ℂ) : inverseEulerFactor (sym2 (ms α)) z = (∏ i, (1 - α i ^ 2 * z)) * BumpFriedbergIntegral.lam α z := by
  rw [← inverseEulerFactor_exteriorSquareProducts, sym2, inverseEulerFactor, Multiset.map_add, Multiset.prod_add]
  congr 1
  simp only [ms, Multiset.map_map, Function.comp_def]
  rfl
theorem prod_symm (f : Fin n → Fin n → ℂ) (h : ∀ i j, f i j = f j i) :
    ∏ i, ∏ j, f i j = (∏ i, f i i) * (∏ i, ∏ j ∈ Finset.Ioi i, f i j) * ∏ i, ∏ j ∈ Finset.Ioi i, f i j := by
  have e : ∀ i, ∏ j, f i j = (∏ j ∈ Finset.Iio i, f i j) * f i i * ∏ j ∈ Finset.Ioi i, f i j := fun i => by
    have : (Finset.univ : Finset (Fin n)) = Finset.Iio i ∪ {i} ∪ Finset.Ioi i := by ext j; simp; exact le_or_gt j i
    rw [this, Finset.prod_union, Finset.prod_union] <;> simp [Finset.disjoint_left]
    · intro a h1 h2; exact absurd h1 (by omega)
  have c : ∏ i, ∏ j ∈ Finset.Iio i, f i j = ∏ i, ∏ j ∈ Finset.Ioi i, f i j := by
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j => Finset.Ioi j) (by simp)]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => h _ _
  simp only [e, Finset.prod_mul_distrib, c]
  ring
theorem eul_eq (α : Fin n → ℂ) (z : ℂ) : (∏ i, ∏ j, (1 - α i * α j * z)) = inverseEulerFactor (sym2 (ms α)) z * BumpFriedbergIntegral.lam α z := by
  rw [prod_symm _ fun i j => by ring, inverseEulerFactor_symmetricSquareProducts, BumpFriedbergIntegral.lam]
  simp only [pow_two]
theorem eul_tw (α β : Fin n → ℂ) (c x : ℂ) (h : ms β = (ms α).map (c * ·)) :
    eul α β x = ∏ i, ∏ j, (1 - α i * α j * (c * x)) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : ∀ γ : Fin n → ℂ, ∀ g : ℂ → ℂ, ∏ j, g (γ j) = ((ms γ).map g).prod := fun γ g => by
    simp only [ms, Multiset.map_map, Function.comp_def]; rfl
  rw [e β fun b => 1 - α i * b * x, h, Multiset.map_map, e α fun a => 1 - α i * a * (c * x)]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by simp only [Function.comp_apply]; ring
theorem bd {a b z : ℂ} {q : ℝ} {s : ℂ} (hq : 2 ≤ q) (ha : ‖a‖ ^ 2 < q) (hb : ‖b‖ ^ 2 < q) {c : ℂ} (hc : ‖c‖ = 1)
    (h3 : 3 < s.re) (hz : z = c * (q : ℂ) ^ (-s)) : ‖a * b * z‖ ≤ q ^ (-2 : ℝ) := by
  have q0 : 0 < q := by linarith
  have n1 : ‖z‖ ≤ q ^ (-3 : ℝ) := by
    rw [hz, norm_mul, hc, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [Complex.neg_re]; linarith)
  have n2 : ‖a‖ * ‖b‖ ≤ q := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have e : q ^ (-2 : ℝ) = q * q ^ (-3 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one q]
    rw [← Real.rpow_add q0]; norm_num
  rw [norm_mul, norm_mul, e]
  exact mul_le_mul n2 n1 (norm_nonneg _) q0.le
theorem q2_lt {q : ℝ} (hq : 2 ≤ q) : q ^ (-2 : ℝ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
theorem hasProd_exteriorSquare_and_square_euler (α : ι → Fin n → ℂ) (c : ι → ℂ) (q : ι → ℝ) (hq : ∀ v, 2 ≤ q v) (hc : ∀ v, ‖c v‖ = 1)
    (hα : ∀ v i, ‖α v i‖ ^ 2 < q v) (hs : Summable fun v => q v ^ (-2 : ℝ)) (s : ℂ) (h3 : 3 < s.re) :
    ∃ e₁ e₂ : ℂ, e₁ ≠ 0 ∧ HasProd (fun v => (BumpFriedbergIntegral.lam (α v) (c v * (q v : ℂ) ^ (-s)))⁻¹) e₁ ∧
      HasProd (fun v => (∏ i, (1 - α v i ^ 2 * (c v * (q v : ℂ) ^ (-s))))⁻¹) e₂ := by
  have one : ∀ i j, ∃ e : ℂ, e ≠ 0 ∧ HasProd (fun v => (1 - α v i * α v j * (c v * (q v : ℂ) ^ (-s)))⁻¹) e := fun i j => by
    have b := fun v => bd (hq v) (hα v i) (hα v j) (hc v) h3 rfl
    exact hp_one _ (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b hs) fun v => (b v).trans_lt (q2_lt (hq v))
  obtain ⟨e₁, h1, h2⟩ := hp_fin Finset.univ (fun i v => ∏ j ∈ Finset.Ioi i, (1 - α v i * α v j * (c v * (q v : ℂ) ^ (-s)))⁻¹)
    fun i _ => hp_fin _ _ fun j _ => one i j
  obtain ⟨e₂, -, h3⟩ := hp_fin Finset.univ (fun i v => (1 - α v i * α v i * (c v * (q v : ℂ) ^ (-s)))⁻¹) fun i _ => one i i
  refine ⟨e₁, e₂, h1, ?_, ?_⟩
  · convert h2 using 2 with v
    simp only [BumpFriedbergIntegral.lam, ← Finset.prod_inv_distrib]
  · convert h3 using 2 with v
    simp only [← Finset.prod_inv_distrib, pow_two]
end CyclicBaseChange.FormModelCorrespondence
end
end
