import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb ψb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsAdelicUnipotentInvariant)
open DedekindConjecture (tf RightConvolution₄ IsHaarFundamentalDomainSetting)
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂)
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def FoldedKernelIntegrand (b : Bool) (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) (k₁ k₂ : G K n → G K n → ℂ) (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ) (p : G K n × G K n) : ℂ :=
  wt C κ p.1 p.2 * WW b k₁ p.1 p.2 * WW (!b) k₂ p.1 p.2 * Φ₁ (lr p.1) * Φ₂ (lr p.2)
def ExK (k : G K n → G K n → ℂ) : Prop := ∃ (ι : Type) (φ ψ : ι → G K n → ℂ), IsKernelExpansion k φ ψ
def HasSmoothVectorExpansion (μ : Measure (G K n)) (σ : Cusp K (Fin n)) (k : G K n → G K n → ℂ) : Prop :=
  ∃ (ι : Type) (φ ψ : ι → G K n → ℂ), IsKernelExpansion k φ ψ ∧ ∀ i, IsSmoothedVector μ σ (φ i) ∧ IsSmoothedVector μ σ (ψ i)
def IsTestFunctionAway (v : Pl K) (A : GF K n → ℂ) : Prop := (∀ x g, A (g * (finitePlaceEmbeddingGL v x).2) = A g ∧ A ((finitePlaceEmbeddingGL v x).2 * g) = A g) ∧
  ∀ φ : GLv (Fin n) v → ℂ, IsLocallyConstantCompactSupport₂ φ → IsLocallyConstantCompactSupport₂ fun g => φ (cp v g) * A g
def IsFiniteSumWhittakerProducts {v : Pl K} (b : Bool) (ρ : Rp (GLv (Fin n) v)) (P : GLv (Fin n) v → GLv (Fin n) v → ℂ) : Prop :=
  ∃ (m : ℕ) (W W' : Fin m → GLv (Fin n) v → ℂ), (∀ c, W c ∈ Wh ρ (ψb b v) ∧ W' c ∈ Wh ρ (ψb b v)) ∧ ∀ x y, P x y = ∑ c, W c x * W' c y
def TranslatedFunctional₂ {v : Pl K} (B : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ) (φ : GLv (Fin n) v → ℂ) (x y : GLv (Fin n) v) : ℂ := B fun g => φ (x⁻¹ * g * inverseTransposeLocal y)
def LongWeylInvTranspose (g : G K n) : G K n := rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K) * iT g
def LocalLongWeylInvTranspose {v : Pl K} (g : GLv (Fin n) v) : GLv (Fin n) v := SymplecticTransfer.Jn n _ * inverseTransposeLocal g
def lev {v : Pl K} (p : GLv (Fin n) v × GLv (Fin n) v) : ℝ := ‖p.1.val.det‖ * ‖p.2.val.det‖
def cc {v : Pl K} (C : UnitaryIdeleCharacterPair K) (p : GLv (Fin n) v × GLv (Fin n) v) : ℂ :=
  C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det p.1)) * C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det p.2))
end defs
def FoldingCharacterChange : Prop := AllK fun K _ _ n => ∀ (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K n)) D κ (k₁ k₂ : G K n → G K n → ℂ) Φ₁ Φ₂ (b : Bool),
  μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D → Kap κ → ExK k₁ → ExK k₂ → Rap Φ₁ → Rap Φ₂ →
  Continuous (FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂) ∧ (∀ y, IsAdelicUnipotentInvariant fun z => FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂ (z, y)) ∧ (∀ z, IsAdelicUnipotentInvariant fun y => FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂ (z, y)) ∧
  Integrable (FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂) ((μ.restrict D).prod (μ.restrict D)) ∧
  ∫ p, TwoKernelTerm C κ k₁ k₂ Φ₁ Φ₂ p.1 p.2 ∂(μ.restrict D).prod (μ.restrict D) = ∫ p, FoldedKernelIntegrand b C κ k₁ k₂ Φ₁ Φ₂ p ∂(μ.restrict D).prod (μ.restrict D)
def LocalIntegrationFirst₂ : Prop := AllK fun K _ _ n => ∀ (μ : Measure (G K n)) D (v : Pl K) (F : G K n × G K n → ℂ), μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D →
  Continuous F → (∀ y, IsAdelicUnipotentInvariant fun z => F (z, y)) → (∀ z, IsAdelicUnipotentInvariant fun y => F (z, y)) → Integrable F ((μ.restrict D).prod (μ.restrict D)) →
  (∀ z y : G K n, cp v z.2 = 1 → cp v y.2 = 1 → ∫ p, F (z * finitePlaceEmbeddingGL v p.1, y * finitePlaceEmbeddingGL v p.2) ∂(mN n v).prod (mN n v) = 0) →
  ∫ p, F p ∂(μ.restrict D).prod (μ.restrict D) = 0
def KernelLocalLinearity : Prop := AllK fun K _ _ n => ∀ (c : ℝ) (μ : Measure (G K n)) D (ν : Measure (ArchimedeanGL₃ K n)) (υ α β : ArchimedeanGL₃ K n → ℂ) (A : GF K n → ℂ)
  (v w : Pl K) (t : SimpleTraceFormula.SimpleSupercuspidalType w n) (σ : Cusp K (Fin n)), IsHaarFundamentalDomainSetting c μ D → ν.IsHaarMeasure → SmI υ → SmI α → SmI β → w ≠ v → IsTestFunctionAway v A →
  (∀ j ∈ t.J, ∀ g, A (g * (finitePlaceEmbeddingGL w j).2) = conj (t.χ j) * A g) → Cen σ.1 0 → σ.Unitary →
  ∃ 𝒦 : (GLv (Fin n) v → ℂ) → G K n → G K n → ℂ, (∀ φ, IsLocallyConstantCompactSupport₂ φ → HasSmoothVectorExpansion μ σ (𝒦 φ) ∧
    (∀ k, IsKernelOn μ D σ (tf (hI ν υ α β) fun g => φ (cp v g) * A g) k → k = 𝒦 φ) ∧
    ∀ x t z y, 𝒦 (fun g => φ (x⁻¹ * g * t)) z y = 𝒦 φ (z * finitePlaceEmbeddingGL v x) (y * finitePlaceEmbeddingGL v t)) ∧
    ∀ b z y, ∃ B : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ, ∀ φ, IsLocallyConstantCompactSupport₂ φ → B φ = WW b (𝒦 φ) z y
def KernelFiniteRank : Prop := AllK fun K _ _ n => ∀ (μ : Measure (G K n)) (σ : Cusp K (Fin n)) k (v : Pl K) b (z y : G K n), μ.IsHaarMeasure →
  Cen σ.1 0 → σ.Unitary → HasSmoothVectorExpansion μ σ k → IsFiniteSumWhittakerProducts b (σ.loc v) fun x y' => WW b k (z * finitePlaceEmbeddingGL v x) (y * finitePlaceEmbeddingGL v y')
def TransposedKernelDuality : Prop := AllK fun K _ _ n => ∀ k : G K n → G K n → ℂ, ExK k → ExK (swapKernel₂ k) ∧ ∀ b z y, WW (!b) (swapKernel₂ k) z y = WW b k (LongWeylInvTranspose y) (LongWeylInvTranspose z)
def LocalPairVanishing : Prop := AllK fun K _ _ n => ∀ (C : UnitaryIdeleCharacterPair K) (v : Pl K) (ρ ρ' : Rp (GLv (Fin n) v)) (z₁ z₂ : ℂ) (m : ℕ)
  (p : Fin m → Fin 2 → GLv (Fin n) v → ℂ) (q : Fin m → Fin 2 → (Fin n → Fv K v) → ℂ) (F : YL v n → ℂ) (B₁ B₂ : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ),
  ρ.Good → ρ'.Good → (∀ b, Generic ρ (ψb b v) ∧ Generic ρ' (ψb b v)) → ¬ IsMonomialGammaProduct ρ ρ' z₁ z₂ →
  (∀ x : (Fv K v)ˣ, (C.χ₁ (localIdeleEmbedding₂ v x) : ℂ) = (‖x.val‖ : ℂ) ^ z₁ ∧ (C.χ₂ (localIdeleEmbedding₂ v x) : ℂ) = (‖x.val‖ : ℂ) ^ z₂) →
  (∀ a i, IsLocallyConstantCompactSupport₂ (p a i) ∧ q a i ∈ SymplecticTransfer.SchwartzBruhatSpace n v) → (∀ x, F x = ∑ a, p a 0 x.1 * p a 1 x.2.1 * q a 0 x.2.2.1 * q a 1 x.2.2.2) →
  Mono C F → Mono C.dual (Fdv F) → (∀ φ, IsLocallyConstantCompactSupport₂ φ → IsFiniteSumWhittakerProducts true ρ (TranslatedFunctional₂ B₁ φ) ∧ IsFiniteSumWhittakerProducts false ρ' (TranslatedFunctional₂ B₂ φ)) → ∀ g : ℝ → ℂ,
  ∫ x, g (lev x) * cc C x * ∑ a, TranslatedFunctional₂ B₁ (p a 0) x.1 x.2 * TranslatedFunctional₂ B₂ (p a 1) x.1 x.2 * q a 0 (SymplecticTransfer.eA n _ ᵥ* x.1.val) * q a 1 (SymplecticTransfer.eA n _ ᵥ* x.2.val)
    ∂(mN n v).prod (mN n v) = 0 ∧
  ∫ x, g (lev x) * cc C.dual x * ∑ a, TranslatedFunctional₂ B₁ (p a 0) (LocalLongWeylInvTranspose x.2) (LocalLongWeylInvTranspose x.1) * TranslatedFunctional₂ B₂ (p a 1) (LocalLongWeylInvTranspose x.2) (LocalLongWeylInvTranspose x.1) *
    hat (psi v) (q a 1) (SymplecticTransfer.eA n _ ᵥ* x.1.val) * hat (psi v) (q a 0) (SymplecticTransfer.eA n _ ᵥ* x.2.val) ∂(mN n v).prod (mN n v) = 0
def LocalFactorFourier : Prop := AllK fun K _ _ n => ∀ (P : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ) (v : Pl K) (z : G K n),
  AdmΦ Φ → cp v z.2 = 1 → ∃ r r' : ℂ, ∀ q ∈ SymplecticTransfer.SchwartzBruhatSpace n v, ∀ x : GLv (Fin n) v,
    RankinSelbergTheory.pureTensor₃ P (RankinSelbergTheory.EqualRankIntegral.PhF (Function.update Φ v q)) (lr (z * finitePlaceEmbeddingGL v x)) = r * q (SymplecticTransfer.eA n _ ᵥ* x.val) ∧
    FT (RankinSelbergTheory.pureTensor₃ P (RankinSelbergTheory.EqualRankIntegral.PhF (Function.update Φ v q))) (lr (z * finitePlaceEmbeddingGL v x)) = r' * hat (psi v) q (SymplecticTransfer.eA n _ ᵥ* x.val)
def TestFunctionAwayFromPlace : Prop := AllK fun K _ _ n => ∀ (T : Top K n) (d : HomogeneousDecomposition T) (a : d.I) (v : T.S') (i : Fin 2), ∃ A : GF K n → ℂ, IsTestFunctionAway v.1 A ∧
  (∀ j, d.A (Function.update a v j) i = fun g => d.p v.1 j i (cp v.1 g) * A g) ∧
  (i = 0 → v.1 ≠ T.v₂ → ∀ j ∈ T.t₂.J, ∀ g, A (g * (finitePlaceEmbeddingGL T.v₂ j).2) = conj (T.t₂.χ j) * A g) ∧
  (i = 1 → v.1 ≠ T.v₃ → ∀ j ∈ T.t₃.J, ∀ g, A (g * (finitePlaceEmbeddingGL T.v₃ j).2) = conj (T.t₃.χ j) * A g)
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.LocalVanishingLemmas
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN lR ev_lR quotientIntegral_eq_integral₂)
open SymplecticTransfer.E2 (nd normDetPow_add normDetPow_ne_zero fSmooth_nd)
open AutomorphicRepresentationsGL (intN)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
def dn (g : GLv (Fin n) v) : ℝ := ‖g.val.det‖
theorem dn_pos (g : GLv (Fin n) v) : 0 < dn g := norm_pos_iff.2 g.det_ne_zero
theorem detNormPow_eq_cpow (s : ℂ) (g : GLv (Fin n) v) : nd s g = (dn g : ℂ) ^ s := rfl
theorem dn_lc : IsLocallyConstant (dn : GLv (Fin n) v → ℝ) := by
  have h : IsLocallyConstant (nd 1 : GLv (Fin n) v → ℂ) := (fSmooth_nd 1).isLocallyConstant
  have e : (dn : GLv (Fin n) v → ℝ) = Complex.re ∘ (nd 1 : GLv (Fin n) v → ℂ) := by
    funext g; simp [detNormPow_eq_cpow]
  rw [e]; exact h.comp _
theorem dn_meas : Measurable (dn : GLv (Fin n) v → ℝ) := dn_lc.continuous.measurable
theorem cont_if (P : ℝ → Prop) {g : GLv (Fin n) v → ℂ} (hg : Continuous g) :
    Continuous fun y => if P (dn y) then g y else 0 := by
  have h : IsLocallyConstant fun y : GLv (Fin n) v => if P (dn y) then (1 : ℂ) else 0 :=
    dn_lc.comp fun t => if P t then (1 : ℂ) else 0
  refine (h.continuous.mul hg).congr fun y => ?_
  by_cases e : P (dn y) <;> simp [e]
def HasConvergentZetaIntegral (f : GLv (Fin n) v → ℂ) : Prop := Continuous f ∧ ∀ᶠ s in lR, Integrable (fun g => f g * nd s g) (mN n v)
theorem cpow_neg_mul_mul_cpow_cancel {c : ℂ} (h : c ≠ 0) (s g : ℂ) : c ^ (-s) * (g * c ^ s) = g := by
  rw [mul_left_comm, ← Complex.cpow_add _ _ h, neg_add_cancel, Complex.cpow_zero, mul_one]
theorem integrable_restrict_detNorm_level {f : GLv (Fin n) v → ℂ} (hf : HasConvergentZetaIntegral f) (a r : ℝ) (ha : 0 < a) :
    Integrable (fun y => if a * dn y = r then f y else 0) (mN n v) := by
  obtain ⟨s, hs⟩ := hf.2.exists
  have m : MeasurableSet {y : GLv (Fin n) v | a * dn y = r} :=
    (measurable_const.mul dn_meas) (measurableSet_singleton r)
  refine ((hs.const_mul (((r / a : ℝ) : ℂ) ^ (-s))).indicator m).congr (Eventually.of_forall fun y => ?_)
  by_cases e : a * dn y = r
  · have e' : dn y = r / a := by rw [← e]; field_simp
    have : ((r / a : ℝ) : ℂ) ≠ 0 := by
      rw [← e']; exact_mod_cast (dn_pos y).ne'
    rw [Set.indicator_of_mem (by exact e)]
    show _ = if a * dn y = r then f y else 0
    rw [if_pos e]
    simp only [detNormPow_eq_cpow, e']
    exact cpow_neg_mul_mul_cpow_cancel this s _
  · simp [Set.indicator, e]
abbrev lv (p : GLv (Fin n) v × GLv (Fin n) v) : ℝ := dn p.1 * dn p.2
theorem pairDetNorm_pos (p : GLv (Fin n) v × GLv (Fin n) v) : 0 < lv p := mul_pos (dn_pos _) (dn_pos _)
theorem measurable_lv : Measurable (lv : GLv (Fin n) v × GLv (Fin n) v → ℝ) :=
  (dn_meas.comp measurable_fst).mul (dn_meas.comp measurable_snd)
theorem lv_cpow_eq_nd_mul_nd (s : ℂ) (p : GLv (Fin n) v × GLv (Fin n) v) : ((lv p : ℝ) : ℂ) ^ s = nd s p.1 * nd s p.2 := by
  rw [detNormPow_eq_cpow, detNormPow_eq_cpow, lv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (dn_pos _).le (dn_pos _).le]
theorem integrable_prod_restrict_pairDetNorm_level {f f' : GLv (Fin n) v → ℂ} (hf : HasConvergentZetaIntegral f) (hf' : HasConvergentZetaIntegral f') (r : ℝ) :
    Integrable (fun p : GLv (Fin n) v × GLv (Fin n) v => if lv p = r then f p.1 * f' p.2 else 0)
      ((mN n v).prod (mN n v)) := by
  obtain ⟨s, hs, hs'⟩ := (hf.2.and hf'.2).exists
  have m : MeasurableSet {p : GLv (Fin n) v × GLv (Fin n) v | lv p = r} := measurable_lv (measurableSet_singleton r)
  refine (((hs.mul_prod hs').const_mul ((r : ℂ) ^ (-s))).indicator m).congr (Eventually.of_forall fun p => ?_)
  by_cases e : lv p = r
  · have : (r : ℂ) ≠ 0 := by rw [← e]; exact_mod_cast (pairDetNorm_pos p).ne'
    simp only [Set.indicator, Set.mem_ofPred_eq, e, if_true]
    have h := cpow_neg_mul_mul_cpow_cancel this s (f p.1 * f' p.2)
    have l : (r : ℂ) ^ s = nd s p.1 * nd s p.2 := by rw [← e, lv_cpow_eq_nd_mul_nd]
    rw [l] at h
    exact Eq.trans (by ring) h
  · simp [Set.indicator, e]
variable {ι : Type} [Fintype ι] {f f' : ι → GLv (Fin n) v → ℂ}
def SumOfTensors (f f' : ι → GLv (Fin n) v → ℂ) (p : GLv (Fin n) v × GLv (Fin n) v) : ℂ := ∑ i, f i p.1 * f' i p.2
def LevelPartOfTensorSum (f f' : ι → GLv (Fin n) v → ℂ) (r : ℝ) (p : GLv (Fin n) v × GLv (Fin n) v) : ℂ :=
  if lv p = r then SumOfTensors f f' p else 0
theorem Lv_eq_sum_ite (r : ℝ) (p) : LevelPartOfTensorSum f f' r p = ∑ i, if lv p = r then f i p.1 * f' i p.2 else 0 := by
  unfold LevelPartOfTensorSum SumOfTensors; split_ifs <;> simp
theorem integrable_Lv (hf : ∀ i, HasConvergentZetaIntegral (f i)) (hf' : ∀ i, HasConvergentZetaIntegral (f' i)) (r : ℝ) :
    Integrable (LevelPartOfTensorSum f f' r) ((mN n v).prod (mN n v)) := by
  have := integrable_finsetSum Finset.univ fun i _ => integrable_prod_restrict_pairDetNorm_level (hf i) (hf' i) r
  exact this.congr (Eventually.of_forall fun p => by simp only [Finset.sum_apply, Lv_eq_sum_ite])
def DetLevelIntegral (f' : GLv (Fin n) v → ℂ) (r u : ℝ) : ℂ := ∫ y, if u * dn y = r then f' y else 0 ∂mN n v
theorem in_eq (x : GLv (Fin n) v) (r : ℝ) (y) :
    LevelPartOfTensorSum f f' r (x, y) = ∑ i, f i x * if dn x * dn y = r then f' i y else 0 := by
  rw [Lv_eq_sum_ite]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [lv]; split_ifs <;> simp
theorem dbl (hf : ∀ i, HasConvergentZetaIntegral (f i)) (hf' : ∀ i, HasConvergentZetaIntegral (f' i)) (r : ℝ) :
    intN (fun x => intN fun y => if dn x * dn y = r then ∑ i, f i x * f' i y else 0) =
      ∫ p, LevelPartOfTensorSum f f' r p ∂(mN n v).prod (mN n v) := by
  have hI := integrable_Lv hf hf' r
  have ii : ∀ x i, Integrable (fun y => f i x * if dn x * dn y = r then f' i y else 0) (mN n v) :=
    fun x i => (integrable_restrict_detNorm_level (hf' i) _ r (dn_pos x)).const_mul _
  have inner : ∀ x, intN (fun y => if dn x * dn y = r then ∑ i, f i x * f' i y else 0) =
      ∫ y, LevelPartOfTensorSum f f' r (x, y) ∂mN n v := fun x => by
    have e : (fun y => if dn x * dn y = r then ∑ i, f i x * f' i y else 0) = fun y => LevelPartOfTensorSum f f' r (x, y) := rfl
    rw [e]
    refine quotientIntegral_eq_integral₂ ?_ ?_
    · simp only [in_eq]; exact integrable_finsetSum _ fun i _ => ii x i
    · exact cont_if (fun u => dn x * u = r) (g := fun y => SumOfTensors f f' (x, y)) (continuous_finsetSum _ fun i _ => (continuous_const.mul (hf' i).1 : Continuous fun y => f i x * f' i y))
  have out : ∀ x, ∫ y, LevelPartOfTensorSum f f' r (x, y) ∂mN n v = ∑ i, f i x * DetLevelIntegral (f' i) r (dn x) := fun x => by
    simp only [in_eq]
    rw [integral_finsetSum _ fun i _ => ii x i]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  simp_rw [inner]
  rw [integral_prod _ hI]
  refine quotientIntegral_eq_integral₂ hI.integral_prod_left ?_
  simp only [out]
  exact continuous_finsetSum _ fun i _ => (hf i).1.mul (dn_lc.comp (DetLevelIntegral (f' i) r)).continuous
theorem exists_pairDetNorm_eq_zpow (p : GLv (Fin n) v × GLv (Fin n) v) : ∃ k : ℤ, lv p = SymplecticTransfer.qv v ^ k := by
  obtain ⟨a, ha⟩ := SymplecticTransfer.exists_norm_zpow (v := v) p.1.det_ne_zero
  obtain ⟨b, hb⟩ := SymplecticTransfer.exists_norm_zpow (v := v) p.2.det_ne_zero
  exact ⟨a + b, by rw [zpow_add₀ (SymplecticTransfer.residueCard_pos₃ v).ne']; exact congrArg₂ (· * ·) ha hb⟩
theorem part (G : ℝ → ℂ) (hI : Integrable (fun p => G (lv p) * SumOfTensors f f' p) ((mN n v).prod (mN n v))) :
    ∫ p, G (lv p) * SumOfTensors f f' p ∂(mN n v).prod (mN n v) =
      ∑' k : ℤ, G (SymplecticTransfer.qv v ^ k) * ∫ p, LevelPartOfTensorSum f f' (SymplecticTransfer.qv v ^ k) p ∂(mN n v).prod (mN n v) := by
  let S : ℤ → Set (GLv (Fin n) v × GLv (Fin n) v) := fun k => {p | lv p = SymplecticTransfer.qv v ^ k}
  have hm : ∀ k, MeasurableSet (S k) := fun k => measurable_lv (measurableSet_singleton _)
  have inj : Function.Injective fun k : ℤ => SymplecticTransfer.qv v ^ k := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne'
  have hd : Pairwise (Function.onFun Disjoint S) := fun a b h => Set.disjoint_left.2 fun p (h1 : lv p = _) (h2 : lv p = _) =>
    h (inj (h1.symm.trans h2))
  have hu : ⋃ k, S k = Set.univ := Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 (exists_pairDetNorm_eq_zpow p)
  have := integral_iUnion (μ := (mN n v).prod (mN n v)) (f := fun p => G (lv p) * SumOfTensors f f' p) hm hd (by rw [hu]; exact hI.integrableOn)
  rw [hu, setIntegral_univ] at this
  rw [this]
  refine tsum_congr fun k => ?_
  rw [← integral_indicator (hm k), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases e : lv p = SymplecticTransfer.qv v ^ k
  · rw [Set.indicator_of_mem (show p ∈ S k from e)]
    simp only [LevelPartOfTensorSum, if_pos e]
    rw [e]
  · simp only [Set.indicator_of_notMem (show p ∉ S k from e), LevelPartOfTensorSum, if_neg e, mul_zero]
theorem level (hf : ∀ i, HasConvergentZetaIntegral (f i)) (hf' : ∀ i, HasConvergentZetaIntegral (f' i)) {r₀ : ℝ}
    (hM : ∀ r ≠ r₀, intN (fun x => intN fun y => if dn x * dn y = r then ∑ i, f i x * f' i y else 0) = 0) :
    ∃ c : ℂ, (c = 0 ∨ 0 < r₀) ∧
      (∀ G : ℝ → ℂ, Integrable (fun p => G (lv p) * SumOfTensors f f' p) ((mN n v).prod (mN n v)) →
        ∫ p, G (lv p) * SumOfTensors f f' p ∂(mN n v).prod (mN n v) = G r₀ * c) ∧
      ∀ᶠ s in lR, ∑ i, intN (fun g => f i g * nd s g) * intN (fun g => f' i g * nd s g) = (r₀ : ℂ) ^ s * c := by
  have d0 : ∀ r ≠ r₀, ∫ p, LevelPartOfTensorSum f f' r p ∂(mN n v).prod (mN n v) = 0 := fun r h => by rw [← dbl hf hf' r]; exact hM r h
  have none : ∀ r : ℝ, (∀ p : GLv (Fin n) v × GLv (Fin n) v, lv p ≠ r) → ∫ p, LevelPartOfTensorSum f f' r p ∂(mN n v).prod (mN n v) = 0 := fun r h => by
    have : LevelPartOfTensorSum f f' r = fun _ => 0 := funext fun p => if_neg (h p)
    rw [this, integral_zero]
  have key : ∀ G : ℝ → ℂ, Integrable (fun p => G (lv p) * SumOfTensors f f' p) ((mN n v).prod (mN n v)) →
      ∫ p, G (lv p) * SumOfTensors f f' p ∂(mN n v).prod (mN n v) = G r₀ * ∫ p, LevelPartOfTensorSum f f' r₀ p ∂(mN n v).prod (mN n v) := fun G hG => by
    rw [part G hG]
    by_cases h : ∃ k : ℤ, SymplecticTransfer.qv v ^ k = r₀
    · obtain ⟨k₀, rfl⟩ := h
      have inj : Function.Injective fun k : ℤ => SymplecticTransfer.qv v ^ k := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne'
      exact tsum_eq_single k₀ fun k hk => by rw [d0 _ fun e => hk (inj e), mul_zero]
    · have e : ∀ k : ℤ, SymplecticTransfer.qv v ^ k ≠ r₀ := fun k e => h ⟨k, e⟩
      rw [none r₀ fun p q => by obtain ⟨k, hk⟩ := exists_pairDetNorm_eq_zpow p; exact e k (hk ▸ q), mul_zero]
      simp only [d0 _ (e _), mul_zero, tsum_zero]
  refine ⟨∫ p, LevelPartOfTensorSum f f' r₀ p ∂(mN n v).prod (mN n v), ?_, key, ?_⟩
  · by_cases h : 0 < r₀
    · exact .inr h
    · exact .inl (none r₀ fun p q => h (q ▸ pairDetNorm_pos p))
  have ev : ∀ᶠ s in lR, ∀ i, Integrable (fun g => f i g * nd s g) (mN n v) ∧ Integrable (fun g => f' i g * nd s g) (mN n v) :=
    eventually_all.2 fun i => (hf i).2.and (hf' i).2
  filter_upwards [ev] with s hs
  have e1 : ∀ p : GLv (Fin n) v × GLv (Fin n) v, ((lv p : ℝ) : ℂ) ^ s * SumOfTensors f f' p =
      ∑ i, (f i p.1 * nd s p.1) * (f' i p.2 * nd s p.2) := fun p => by
    rw [SumOfTensors, Finset.mul_sum, lv_cpow_eq_nd_mul_nd]; exact Finset.sum_congr rfl fun i _ => by ring
  have hi : Integrable (fun p => ((lv p : ℝ) : ℂ) ^ s * SumOfTensors f f' p) ((mN n v).prod (mN n v)) := by
    simp only [e1]; exact integrable_finsetSum _ fun i _ => (hs i).1.mul_prod (hs i).2
  have := key (fun r => (r : ℂ) ^ s) hi
  rw [← this]; simp only [e1]
  rw [integral_finsetSum _ fun i _ => (hs i).1.mul_prod (hs i).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_prod_mul (f := fun g => f i g * nd s g) (g := fun g => f' i g * nd s g),
    quotientIntegral_eq_integral₂ (hs i).1 ((hf i).1.mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.continuous_normDetPow s)), quotientIntegral_eq_integral₂ (hs i).2 ((hf' i).1.mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.continuous_normDetPow s))]
theorem fin_zero {r₀ : ℝ} {c : ℂ} (hc : c = 0 ∨ 0 < r₀) {J : ℂ → ℂ}
    (h1 : ∀ G : ℝ → ℂ, Integrable (fun p => G (lv p) * SumOfTensors f f' p) ((mN n v).prod (mN n v)) →
        ∫ p, G (lv p) * SumOfTensors f f' p ∂(mN n v).prod (mN n v) = G r₀ * c)
    (h2 : ∀ᶠ s in lR, J s = (r₀ : ℂ) ^ s * c) (h3 : ∀ᶠ s in lR, J s = 0) (G : ℝ → ℂ) :
    ∫ p, G (lv p) * SumOfTensors f f' p ∂(mN n v).prod (mN n v) = 0 := by
  have c0 : c = 0 := by
    rcases hc with h | h
    · exact h
    obtain ⟨s, a, b⟩ := (h2.and h3).exists
    rw [b] at a
    have : (r₀ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    exact (mul_eq_zero.1 a.symm).resolve_left (by simp [Complex.cpow_eq_zero_iff, this])
  by_cases hi : Integrable (fun p => G (lv p) * SumOfTensors f f' p) ((mN n v).prod (mN n v))
  · rw [h1 G hi, c0, mul_zero]
  · exact integral_undef hi
theorem isMonomialFarRight_of_eventually_eq {r₀ : ℝ} {c : ℂ} (hc : c = 0 ∨ 0 < r₀) {J : ℂ → ℂ} (h : ∀ᶠ s in lR, J s = (r₀ : ℂ) ^ s * c) : IsMonomialFarRight J := by
  obtain ⟨x, hx⟩ := ev_lR.1 h
  rcases hc with rfl | p
  · exact ⟨0, 1, x, one_pos, fun s hs => by rw [hx s hs]; simp⟩
  · exact ⟨c, r₀, x, p, fun s hs => by rw [hx s hs, mul_comm]⟩
end CyclicBaseChange.E.S.LocalVanishingLemmas
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.LocalVanishingLemmas
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
instance t2v : T2Space (GLv (Fin n) v) := (SymplecticTransfer.gl_closedEmb (ι := Fin n) (A := Fv K v)).isEmbedding.t2Space
instance r1v : R1Space (GLv (Fin n) v) := T2Space.r1Space
theorem iTv_eq (g : GLv (Fin n) v) : inverseTransposeLocal g = SymplecticTransfer.invTranspose g := Units.ext rfl
def IteratedFunctional (B₁ B₂ : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ) : (GLv (Fin n) v × GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := B₁ fun x => B₂ fun y => φ (x, y)
  map_add' φ χ := by
    have : (fun x => B₂ fun y => (φ + χ) (x, y)) = (fun x => B₂ fun y => φ (x, y)) + fun x => B₂ fun y => χ (x, y) :=
      funext fun x => map_add B₂ (fun y => φ (x, y)) (fun y => χ (x, y))
    rw [this, map_add]
  map_smul' c φ := by
    have : (fun x => B₂ fun y => (c • φ) (x, y)) = c • fun x => B₂ fun y => φ (x, y) :=
      funext fun x => map_smul B₂ c (fun y => φ (x, y))
    simp only [RingHom.id_apply]; rw [this, map_smul]
theorem De_apply_eq_iterated (B₁ B₂ : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ) (φ) : IteratedFunctional B₁ B₂ φ = B₁ fun x => B₂ fun y => φ (x, y) := rfl
theorem De_mul_eq_mul (B₁ B₂ : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ) (P Q : GLv (Fin n) v → ℂ) :
    IteratedFunctional B₁ B₂ (fun a => P a.1 * Q a.2) = B₁ P * B₂ Q := by
  rw [De_apply_eq_iterated]
  have : (fun x => B₂ fun y => P x * Q y) = (B₂ Q) • P := funext fun x => by
    have := map_smul B₂ (P x) Q
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]; exact this
  rw [this, map_smul, smul_eq_mul, mul_comm]
def IsUnipotentBiequivariant (ψ : AddChar (Fv K v) Circle) (B : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ φ, IsLocallyConstantCompactSupport₂ φ → ∀ n₁ n₂ : GLv (Fin n) v, SymplecticTransfer.UniT n₁ → SymplecticTransfer.UniT n₂ →
    B (fun g => φ (n₁⁻¹ * g * inverseTransposeLocal n₂)) = (ψ (SymplecticTransfer.supA n₁.val + SymplecticTransfer.supA n₂.val) : ℂ) * B φ
theorem iTv_one : inverseTransposeLocal (1 : GLv (Fin n) v) = 1 := Units.ext (by simp [inverseTransposeLocal])
theorem isUnipotentBiequivariant_of_whittaker_products {ρ : Rp (GLv (Fin n) v)} {b : Bool} {B : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ}
    (h : ∀ φ, IsLocallyConstantCompactSupport₂ φ → IsFiniteSumWhittakerProducts b ρ (TranslatedFunctional₂ B φ)) : IsUnipotentBiequivariant (RankinSelbergTheory.ψb b v) B := by
  intro φ hφ n₁ n₂ h₁ h₂
  obtain ⟨m, W, W', hW, e⟩ := h φ hφ
  have b' : TranslatedFunctional₂ B φ 1 1 = B φ := by simp [TranslatedFunctional₂, iTv_one]
  have c : ∀ c, W c n₁ = RankinSelbergTheory.ψb b v (SymplecticTransfer.supA n₁.val) * W c 1 := fun c => by
    simpa using RankinSelbergTheory.whittaker_unipotent_mul₅ (hW c).1 h₁ 1
  have c' : ∀ c, W' c n₂ = RankinSelbergTheory.ψb b v (SymplecticTransfer.supA n₂.val) * W' c 1 := fun c => by
    simpa using RankinSelbergTheory.whittaker_unipotent_mul₅ (hW c).2 h₂ 1
  change TranslatedFunctional₂ B φ n₁ n₂ = _
  rw [e n₁ n₂, ← b', e 1 1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c, c', AddChar.map_add_eq_mul, Circle.coe_mul]; ring
theorem sl_r {φ : GLv (Fin n) v × GLv (Fin n) v → ℂ} (hφ : IsLocallyConstantCompactSupport₂ φ) (x : GLv (Fin n) v) : IsLocallyConstantCompactSupport₂ fun y => φ (x, y) := by
  refine ⟨hφ.1.comp_continuous (by fun_prop), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (hφ.2.image continuous_snd) fun y hy => ?_
  exact ⟨(x, y), subset_tsupport _ hy, rfl⟩
theorem lcc_apply_partial_functional {φ : GLv (Fin n) v × GLv (Fin n) v → ℂ} (hφ : IsLocallyConstantCompactSupport₂ φ) (B : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ) :
    IsLocallyConstantCompactSupport₂ fun x => B fun y => φ (x, y) := by
  constructor
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ => ?_
    have hK : IsCompact (Prod.snd '' tsupport φ) := hφ.2.image continuous_snd
    have := hK.eventually_forall_of_forall_eventually (x₀ := x₀) (P := fun x y => φ (x, y) = φ (x₀, y)) fun y _ => by
      have h1 := (IsLocallyConstant.iff_eventually_eq _).1 hφ.1 (x₀, y)
      have h0 : ∀ᶠ y' in 𝓝 y, φ (x₀, y') = φ (x₀, y) := (IsLocallyConstant.iff_eventually_eq _).1 (sl_r hφ x₀).1 y
      have h2 : ∀ᶠ z : GLv (Fin n) v × GLv (Fin n) v in 𝓝 (x₀, y), φ (x₀, z.2) = φ (x₀, y) :=
        (continuous_snd.tendsto (x₀, y)).eventually h0
      filter_upwards [h1, h2] with z a b
      exact a.trans b.symm
    filter_upwards [this] with x hx
    have : (fun y => φ (x, y)) = fun y => φ (x₀, y) := funext fun y => by
      by_cases hy : y ∈ Prod.snd '' tsupport φ
      · exact hx y hy
      · rw [image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, rfl⟩,
          image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, rfl⟩]
    simp only [this]
  · refine HasCompactSupport.of_support_subset_isCompact (hφ.2.image continuous_fst) fun x hx => ?_
    have : (fun y => φ (x, y)) ≠ 0 := fun e => hx (by simp only [e, map_zero])
    obtain ⟨y, hy⟩ := Function.ne_iff.1 this
    exact ⟨(x, y), subset_tsupport _ hy, rfl⟩
theorem psi_t : RankinSelbergTheory.ψb true v = psi v := by simp [RankinSelbergTheory.ψb]
theorem psi_f : RankinSelbergTheory.ψb false v = (psi v)⁻¹ := by simp [RankinSelbergTheory.ψb]
theorem eqF_De_of_BE {B₁ B₂ : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ} (h₁ : IsUnipotentBiequivariant (psi v) B₁) (h₂ : IsUnipotentBiequivariant (psi v)⁻¹ B₂) : IsFourfoldUnipotentEquivariant true (IteratedFunctional B₁ B₂) := by
  intro φ hφ n₁ n₂ n₃ n₄ u₁ u₂ u₃ u₄
  have e : (fun x => B₂ fun y => φ (n₁⁻¹ * x * inverseTransposeLocal n₂, n₃⁻¹ * y * inverseTransposeLocal n₄)) =
      ((((psi v)⁻¹ (SymplecticTransfer.supA n₃.val + SymplecticTransfer.supA n₄.val) : Circle) : ℂ)) • fun x => (fun a => B₂ fun y => φ (a, y)) (n₁⁻¹ * x * inverseTransposeLocal n₂) :=
    funext fun x => h₂ _ (sl_r hφ _) n₃ n₄ u₃ u₄
  rw [De_apply_eq_iterated, De_apply_eq_iterated]
  refine (congrArg B₁ e).trans ?_
  rw [map_smul, h₁ _ (lcc_apply_partial_functional hφ B₂) n₁ n₂ u₁ u₂, psi_t, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [AddChar.inv_apply, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 2; abel
def th (g : GLv (Fin n) v) : GLv (Fin n) v := SymplecticTransfer.Jn n _ * g⁻¹ * SymplecticTransfer.Jn n _
theorem longWeyl_mul_longWeyl_mul (a : GLv (Fin n) v) : SymplecticTransfer.Jn n (Fv K v) * (SymplecticTransfer.Jn n _ * a) = a := by rw [← mul_assoc, SymplecticTransfer.Jn_mul_self_eq_one, one_mul]
theorem th_th (g : GLv (Fin n) v) : th (th g) = g := by
  simp only [th, _root_.mul_inv_rev, SymplecticTransfer.Jn_inv_eq_self, inv_inv, mul_assoc, longWeyl_mul_longWeyl_mul, SymplecticTransfer.Jn_mul_self_eq_one, mul_one]
theorem th_cont : Continuous (th : GLv (Fin n) v → GLv (Fin n) v) := (continuous_const.mul continuous_inv).mul continuous_const
def thH : GLv (Fin n) v ≃ₜ GLv (Fin n) v := ⟨⟨th, th, th_th, th_th⟩, th_cont, th_cont⟩
def TwistedIteratedFunctional (B₁ B₂ : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ) : (GLv (Fin n) v × GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ :=
  (IteratedFunctional B₁ B₂).comp (LinearMap.funLeft ℂ ℂ (Prod.map th th))
theorem twistedIteratedFunctional_apply (B₁ B₂ : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ) (φ) : TwistedIteratedFunctional B₁ B₂ φ = IteratedFunctional B₁ B₂ fun g => φ (th g.1, th g.2) := rfl
theorem invTranspose_star_eq_longWeyl_conj (a : GLv (Fin n) v) : SymplecticTransfer.invTranspose (SymplecticTransfer.starGL a) = SymplecticTransfer.Jn n _ * a * SymplecticTransfer.Jn n _ := by
  rw [SymplecticTransfer.starGL_eq, LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_mul₃, LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_mul₃, LocalHarmonicAnalysis.WhittakerTypeLFactors.inverseTranspose_antidiagonal_eq_self]
  congr 2
theorem conj_id (n₁ n₂ g : GLv (Fin n) v) :
    n₁⁻¹ * th g * inverseTransposeLocal n₂ = th ((SymplecticTransfer.starGL n₂)⁻¹ * g * inverseTransposeLocal (SymplecticTransfer.starGL n₁)) := by
  rw [iTv_eq, iTv_eq, invTranspose_star_eq_longWeyl_conj, SymplecticTransfer.starGL_eq n₂]
  simp only [th, _root_.mul_inv_rev, SymplecticTransfer.Jn_inv_eq_self, inv_inv, mul_assoc, longWeyl_mul_longWeyl_mul, SymplecticTransfer.Jn_mul_self_eq_one, mul_one]
theorem isFourfoldUnipotentEquivariant_twistedIterated {B₁ B₂ : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ} (h : IsFourfoldUnipotentEquivariant true (IteratedFunctional B₁ B₂)) : IsFourfoldUnipotentEquivariant false (TwistedIteratedFunctional B₁ B₂) := by
  intro φ hφ n₁ n₂ n₃ n₄ u₁ u₂ u₃ u₄
  have l : IsLocallyConstantCompactSupport₂ fun g : GLv (Fin n) v × GLv (Fin n) v => φ (th g.1, th g.2) :=
    ⟨hφ.1.comp_continuous ((th_cont.comp continuous_fst).prodMk (th_cont.comp continuous_snd)), hφ.2.comp_homeomorph (thH.prodCongr thH)⟩
  have := h _ l (SymplecticTransfer.starGL n₂) (SymplecticTransfer.starGL n₁) (SymplecticTransfer.starGL n₄) (SymplecticTransfer.starGL n₃) u₂.star u₁.star u₄.star u₃.star
  rw [twistedIteratedFunctional_apply, twistedIteratedFunctional_apply]
  simp only [conj_id]
  refine this.trans ?_
  rw [SymplecticTransfer.superdiagonalSum_starGL u₁, SymplecticTransfer.superdiagonalSum_starGL u₂, SymplecticTransfer.superdiagonalSum_starGL u₃, SymplecticTransfer.superdiagonalSum_starGL u₄, psi_t, psi_f, AddChar.inv_apply]
  congr 3; abel
theorem Jv_inv_eq_inverseTranspose_inv_mul (y : GLv (Fin n) v) : (LocalLongWeylInvTranspose y)⁻¹ = (inverseTransposeLocal y)⁻¹ * SymplecticTransfer.Jn n _ := by simp [LocalLongWeylInvTranspose, SymplecticTransfer.Jn_inv_eq_self]
theorem inverseTransposeLocal_localLongWeylInvTranspose (x : GLv (Fin n) v) : inverseTransposeLocal (LocalLongWeylInvTranspose x) = SymplecticTransfer.Jn n _ * x := by
  rw [LocalLongWeylInvTranspose, iTv_eq, LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_mul₃, LocalHarmonicAnalysis.WhittakerTypeLFactors.inverseTranspose_antidiagonal_eq_self, iTv_eq]
  congr 1
theorem Dd_mul_eq_Bt_mul_Bt (B₁ B₂ : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ) (x y : GLv (Fin n) v) (P Q : GLv (Fin n) v → ℂ) :
    TwistedIteratedFunctional B₁ B₂ (fun a => P (x⁻¹ * a.1 * inverseTransposeLocal y)⁻¹ * Q (x⁻¹ * a.2 * inverseTransposeLocal y)⁻¹) = TranslatedFunctional₂ B₁ P (LocalLongWeylInvTranspose y) (LocalLongWeylInvTranspose x) * TranslatedFunctional₂ B₂ Q (LocalLongWeylInvTranspose y) (LocalLongWeylInvTranspose x) := by
  have id : ∀ g : GLv (Fin n) v, (x⁻¹ * th g * inverseTransposeLocal y)⁻¹ = (LocalLongWeylInvTranspose y)⁻¹ * g * inverseTransposeLocal (LocalLongWeylInvTranspose x) := fun g => by
    rw [Jv_inv_eq_inverseTranspose_inv_mul, inverseTransposeLocal_localLongWeylInvTranspose]
    simp only [th, _root_.mul_inv_rev, SymplecticTransfer.Jn_inv_eq_self, inv_inv, mul_assoc]
  rw [twistedIteratedFunctional_apply]
  simp only [id]
  exact De_mul_eq_mul B₁ B₂ (fun g => P ((LocalLongWeylInvTranspose y)⁻¹ * g * inverseTransposeLocal (LocalLongWeylInvTranspose x))) fun g => Q ((LocalLongWeylInvTranspose y)⁻¹ * g * inverseTransposeLocal (LocalLongWeylInvTranspose x))
theorem tilde_eq_localLongWeylInvTranspose (W : GLv (Fin n) v → ℂ) (g : GLv (Fin n) v) : AutomorphicRepresentationsGL.tilde W g = W (LocalLongWeylInvTranspose g) := by
  rw [AutomorphicRepresentationsGL.tilde, LocalHarmonicAnalysis.MirabolicRankinSelberg.toGL_eq (M := (g⁻¹).valᵀ) (g := inverseTransposeLocal g) rfl]; rfl
end CyclicBaseChange.E.S.LocalVanishingLemmas
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.LocalVanishingLemmas
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN lR ev_lR)
open AutomorphicRepresentationsGL (intN hat PsiE tilde)
open SymplecticTransfer.E2 (nd normDetPow_add)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem hat_lin {m : ℕ} {ψ : AddChar (Fv K v) Circle} (hψ : Continuous ψ) (Φ : Fin m → (Fin n → Fv K v) → ℂ)
    (hΦ : ∀ a, Φ a ∈ SymplecticTransfer.SchwartzBruhatSpace n v) (c : Fin m → ℂ) (ξ : Fin n → Fv K v) :
    hat ψ (fun y => ∑ a, c a * Φ a y) ξ = ∑ a, c a * hat ψ (Φ a) ξ := by
  have cc : Continuous fun x : Fin n → Fv K v => ((ψ (x ⬝ᵥ ξ) : Circle) : ℂ) :=
    (show Continuous fun c : Circle => (c : ℂ) from continuous_subtype_val).comp (hψ.comp (continuous_id.dotProduct continuous_const))
  have int : ∀ a, Integrable (fun x => Φ a x * ((ψ (x ⬝ᵥ ξ) : Circle) : ℂ)) (SymplecticTransfer.integralVectorHaar n v) := fun a =>
    ((hΦ a).1.continuous.mul cc).integrable_of_hasCompactSupport (hΦ a).2.mul_right
  simp only [hat, Finset.sum_mul, mul_left_comm _ (((AutomorphicRepresentationsGL.selfDualVolume₂ ψ ^ n : ℝ) : ℂ))]
  rw [← Finset.mul_sum]
  congr 1
  simp only [mul_assoc]
  rw [integral_finsetSum _ fun a _ => (int a).const_mul (c a)]
  exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
theorem Fdv_eq {m : ℕ} (hψ : Continuous (psi v)) (p : Fin m → Fin 2 → GLv (Fin n) v → ℂ) (q : Fin m → Fin 2 → (Fin n → Fv K v) → ℂ)
    (F : YL v n → ℂ) (hq : ∀ a i, q a i ∈ SymplecticTransfer.SchwartzBruhatSpace n v)
    (hF : ∀ x, F x = ∑ a, p a 0 x.1 * p a 1 x.2.1 * q a 0 x.2.2.1 * q a 1 x.2.2.2) (x : YL v n) :
    Fdv F x = ∑ a, p a 0 x.1⁻¹ * p a 1 x.2.1⁻¹ * hat (psi v) (q a 1) x.2.2.1 * hat (psi v) (q a 0) x.2.2.2 := by
  have inner : ∀ y, hat (psi v) (fun y' => F (x.1⁻¹, x.2.1⁻¹, y, y')) x.2.2.1 =
      ∑ a, (p a 0 x.1⁻¹ * p a 1 x.2.1⁻¹ * hat (psi v) (q a 1) x.2.2.1) * q a 0 y := fun y => by
    have e : (fun y' => F (x.1⁻¹, x.2.1⁻¹, y, y')) = fun y' => ∑ a, (p a 0 x.1⁻¹ * p a 1 x.2.1⁻¹ * q a 0 y) * q a 1 y' :=
      funext fun y' => hF _
    rw [e, hat_lin hψ _ fun a => hq a 1]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e : (fun y => hat (psi v) (fun y' => F (x.1⁻¹, x.2.1⁻¹, y, y')) x.2.2.1) =
      fun y => ∑ a, (p a 0 x.1⁻¹ * p a 1 x.2.1⁻¹ * hat (psi v) (q a 1) x.2.2.1) * q a 0 y := funext inner
  rw [Fdv, e, hat_lin hψ _ fun a => hq a 0]
theorem D_sum {m : ℕ} {X : Type} (D : (X → ℂ) →ₗ[ℂ] ℂ) (T : Fin m → X → ℂ) (c : Fin m → ℂ) :
    D (fun z => ∑ a, T a z * c a) = ∑ a, D (T a) * c a := by
  have : (fun z => ∑ a, T a z * c a) = ∑ a, c a • T a := funext fun z => by
    simp [Finset.sum_apply, mul_comm]
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
theorem lastBasisVector_eq : eL (Fv K v) n = SymplecticTransfer.eA n _ := funext fun a => by
  unfold eL SymplecticTransfer.eA; split_ifs <;> rfl
theorem prim {m : ℕ} (B₁ B₂ : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ) (p : Fin m → Fin 2 → GLv (Fin n) v → ℂ)
    (q : Fin m → Fin 2 → (Fin n → Fv K v) → ℂ) (F : YL v n → ℂ)
    (hF : ∀ x, F x = ∑ a, p a 0 x.1 * p a 1 x.2.1 * q a 0 x.2.2.1 * q a 1 x.2.2.2) (x y : GLv (Fin n) v) :
    IteratedFunctional B₁ B₂ (fun a => F (x⁻¹ * a.1 * inverseTransposeLocal y, x⁻¹ * a.2 * inverseTransposeLocal y, eL _ n ᵥ* x.val, eL _ n ᵥ* y.val)) =
      ∑ a, TranslatedFunctional₂ B₁ (p a 0) x y * TranslatedFunctional₂ B₂ (p a 1) x y * q a 0 (SymplecticTransfer.eA n _ ᵥ* x.val) * q a 1 (SymplecticTransfer.eA n _ ᵥ* y.val) := by
  have e : (fun a : GLv (Fin n) v × GLv (Fin n) v => F (x⁻¹ * a.1 * inverseTransposeLocal y, x⁻¹ * a.2 * inverseTransposeLocal y, eL _ n ᵥ* x.val, eL _ n ᵥ* y.val)) =
      fun z => ∑ a, (fun z : GLv (Fin n) v × GLv (Fin n) v => p a 0 (x⁻¹ * z.1 * inverseTransposeLocal y) * p a 1 (x⁻¹ * z.2 * inverseTransposeLocal y)) z *
        (q a 0 (SymplecticTransfer.eA n _ ᵥ* x.val) * q a 1 (SymplecticTransfer.eA n _ ᵥ* y.val)) := funext fun z => by
    rw [hF, lastBasisVector_eq]; simp only [mul_assoc]
  rw [e, D_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := De_mul_eq_mul B₁ B₂ (fun g => p a 0 (x⁻¹ * g * inverseTransposeLocal y)) fun g => p a 1 (x⁻¹ * g * inverseTransposeLocal y)
  rw [this]; simp only [TranslatedFunctional₂]; ring
theorem dual {m : ℕ} (hψ : Continuous (psi v)) (B₁ B₂ : (GLv (Fin n) v → ℂ) →ₗ[ℂ] ℂ) (p : Fin m → Fin 2 → GLv (Fin n) v → ℂ)
    (q : Fin m → Fin 2 → (Fin n → Fv K v) → ℂ) (F : YL v n → ℂ) (hq : ∀ a i, q a i ∈ SymplecticTransfer.SchwartzBruhatSpace n v)
    (hF : ∀ x, F x = ∑ a, p a 0 x.1 * p a 1 x.2.1 * q a 0 x.2.2.1 * q a 1 x.2.2.2) (x y : GLv (Fin n) v) :
    TwistedIteratedFunctional B₁ B₂ (fun a => Fdv F (x⁻¹ * a.1 * inverseTransposeLocal y, x⁻¹ * a.2 * inverseTransposeLocal y, eL _ n ᵥ* x.val, eL _ n ᵥ* y.val)) =
      ∑ a, TranslatedFunctional₂ B₁ (p a 0) (LocalLongWeylInvTranspose y) (LocalLongWeylInvTranspose x) * TranslatedFunctional₂ B₂ (p a 1) (LocalLongWeylInvTranspose y) (LocalLongWeylInvTranspose x) *
        hat (psi v) (q a 1) (SymplecticTransfer.eA n _ ᵥ* x.val) * hat (psi v) (q a 0) (SymplecticTransfer.eA n _ ᵥ* y.val) := by
  have e : (fun a : GLv (Fin n) v × GLv (Fin n) v => Fdv F (x⁻¹ * a.1 * inverseTransposeLocal y, x⁻¹ * a.2 * inverseTransposeLocal y, eL _ n ᵥ* x.val, eL _ n ᵥ* y.val)) =
      fun z => ∑ a, (fun z : GLv (Fin n) v × GLv (Fin n) v => p a 0 (x⁻¹ * z.1 * inverseTransposeLocal y)⁻¹ * p a 1 (x⁻¹ * z.2 * inverseTransposeLocal y)⁻¹) z *
        (hat (psi v) (q a 1) (SymplecticTransfer.eA n _ ᵥ* x.val) * hat (psi v) (q a 0) (SymplecticTransfer.eA n _ ᵥ* y.val)) := funext fun z => by
    rw [Fdv_eq hψ p q F hq hF, lastBasisVector_eq]; simp only [mul_assoc]
  rw [e, D_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Dd_mul_eq_Bt_mul_Bt B₁ B₂ x y (p a 0) (p a 1)]; ring
theorem alg {m : ℕ} {m₁ m₂ : Fin m → ℕ} (A A' : ∀ a, Fin (m₁ a) → ℂ) (B B' : ∀ a, Fin (m₂ a) → ℂ) (r r' : Fin m → ℂ) (e e' : ℂ) :
    e * e' * ∑ a, (∑ c, A a c * A' a c) * (∑ d, B a d * B' a d) * r a * r' a =
      ∑ i : (Σ a, Fin (m₁ a) × Fin (m₂ a)), (e * (A i.1 i.2.1 * B i.1 i.2.2 * r i.1)) * (e' * (A' i.1 i.2.1 * B' i.1 i.2.2 * r' i.1)) := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
def fz (z : ℂ) (W W' : GLv (Fin n) v → ℂ) (P : (Fin n → Fv K v) → ℂ) (g : GLv (Fin n) v) : ℂ :=
  (dn g : ℂ) ^ z * (W g * W' g * P (SymplecticTransfer.eA n _ ᵥ* g.val))
theorem fz_cs {z : ℂ} {W W' : GLv (Fin n) v → ℂ} {P : (Fin n → Fv K v) → ℂ}
    (h : LocalHarmonicAnalysis.MirabolicRankinSelberg.Cv fun g => W g * W' g * P (SymplecticTransfer.eA n _ ᵥ* g.val)) : HasConvergentZetaIntegral (fz z W W' P) := by
  refine ⟨(show Continuous fun g => nd z g * (W g * W' g * P (SymplecticTransfer.eA n _ ᵥ* g.val)) from (LocalHarmonicAnalysis.MirabolicRankinSelberg.continuous_normDetPow z).mul h.1), ?_⟩
  filter_upwards [h.int (-z)] with s hs
  refine hs.congr (Eventually.of_forall fun g => ?_)
  show _ * nd (s - -z) g = (nd z g * _) * nd s g
  rw [sub_neg_eq_add, normDetPow_add]; ring
theorem fz_psi (z s : ℂ) (W W' : GLv (Fin n) v → ℂ) (P : (Fin n → Fv K v) → ℂ) :
    intN (fun g => fz z W W' P g * nd s g) = PsiE W W' P (s + z) := by
  unfold PsiE
  congr 1
  funext g
  show nd z g * _ * nd s g = _ * nd (s + z) g
  rw [normDetPow_add]; ring
theorem side {ι : Type} [Fintype ι] {f f' : ι → GLv (Fin n) v → ℂ} (hf : ∀ i, HasConvergentZetaIntegral (f i)) (hf' : ∀ i, HasConvergentZetaIntegral (f' i)) {r₀ : ℝ}
    (hM : ∀ r ≠ r₀, intN (fun x => intN fun y => if dn x * dn y = r then ∑ i, f i x * f' i y else 0) = 0) {J : ℂ → ℂ}
    (hJ : ∀ s, J s = ∑ i, intN (fun g => f i g * nd s g) * intN (fun g => f' i g * nd s g)) :
    IsMonomialFarRight J ∧ ((∀ᶠ s in lR, J s = 0) → ∀ G : ℝ → ℂ, ∫ p, G (lv p) * SumOfTensors f f' p ∂(mN n v).prod (mN n v) = 0) := by
  obtain ⟨c, hc, h1, h2⟩ := level hf hf' hM
  have h2' : ∀ᶠ s in lR, J s = (r₀ : ℂ) ^ s * c := h2.mono fun s e => (hJ s).trans e
  exact ⟨isMonomialFarRight_of_eventually_eq hc h2', fun h3 G => fin_zero hc h1 h2' h3 G⟩
theorem sum_PsiE_mul_PsiE_eq_zero (h : LocalMonomialRelation) (hn : 0 < n) (ρ ρ' : Rp (GLv (Fin n) v)) (z₁ z₂ : ℂ) {ι : Type} [Fintype ι]
    (W₁ W₁' W₂ W₂' : ι → GLv (Fin n) v → ℂ) (P₁ P₂ : ι → (Fin n → Fv K v) → ℂ)
    (hL : ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ ρ' (psi v) P Pd ε) (g' : ρ'.Good) (hm : ¬ IsMonomialGammaProduct ρ ρ' z₁ z₂)
    (mem : ∀ c, W₁ c ∈ AutomorphicRepresentationsGL.Wh ρ (psi v) ∧ W₂ c ∈ AutomorphicRepresentationsGL.Wh ρ (psi v) ∧ W₁' c ∈ AutomorphicRepresentationsGL.Wh ρ' (psi v)⁻¹ ∧ W₂' c ∈ AutomorphicRepresentationsGL.Wh ρ' (psi v)⁻¹ ∧
      P₁ c ∈ SymplecticTransfer.SchwartzBruhatSpace n v ∧ P₂ c ∈ SymplecticTransfer.SchwartzBruhatSpace n v)
    (hJ : IsMonomialFarRight fun s => ∑ c, PsiE (W₁ c) (W₁' c) (P₁ c) (s + z₁) * PsiE (W₂ c) (W₂' c) (P₂ c) (s + z₂))
    (hJd : IsMonomialFarRight fun s => ∑ c, PsiE (tilde (W₂ c)) (tilde (W₂' c)) (hat (psi v) (P₂ c)) (s - z₂) *
      PsiE (tilde (W₁ c)) (tilde (W₁' c)) (hat (psi v) (P₁ c)) (s - z₁)) :
    ∃ x : ℝ, ∀ s : ℂ, x < s.re → (∑ c, PsiE (W₁ c) (W₁' c) (P₁ c) (s + z₁) * PsiE (W₂ c) (W₂' c) (P₂ c) (s + z₂)) = 0 ∧
      (∑ c, PsiE (tilde (W₂ c)) (tilde (W₂' c)) (hat (psi v) (P₂ c)) (s - z₂) *
        PsiE (tilde (W₁ c)) (tilde (W₁' c)) (hat (psi v) (P₁ c)) (s - z₁)) = 0 := by
  let e := Fintype.equivFin ι
  have r := h K n hn v ρ ρ' z₁ z₂ (Fintype.card ι) (fun c => W₁ (e.symm c)) (fun c => W₁' (e.symm c)) (fun c => W₂ (e.symm c))
    (fun c => W₂' (e.symm c)) (fun c => P₁ (e.symm c)) (fun c => P₂ (e.symm c)) hL g' hm (fun c => mem (e.symm c))
  have J1 : (fun s => ∑ c, PsiE (W₁ (e.symm c)) (W₁' (e.symm c)) (P₁ (e.symm c)) (s + z₁) * PsiE (W₂ (e.symm c)) (W₂' (e.symm c)) (P₂ (e.symm c)) (s + z₂)) =
      fun s => ∑ c, PsiE (W₁ c) (W₁' c) (P₁ c) (s + z₁) * PsiE (W₂ c) (W₂' c) (P₂ c) (s + z₂) :=
    funext fun s => e.symm.sum_comp fun c => PsiE (W₁ c) (W₁' c) (P₁ c) (s + z₁) * PsiE (W₂ c) (W₂' c) (P₂ c) (s + z₂)
  have J2 : (fun s => ∑ c, PsiE (tilde (W₂ (e.symm c))) (tilde (W₂' (e.symm c))) (hat (psi v) (P₂ (e.symm c))) (s - z₂) *
        PsiE (tilde (W₁ (e.symm c))) (tilde (W₁' (e.symm c))) (hat (psi v) (P₁ (e.symm c))) (s - z₁)) =
      fun s => ∑ c, PsiE (tilde (W₂ c)) (tilde (W₂' c)) (hat (psi v) (P₂ c)) (s - z₂) *
        PsiE (tilde (W₁ c)) (tilde (W₁' c)) (hat (psi v) (P₁ c)) (s - z₁) :=
    funext fun s => e.symm.sum_comp fun c => PsiE (tilde (W₂ c)) (tilde (W₂' c)) (hat (psi v) (P₂ c)) (s - z₂) *
        PsiE (tilde (W₁ c)) (tilde (W₁' c)) (hat (psi v) (P₁ c)) (s - z₁)
  obtain ⟨x, hx⟩ := r (J1.symm ▸ hJ) (J2.symm ▸ hJd)
  exact ⟨x, fun s hs => ⟨(congrFun J1 s).symm.trans (hx s hs).1, (congrFun J2 s).symm.trans (hx s hs).2⟩⟩
end CyclicBaseChange.E.S.LocalVanishingLemmas
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN lR ev_lR)
open AutomorphicRepresentationsGL (intN hat PsiE tilde Wh)
open SymplecticTransfer.E2 (nd)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
open LocalVanishingLemmas
theorem localPairVanishing_of_localMonomialRelation (h : LocalMonomialRelation) : LocalPairVanishing := by
  intro K _ _ n hn C v ρ ρ' z₁ z₂ m p q F B₁ B₂ gρ gρ' gen nMG hχ hpq hF hMo hMd hW
  have gt : AutomorphicRepresentationsGL.Generic ρ (psi v) ∧ AutomorphicRepresentationsGL.Generic ρ' (psi v) := by simpa only [psi_t] using gen true
  have S : RankinSelbergTheory.IsIrreducibleGeneric₂ ρ (psi v) := RankinSelbergTheory.isIrreducibleGeneric_of_generic gρ (psi_cont v) (psi_ne v) gt.1
  have S' : RankinSelbergTheory.IsIrreducibleGeneric₂ ρ' (psi v)⁻¹ := (RankinSelbergTheory.isIrreducibleGeneric_of_generic gρ' (psi_cont v) (psi_ne v) gt.2).inv
  have hL : ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ ρ' (psi v) P Pd ε :=
    LocalHarmonicAnalysis.WhittakerTypeLFactors.exists_LE hn hn (LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good (psi_cont v) (psi_ne v) gρ gt.1) (LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good (psi_cont v) (psi_ne v) gρ' gt.2)
  have hq : ∀ a i, q a i ∈ SymplecticTransfer.SchwartzBruhatSpace n v := fun a i => (hpq a i).2
  have w1 : ∀ a, ∃ (k : ℕ) (W W' : Fin k → GLv (Fin n) v → ℂ), (∀ c, W c ∈ Wh ρ (psi v) ∧ W' c ∈ Wh ρ (psi v)) ∧
      ∀ x y, TranslatedFunctional₂ B₁ (p a 0) x y = ∑ c, W c x * W' c y := fun a => by
    have := (hW _ (hpq a 0).1).1
    rw [IsFiniteSumWhittakerProducts, psi_t] at this; exact this
  have w2 : ∀ a, ∃ (k : ℕ) (W W' : Fin k → GLv (Fin n) v → ℂ), (∀ c, W c ∈ Wh ρ' (psi v)⁻¹ ∧ W' c ∈ Wh ρ' (psi v)⁻¹) ∧
      ∀ x y, TranslatedFunctional₂ B₂ (p a 1) x y = ∑ c, W c x * W' c y := fun a => by
    have := (hW _ (hpq a 1).1).2
    rw [IsFiniteSumWhittakerProducts, psi_f] at this; exact this
  choose m₁ W W' hWm eW using w1
  choose m₂ U U' hUm eU using w2
  have eqT : IsFourfoldUnipotentEquivariant true (IteratedFunctional B₁ B₂) := eqF_De_of_BE (psi_t (v := v) ▸ isUnipotentBiequivariant_of_whittaker_products fun φ hφ => (hW φ hφ).1) (psi_f (v := v) ▸ isUnipotentBiequivariant_of_whittaker_products fun φ hφ => (hW φ hφ).2)
  have eqF : IsFourfoldUnipotentEquivariant false (TwistedIteratedFunctional B₁ B₂) := isFourfoldUnipotentEquivariant_twistedIterated eqT
  let ι := Σ a, Fin (m₁ a) × Fin (m₂ a)
  let A₁ : ι → GLv (Fin n) v → ℂ := fun i => W i.1 i.2.1
  let A₂ : ι → GLv (Fin n) v → ℂ := fun i => W' i.1 i.2.1
  let C₁ : ι → GLv (Fin n) v → ℂ := fun i => U i.1 i.2.2
  let C₂ : ι → GLv (Fin n) v → ℂ := fun i => U' i.1 i.2.2
  let P₁ : ι → (Fin n → Fv K v) → ℂ := fun i => q i.1 0
  let P₂ : ι → (Fin n → Fv K v) → ℂ := fun i => q i.1 1
  let f : ι → GLv (Fin n) v → ℂ := fun i => fz z₁ (A₁ i) (C₁ i) (P₁ i)
  let f' : ι → GLv (Fin n) v → ℂ := fun i => fz z₂ (A₂ i) (C₂ i) (P₂ i)
  let fd : ι → GLv (Fin n) v → ℂ := fun i => fz (-z₂) (tilde (A₂ i)) (tilde (C₂ i)) (hat (psi v) (P₂ i))
  let fd' : ι → GLv (Fin n) v → ℂ := fun i => fz (-z₁) (tilde (A₁ i)) (tilde (C₁ i)) (hat (psi v) (P₁ i))
  have m1 : ∀ i, A₁ i ∈ Wh ρ (psi v) := fun i => (hWm _ _).1
  have m2 : ∀ i, A₂ i ∈ Wh ρ (psi v) := fun i => (hWm _ _).2
  have m3 : ∀ i, C₁ i ∈ Wh ρ' (psi v)⁻¹ := fun i => (hUm _ _).1
  have m4 : ∀ i, C₂ i ∈ Wh ρ' (psi v)⁻¹ := fun i => (hUm _ _).2
  have cf : ∀ i, HasConvergentZetaIntegral (f i) := fun i => fz_cs (RankinSelbergTheory.cvE hn S S' (m1 i) (m3 i) (hq _ _))
  have cf' : ∀ i, HasConvergentZetaIntegral (f' i) := fun i => fz_cs (RankinSelbergTheory.cvE hn S S' (m2 i) (m4 i) (hq _ _))
  have hs : ∀ a i, hat (psi v) (q a i) ∈ SymplecticTransfer.SchwartzBruhatSpace n v := fun a i => RankinSelbergTheory.fourier_mem_schwartzBruhat (psi_cont v) (psi_ne v) (hq a i)
  have cd : ∀ i, HasConvergentZetaIntegral (fd i) := fun i => fz_cs (RankinSelbergTheory.cvE hn S.contragredient_inv S'.contragredient_inv (S.tilde.2 ⟨_, m2 i, rfl⟩) (S'.tilde.2 ⟨_, m4 i, rfl⟩) (hs _ _))
  have cd' : ∀ i, HasConvergentZetaIntegral (fd' i) := fun i => fz_cs (RankinSelbergTheory.cvE hn S.contragredient_inv S'.contragredient_inv (S.tilde.2 ⟨_, m1 i, rfl⟩) (S'.tilde.2 ⟨_, m3 i, rfl⟩) (hs _ _))
  have c1 : ∀ x y : GLv (Fin n) v, cc C (x, y) = (dn x : ℂ) ^ z₁ * (dn y : ℂ) ^ z₂ := fun x y =>
    congrArg₂ (· * ·) (hχ (GeneralLinearGroup.det x)).1 (hχ (GeneralLinearGroup.det y)).2
  have c2 : ∀ x y : GLv (Fin n) v, cc C.dual (x, y) = (dn x : ℂ) ^ (-z₂) * (dn y : ℂ) ^ (-z₁) := fun x y => by
    have a := (hχ (GeneralLinearGroup.det x)).2
    have b := (hχ (GeneralLinearGroup.det y)).1
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [Complex.cpow_neg]; show (((C.χ₂ _)⁻¹ : ℂˣ) : ℂ) = _; rw [Units.val_inv_eq_inv_val, a]; rfl
    · rw [Complex.cpow_neg]; show (((C.χ₁ _)⁻¹ : ℂˣ) : ℂ) = _; rw [Units.val_inv_eq_inv_val, b]; rfl
  have K₁ : ∀ x y : GLv (Fin n) v, cc C (x, y) * ∑ a, TranslatedFunctional₂ B₁ (p a 0) x y * TranslatedFunctional₂ B₂ (p a 1) x y * q a 0 (SymplecticTransfer.eA n _ ᵥ* x.val) * q a 1 (SymplecticTransfer.eA n _ ᵥ* y.val) =
      ∑ i, f i x * f' i y := fun x y => by
    rw [c1]
    simp only [eW, eU]
    exact alg (fun a c => W a c x) (fun a c => W' a c y) (fun a d => U a d x) (fun a d => U' a d y)
      (fun a => q a 0 (SymplecticTransfer.eA n _ ᵥ* x.val)) (fun a => q a 1 (SymplecticTransfer.eA n _ ᵥ* y.val)) _ _
  have K₂ : ∀ x y : GLv (Fin n) v, cc C.dual (x, y) * ∑ a, TranslatedFunctional₂ B₁ (p a 0) (LocalLongWeylInvTranspose y) (LocalLongWeylInvTranspose x) * TranslatedFunctional₂ B₂ (p a 1) (LocalLongWeylInvTranspose y) (LocalLongWeylInvTranspose x) *
      hat (psi v) (q a 1) (SymplecticTransfer.eA n _ ᵥ* x.val) * hat (psi v) (q a 0) (SymplecticTransfer.eA n _ ᵥ* y.val) = ∑ i, fd i x * fd' i y := fun x y => by
    have e1 : ∀ a, TranslatedFunctional₂ B₁ (p a 0) (LocalLongWeylInvTranspose y) (LocalLongWeylInvTranspose x) = ∑ c, tilde (W' a c) x * tilde (W a c) y := fun a => by
      rw [eW]; exact Finset.sum_congr rfl fun c _ => by rw [tilde_eq_localLongWeylInvTranspose, tilde_eq_localLongWeylInvTranspose, mul_comm]
    have e2 : ∀ a, TranslatedFunctional₂ B₂ (p a 1) (LocalLongWeylInvTranspose y) (LocalLongWeylInvTranspose x) = ∑ c, tilde (U' a c) x * tilde (U a c) y := fun a => by
      rw [eU]; exact Finset.sum_congr rfl fun c _ => by rw [tilde_eq_localLongWeylInvTranspose, tilde_eq_localLongWeylInvTranspose, mul_comm]
    rw [c2]
    simp only [e1, e2]
    exact alg (fun a c => tilde (W' a c) x) (fun a c => tilde (W a c) y) (fun a d => tilde (U' a d) x) (fun a d => tilde (U a d) y)
      (fun a => hat (psi v) (q a 1) (SymplecticTransfer.eA n _ ᵥ* x.val)) (fun a => hat (psi v) (q a 0) (SymplecticTransfer.eA n _ ᵥ* y.val)) _ _
  obtain ⟨r₀, hr⟩ := hMo
  obtain ⟨r₁, hr'⟩ := hMd
  have M₁ : ∀ r ≠ r₀, intN (fun x => intN fun y => if dn x * dn y = r then ∑ i, f i x * f' i y else 0) = 0 := fun r hne => by
    have := hr true (IteratedFunctional B₁ B₂) eqT r hne
    simp only [prim B₁ B₂ p q F hF] at this
    simp only [← K₁]
    exact this
  have M₂ : ∀ r ≠ r₁, intN (fun x => intN fun y => if dn x * dn y = r then ∑ i, fd i x * fd' i y else 0) = 0 := fun r hne => by
    have := hr' false (TwistedIteratedFunctional B₁ B₂) eqF r hne
    simp only [dual (psi_cont v) B₁ B₂ p q F hq hF] at this
    simp only [← K₂]
    exact this
  obtain ⟨mn₁, z₁'⟩ := side cf cf' M₁ (J := fun s => ∑ c, PsiE (A₁ c) (C₁ c) (P₁ c) (s + z₁) * PsiE (A₂ c) (C₂ c) (P₂ c) (s + z₂))
    fun s => Finset.sum_congr rfl fun i _ => by simp only [f, f', fz_psi]
  obtain ⟨mn₂, z₂'⟩ := side cd cd' M₂ (J := fun s => ∑ c, PsiE (tilde (A₂ c)) (tilde (C₂ c)) (hat (psi v) (P₂ c)) (s - z₂) *
      PsiE (tilde (A₁ c)) (tilde (C₁ c)) (hat (psi v) (P₁ c)) (s - z₁))
    fun s => Finset.sum_congr rfl fun i _ => by simp only [fd, fd', fz_psi, sub_eq_add_neg]
  obtain ⟨x₀, hx⟩ := sum_PsiE_mul_PsiE_eq_zero h hn ρ ρ' z₁ z₂ A₁ C₁ A₂ C₂ P₁ P₂ hL gρ' nMG
    (fun c => ⟨m1 c, m2 c, m3 c, m4 c, hq _ _, hq _ _⟩) mn₁ mn₂
  intro G
  refine ⟨?_, ?_⟩
  · refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (z₁' (ev_lR.2 ⟨x₀, fun s hs => (hx s hs).1⟩) G)
    show G (lev x) * cc C x * _ = G (lv x) * SumOfTensors f f' x
    rw [mul_assoc]
    exact congrArg _ (K₁ x.1 x.2)
  · refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (z₂' (ev_lR.2 ⟨x₀, fun s hs => (hx s hs).2⟩) G)
    show G (lev x) * cc C.dual x * _ = G (lv x) * SumOfTensors fd fd' x
    rw [mul_assoc]
    exact congrArg _ (K₂ x.1 x.2)
end CyclicBaseChange.E.S
end
end
