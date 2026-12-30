import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.Main
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.FiniteTestFunction
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetExactConstant
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.Lr.Z (Mt PP τR τC)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def archimedeanRootNumber (e : AutomorphicRepresentationsGL.RP K → Fin n → ℕ) (l : CP K → Fin n → ℤ) : ℂ :=
  (∏ w, ∏ i, Complex.I ^ (e w i % 2)) * ∏ w, ∏ i, Complex.I ^ (l w i).natAbs
def ArchimedeanExactConstant : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) e u l z, 0 < n → π.Unitary →
  Ind π e u l z → ∃ σ : ℝ, ∀ (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n), ∃ A : ℂ → ArchimedeanMatrixSpace K n → ℂ,
    (∀ x, Differentiable ℂ fun s => A s x) ∧ (∀ s, Integrable (A s) E5.μI) ∧
    (∀ s₀ : ℂ, ∃ B : ArchimedeanMatrixSpace K n → ℝ, Integrable B E5.μI ∧ ∀ᶠ s in 𝓝 s₀, ∀ x, ‖A s x‖ ≤ B x) ∧
    (∀ s : ℂ, σ < s.re → Integrable (ArchimedeanPrimalKernel P Q s) E5.μI) ∧ (∀ s : ℂ, s.re < -σ → Integrable (ZPd P Q s) E5.μI) ∧
    ∀ φ ∈ π.1, ∀ C : ℝ, (∀ g, ‖φ g‖ ≤ C) → ∀ y : GF K n,
      (∀ s : ℂ, σ < s.re → ∫ x, ArchimedeanPrimalKernel P Q s x * φ (eI x y) ∂E5.μI = ArchimedeanPrincipalSeriesGammaFactor e u l z s * ∫ x, A s x * φ (eI x y) ∂E5.μI) ∧
      ∀ s : ℂ, s.re < -σ → ∫ x, ZPd P Q s x * φ (eId x y) ∂E5.μI =
        archimedeanRootNumber e l * (2⁻¹ : ℂ) ^ (n * n * Fintype.card (CP K)) * ArchimedeanPrincipalSeriesGammaFactor e (fun w i => -u w i) l (fun w i => -z w i) (1 - s) *
          ∫ x, A s x * φ (eI x y) ∂E5.μI
def GlobalTestFunctionExactConstant : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ c : ℂ, (∀ S : Finset (Pl K), (∀ v ∉ S, SymplecticTransfer.Unram v (psi v)) →
    c * ∏ v ∈ S, (qv v : ℂ) ^ ((additiveConductorExponent v : ℂ) * n * n / 2) = 2 ^ (n * n * Fintype.card (CP K))) ∧
  ∀ (P : AutomorphicRepresentationsGL.RP K → PP Unit n) (Q : CP K → PP Bool n) (S : Finset (Pl K)) (Φ : ∀ v : Pl K, LocalMatrix₄ K v n → ℂ),
  (∀ v ∈ S, IsLocallyConstant (Φ v) ∧ HasCompactSupport (Φ v)) → (∀ v ∉ S, SymplecticTransfer.Unram v (psi v)) →
  RapidDecayWithFourier (pureTensor₃ (aP P Q) (fP S Φ)) ∧ ∀ y, FT (pureTensor₃ (aP P Q) (fP S Φ)) y =
    c * ((∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian τR (P w)) (fun a b => (y (a.rev, b.rev)).1.1 w)) *
      ∏ w, RankinSelbergTheory.E1.hat volume (RankinSelbergTheory.E1.PolynomialGaussian τC (Q w)) (fun a b => (y (a.rev, b.rev)).1.2 w)) *
      fP S (fun v => localMatrixFourierTransform v (Φ v)) (fin y)
def IsGaussParameter (v : Pl K) (ω : (Fv K v)ˣ →* ℂˣ) (γ : (Fv K v)ˣ) : Prop :=
  ‖(γ : Fv K v)‖ = qv v ^ (-((localCharacterConductorExponent v ω : ℤ) + additiveConductorExponent v)) ∧ ∀ u : (Fv K v)ˣ, ‖(u : Fv K v) - 1‖ ^ 2 ≤ (qv v)⁻¹ ^ localCharacterConductorExponent v ω →
    (ω u : ℂ) = psi v (((u : Fv K v) - 1) / γ)
def fG (v : Pl K) (ω : (Fv K v)ˣ →* ℂˣ) (γ : (Fv K v)ˣ) (r : ℕ) (x : LocalMatrix₄ K v n) : ℂ := DetCharCongruenceIndicator v ω r x * psi v ((of x).trace / γ)
def gM (v : Pl K) (ω : (Fv K v)ˣ →* ℂˣ) (γ : (Fv K v)ˣ) (r n : ℕ) : ℂ := ∫ x, fG v ω γ r x ∂localMatrixHaarMeasure v n
def StabilityExactConstant : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (v : Pl k) (n : ℕ) (ρ : Rp (GLv (Fin n) v)) ω₀, 0 < n → ρ.Good →
  Generic ρ (psi v) → IsLocalCentralCharacter ρ ω₀ → ∃ N₀ : ℕ, ∀ (ω : (Fv k v)ˣ →* ℂˣ), Continuous ω → N₀ ≤ localCharacterConductorExponent v ω → ∃ γ, IsGaussParameter v ω γ ∧
    ∀ (ρ' : Rp (GLv (Fin 1) v)) P Pd ε (r : ℕ), 1 ≤ r → 2 * r ≤ localCharacterConductorExponent v ω →
    IsIsomorphicRep ρ' (twC (triv _) (ω.comp GeneralLinearGroup.det)) → HasPairLAndEpsilonFactors ρ ρ' (psi v) P Pd ε → P = 1 ∧ Pd = 1 ∧ ∀ s, ε s =
      ω₀ γ * (ω γ * (qv v : ℂ) ^ ((localCharacterConductorExponent v ω : ℂ) + (additiveConductorExponent v : ℂ) / 2) * gM v ω γ r 1) ^ n *
        (qv v : ℂ) ^ (-(((n : ℤ) * (localCharacterConductorExponent v ω + additiveConductorExponent v) : ℤ) * s))
def CongruenceTestFourierTransform : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (n : ℕ) (ω : (Fv K v)ˣ →* ℂˣ) γ (m r : ℕ), IsGaussParameter v ω γ →
  1 ≤ r → r ≤ m → m + r = localCharacterConductorExponent v ω → ∀ y : LocalMatrix₄ K v n, localMatrixFourierTransform v (DetCharCongruenceIndicator v ω m) y =
    if IsCongruentOneMatrix v r ((γ : Fv K v) • y) then (qv v : ℂ)⁻¹ ^ (m * n * n) * psi v (of y).trace else 0
def MatrixGaussSumEvaluation : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (n : ℕ) (ω : (Fv K v)ˣ →* ℂˣ) γ (m r : ℕ), IsGaussParameter v ω γ →
  Continuous ω → 1 ≤ r → r ≤ m → m + r = localCharacterConductorExponent v ω →
  (∀ x z : LocalMatrix₄ K v n, (∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ m) → fG v ω γ r (x + z) = fG v ω γ r x) ∧
  gM v ω γ r n = (qv v : ℂ) ^ (-((localCharacterConductorExponent v ω : ℂ) * n * (n - 1) / 2)) * gM v ω γ r 1 ^ n
end RankinSelbergTheory.GodementJacquetExactConstant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetExactConstant
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5 RankinSelbergTheory.GodementJacquetArchimedean
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL.Loc (cp)
theorem measureReal_mul_integral_comp_eq_mul_integral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [AddGroup X] [MeasurableAdd₂ X] [MeasurableNeg X]
    (ν : Measure X) [ν.IsAddLeftInvariant] [SFinite ν] (μ : Measure Y) [IsFiniteMeasure μ] {θ : Y → X} (mθ : Measurable θ)
    {B : Set X} (mB : MeasurableSet B) {F : X → ℂ} (iF : Integrable F ν) (hF : ∀ x, ∀ b ∈ B, F (x + b) = F x) {α : ℝ}
    (hα : ∀ x, F x ≠ 0 → μ.real {y | -θ y + x ∈ B} = α) : ν.real B * ∫ y, F (θ y) ∂μ = α * ∫ x, F x ∂ν := by
  have ms : Measurable fun p : Y × X => -θ p.1 + p.2 := (mθ.comp measurable_fst).neg.add measurable_snd
  have i : Integrable (Function.uncurry fun y x => (1 * F x) * B.indicator (fun _ => (1 : ℂ)) (-θ y + x)) (μ.prod ν) :=
    ((integrable_const (1 : ℂ)).mul_prod iF).mul_bdd (c := 1) ((measurable_const.indicator mB).comp ms).aestronglyMeasurable
      (.of_forall fun p => by unfold indicator; split_ifs <;> simp)
  have := integral_integral_swap i
  rw [← integral_const_mul, ← integral_const_mul]
  refine .trans (integral_congr_ae (.of_forall fun y => ?_)) (this.trans (integral_congr_ae (.of_forall fun x => ?_)))
  · beta_reduce
    rw [← integral_add_left_eq_self _ (θ y), show (fun x => 1 * F (θ y + x) * B.indicator (fun _ => (1 : ℂ)) (-θ y + (θ y + x))) =
      B.indicator fun _ => F (θ y) from funext fun x => by
        by_cases h : x ∈ B <;> simp [h, hF], integral_indicator_const _ mB, Complex.real_smul]
  · beta_reduce
    by_cases h : F x = 0
    · simp [h]
    have m : MeasurableSet {y | -θ y + x ∈ B} := (mθ.neg.add_const x) mB
    rw [integral_const_mul, show (fun y => B.indicator (fun _ => (1 : ℂ)) (-θ y + x)) =
      ({y | -θ y + x ∈ B} : Set Y).indicator fun _ => 1 from rfl, integral_indicator_const _ m, hα x h]
    simp [mul_comm]
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ex_lift (S : Finset (Pl K)) (g : ∀ v : Pl K, GLv (Fin n) v) :
    ∃ y : GF K n, (∀ v ∈ S, cp v y = g v) ∧ ∀ v ∉ S, cp v y = 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun v _ => map_one _⟩
  | insert v S hv ih =>
    obtain ⟨y, a, b⟩ := ih
    refine ⟨(finitePlaceEmbeddingGL v (g v) : G K n).2 * y, fun u hu => ?_, fun u hu => ?_⟩
    · rcases Finset.mem_insert.1 hu with rfl | e
      · rw [map_mul, Loc.cp_jF_snd, b _ hv, mul_one]
      · rw [map_mul, Loc.localComponent_finiteEmbedding_of_ne₂ (ne_of_mem_of_not_mem e hv), a u e, one_mul]
    · rw [Finset.mem_insert, not_or] at hu
      rw [map_mul, Loc.localComponent_finiteEmbedding_of_ne₂ hu.1, b u hu.2, one_mul]
theorem isCongruentOneMatrix_iff_mem_principalCongruenceSubgroup {v : Pl K} {m : ℕ} (hm : 1 ≤ m) {g : GLv (Fin n) v} : IsCongruentOneMatrix v m (fun a b => g.val a b) ↔ g ∈ PrincipalCongruenceSubgroupGL v (Fin n) m :=
  (mem_principalCongruenceSubgroupGL_pos hm).symm
theorem coset {v : Pl K} {m r : ℕ} (hr : 1 ≤ r) (h : r ≤ m) {x y : GLv (Fin n) v} (hx : x ∈ PrincipalCongruenceSubgroupGL v (Fin n) r) :
    x⁻¹ * y ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ↔ y ∈ PrincipalCongruenceSubgroupGL v (Fin n) r ∧ ∀ a b, ‖-y.val a b + x.val a b‖ ≤ (qv v)⁻¹ ^ m := by
  have k := mem_integralGLSubgroup.1 (principalCongruenceSubgroupGL_le₄ r hx)
  refine ⟨fun p => ⟨by simpa using mul_mem hx (principalCongruenceSubgroupGL_anti h p), fun a b => ?_⟩, fun p => (mem_principalCongruenceSubgroupGL_pos (by omega)).2 fun a b => ?_⟩
  · have := norm_mul_entry_le_nonarchimedean zero_le_one (LocalMatrixFourier.q0 v m) k.1 p.1 a b
    rw [mul_sub, ← Units.val_mul, mul_inv_cancel_left, mul_one, one_mul] at this
    rwa [← norm_neg, neg_add, neg_neg, ← sub_eq_add_neg]
  · have := norm_mul_entry_le_nonarchimedean (h := y.val - x.val) zero_le_one (LocalMatrixFourier.q0 v m) k.2 (fun a b => by
      have := p.2 a b
      rwa [← norm_neg, neg_add, neg_neg, ← sub_eq_add_neg] at this) a b
    rwa [mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, one_mul] at this
theorem conv [MeasurableSpace (GF K n)] [BorelSpace (GF K n)] (μf : Measure (GF K n)) [μf.IsHaarMeasure] (S : Finset (Pl K))
    {m r : Pl K → ℕ} (h : ∀ v ∈ S, 1 ≤ r v ∧ r v ≤ m v) (F : ∀ v : Pl K, LocalMatrix₄ K v n → ℂ) (h1 : ∀ v ∈ S, ∀ x, F v x ≠ 0 → IsCongruentOneMatrix v (r v) x)
    (h2 : ∀ v ∈ S, ∀ x z : LocalMatrix₄ K v n, (∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ m v) → F v (x + z) = F v x) :
    (∏ v ∈ S, (qv v : ℂ)⁻¹ ^ (m v * n * n)) * ∫ y in {y | inJ S r y}, ∏ v ∈ S, F v (fun a b => (cp v y).val a b) ∂μf =
      (μf {y | inJ S m y}).toReal * ∏ v ∈ S, ∫ x, F v x ∂localMatrixHaarMeasure v n := by
  have cJ := isCompact_setOf_inJ (n := n) fun v hv => (h v hv).1
  have : IsFiniteMeasure (μf.restrict {y | inJ S r y}) := isFiniteMeasure_restrict.2 cJ.measure_lt_top.ne
  have iF : ∀ v : S, Integrable (F v) (localMatrixHaarMeasure v.1 n) := fun v => Continuous.integrable_of_hasCompactSupport
    (IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [Metric.closedBall_mem_nhds x (pow_pos (inv_pos.2 (residueCard_pos₃ v.1)) (m v))] with y hy
      simpa using h2 v v.2 x (y - x) fun a b => ((norm_le_pi_norm ((y - x) a) b).trans (norm_le_pi_norm (y - x) a)).trans
        (mem_closedBall_iff_norm.1 hy)))
    (HasCompactSupport.intro isCompact_setOf_isCongruentOneMatrix fun x hx => by_contra fun e => hx (h1 v v.2 x e))
  have := measureReal_mul_integral_comp_eq_mul_integral (X := ∀ v : S, LocalMatrix₄ K v n) (Measure.pi fun v => localMatrixHaarMeasure v.1 n) (μf.restrict {y | inJ S r y})
    (θ := fun y v a b => (cp v.1 y).val a b) (CompatibilityTheory.measurable_pi_lambda _ fun v => Continuous.measurable (continuous_pi fun a =>
      continuous_pi fun b => (Units.continuous_val.comp (Loc.continuous_localComponent₂ v.1)).matrix_elem _ _))
    (B := univ.pi fun v => LocalHarmonicAnalysis.MirabolicRankinSelberg.MatrixNormBall v.1 n n (-(m v : ℤ))) (MeasurableSet.univ_pi fun v => (LocalHarmonicAnalysis.MirabolicRankinSelberg.isOpen_matrixNormBall _).measurableSet)
    (F := fun x => ∏ v, F v.1 (x v)) (Integrable.fintype_prod_dep iF)
    (fun x b hb => Finset.prod_congr rfl fun v _ => h2 v v.2 _ _ fun i j => LocalMatrixFourier.inv_residueCard_pow_eq_zpow v.1 _ ▸ hb v trivial i j)
    (α := (μf {y | inJ S m y}).toReal) fun x hx => by
      have p : ∀ v : S, IsCongruentOneMatrix v.1 (r v) (x v) := fun v => h1 v v.2 _ (Finset.prod_ne_zero_iff.1 hx v (Finset.mem_univ _))
      obtain ⟨t, t1, t2⟩ := ex_lift S fun v => if e : v ∈ S then
        GeneralLinearGroup.mkOfDetNeZero (of (x ⟨v, e⟩)) (det_ne_zero_and_norm_det_eq_one_of_isCongruentOneMatrix (h v e).1 (p ⟨v, e⟩)).1 else 1
      have t3 : ∀ v (e : v ∈ S) a b, (cp v t).val a b = x ⟨v, e⟩ a b := fun v e a b => by rw [t1 v e, dif_pos e]; rfl
      have t4 : ∀ v (e : v ∈ S), cp v t ∈ PrincipalCongruenceSubgroupGL v (Fin n) (r v) := fun v e =>
        (isCongruentOneMatrix_iff_mem_principalCongruenceSubgroup (h v e).1).1 fun a b => by simpa only [t3 v e] using p ⟨v, e⟩ a b
      rw [Measure.real, Measure.restrict_apply' cJ.measurableSet, ← measure_preimage_mul μf t⁻¹ {y | inJ S m y}]
      congr 2
      ext y
      have k := fun v e => (isCongruentOneMatrix_iff_mem_principalCongruenceSubgroup (g := cp v (t⁻¹ * y)) ((h v e).1.trans (h v e).2)).trans
        ((show _ ↔ (cp v t)⁻¹ * cp v y ∈ PrincipalCongruenceSubgroupGL v (Fin n) (m v) by rw [map_mul, map_inv]).trans
          (coset (y := cp v y) (h v e).1 (h v e).2 (t4 v e)))
      refine ⟨fun z => ⟨fun v e => (k v e).2 ⟨(isCongruentOneMatrix_iff_mem_principalCongruenceSubgroup (h v e).1).1 (z.2.1 v e), fun a b => ?_⟩, fun v e => ?_⟩,
        fun z => ⟨fun v _ a b => ?_, fun v e => (isCongruentOneMatrix_iff_mem_principalCongruenceSubgroup (h v e).1).2 ((k v e).1 (z.1 v e)).1, fun v e => ?_⟩⟩
      · rw [t3 v e, LocalMatrixFourier.inv_residueCard_pow_eq_zpow]; exact z.1 ⟨v, e⟩ trivial a b
      · rw [map_mul, map_inv, t2 v e, inv_one, one_mul]; exact z.2.2 v e
      · have := ((k v v.2).1 (z.1 v v.2)).2 a b
        rwa [t3 v v.2, LocalMatrixFourier.inv_residueCard_pow_eq_zpow] at this
      · have := z.2 v e
        rwa [map_mul, map_inv, t2 v e, inv_one, one_mul] at this
  rw [integral_fintype_prod_eq_prod, Measure.real, Measure.pi_pi, ENNReal.toReal_prod,
    Finset.prod_coe_sort S fun v => ∫ x, F v x ∂localMatrixHaarMeasure v n] at this
  rw [← this, ← Finset.prod_coe_sort S, Complex.ofReal_prod]
  refine congrArg₂ _ (Finset.prod_congr rfl fun v _ => ?_) (integral_congr_ae (.of_forall fun y =>
    (Finset.prod_coe_sort S fun v => F v fun a b => (cp v y).val a b).symm))
  rw [show localMatrixHaarMeasure v.1 n = LocalHarmonicAnalysis.MirabolicRankinSelberg.mM v.1 n n from rfl, LocalHarmonicAnalysis.MirabolicRankinSelberg.mM_Bx_eq_pow_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.isAddHaarMeasure_and_matrixNormBall_zero.2, mul_one,
    ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ _) _).le, ← Complex.ofReal_inv, ← Complex.ofReal_pow, LocalMatrixFourier.inv_residueCard_pow_eq_zpow]
  congr 2; push_cast; ring
end RankinSelbergTheory.GodementJacquetExactConstant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.gj1
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification WhittakerModels E5 RankinSelbergTheory.GodementJacquetArchimedean RankinSelbergTheory.GodementJacquetExactConstant
open RankinSelbergTheory.E1
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
open Complex (I Gammaℝ Gammaℂ)
variable {n : ℕ}
section g
variable {X : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
theorem integral_prod_prod_eq_pow (g : X → ℂ) : ∫ x : Fin n → Fin n → X, ∏ a, ∏ b, g (x a b) = (∫ t, g t) ^ (n * n) := by
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin n) (r : Fin n → X) => ∏ b, g (r b))]
  simp only [integral_fintype_prod_volume_eq_prod (fun (_ : Fin n) (t : X) => g t)]
  simp [pow_mul]
end g
theorem g1R : ∫ t : ℝ, Complex.exp (-((Real.pi : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2) = 1 := by
  have := integral_gaussian_complex (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  have p : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_self p, Complex.one_cpow] at this
  rw [← this]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp [← Complex.ofReal_pow, sq_abs]
theorem g1C : ∫ t : ℂ, Complex.exp (-((Real.pi : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2) = 1 := by
  have := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := ℂ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  have p : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_self p, Complex.one_cpow] at this
  exact this
theorem gsR {n : ℕ} : ∫ x : Mt ℝ n, gs Real.pi x = 1 := by
  simp only [gs_eq_prod_exp, Fintype.prod_prod_type]
  rw [integral_prod_prod_eq_pow (fun t : ℝ => Complex.exp (-((Real.pi : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2)), g1R, one_pow]
theorem gsC {n : ℕ} : ∫ x : Mt ℂ n, gs Real.pi x = 1 := by
  simp only [gs_eq_prod_exp, Fintype.prod_prod_type]
  rw [integral_prod_prod_eq_pow (fun t : ℂ => Complex.exp (-((Real.pi : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2)), g1C, one_pow]
theorem nI (k : ℕ) : ((-I) ^ k)⁻¹ = I ^ k := by rw [← inv_pow, inv_neg, Complex.inv_I, neg_neg]
theorem godementJacquet_real_exact (e : Fin n → ℕ) (u : Fin n → ℂ) : ∃ σ : ℝ, ∀ P : PP Unit n,
    GJs σ (volume : Measure (Mt ℝ n)) (fun i => chR (e i) (u i)) (PolynomialGaussian τR P) (fun s => ∏ i, Gammaℝ (s + u i + (e i % 2 : ℕ)))
      fun s => (∏ i, I ^ (e i % 2)) * ∏ i, Gammaℝ (1 - s - u i + (e i % 2 : ℕ)) := by
  obtain ⟨σ, s1, s2⟩ := ex_σ u
  refine ⟨σ, fun P => ?_⟩
  obtain ⟨m, z, l, hz, hl, H⟩ := godementJacquet_real_identity volume e u s1 s2 P
  have := godementJacquet_of_gamma_factorisation tauR volume P s1 hz hl H (differentiable_const 1) (fun s => (mul_one _).symm)
    (Γ₁' := fun s => (∏ i, ((-I) ^ (e i % 2))⁻¹) * ∏ i, Gammaℝ (1 - s - u i + (e i % 2 : ℕ))) fun s => by
      simp [dk, chR, Finset.prod_mul_distrib]
  convert this using 1
  funext s
  simp [gsR, dk, nI]
theorem cst (n : ℕ) : (((|((dk ℂ : ℝ) ^ Module.finrank ℝ (Mt ℂ n))⁻¹| : ℝ) : ℂ)) * ((2 : ℂ) ^ (n : ℂ)) ^ n = (2⁻¹ : ℂ) ^ (n * n) := by
  have f : Module.finrank ℝ (Mt ℂ n) = n * n + n * n := by
    simp [Module.finrank_pi_fintype]; ring
  have d : dk ℂ = 2 := by simp [dk]
  rw [f, d, abs_of_pos (by positivity), Complex.cpow_natCast]
  push_cast
  rw [pow_add, ← pow_mul, inv_pow]
  field_simp
theorem godementJacquet_complex_exact (k : Fin n → ℤ) (u : Fin n → ℂ) : ∃ σ : ℝ, ∀ P : PP Bool n,
    GJs σ (volume : Measure (Mt ℂ n)) (fun i => chC (k i) (u i)) (PolynomialGaussian τC P) (fun s => ∏ i, Gammaℂ (s + u i + ((k i).natAbs : ℂ) / 2))
      fun s => ((∏ i, I ^ (k i).natAbs) * (2⁻¹ : ℂ) ^ (n * n)) * ∏ i, Gammaℂ (1 - s - u i + ((k i).natAbs : ℂ) / 2) := by
  obtain ⟨σ, s1, s2⟩ := ex_σ u
  refine ⟨σ, fun P => ?_⟩
  obtain ⟨m, z, l, hz, hl, H⟩ := godementJacquet_complex_identity volume k u s1 s2 P
  have := godementJacquet_of_gamma_factorisation tauC volume P s1 hz hl H (h := fun s => ∏ i, Real.pi * 2 ^ (s + u i + ((k i).natAbs : ℂ) / 2 - 1))
    (Γ₁ := fun s => ∏ i, Gammaℂ (s + u i + ((k i).natAbs : ℂ) / 2))
    (Differentiable.fun_finsetProd fun i _ => (Differentiable.const_cpow (by fun_prop) (.inl two_ne_zero)).const_mul _)
    (fun s => by simp only [gammaReal_two_mul_eq_gammaComplex, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring)
    (Γ₁' := fun s => (∏ i, ((-I) ^ (k i).natAbs)⁻¹ * 2 ^ (n : ℂ)) * ∏ i, Gammaℂ (1 - s - u i + ((k i).natAbs : ℂ) / 2)) fun s => by
      rw [map_pow, ← inv_pow, ← Fin.prod_const]
      simp only [gammaReal_two_mul_eq_gammaComplex, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : (om ℂ (1 - s - (n + 1) / 2) ((dk ℂ : ℝ) : ℂ))⁻¹ * chC (k i) (u i) ((dk ℂ : ℝ) : ℂ) *
          2 ^ (1 - s - u i + ((k i).natAbs : ℂ) / 2 - 1) = 2 ^ (n : ℂ) * 2 ^ (s + u i + ((k i).natAbs : ℂ) / 2 - 1) := by
        rw [← Complex.cpow_add (n : ℂ) _ (two_ne_zero' ℂ)]
        simp only [om_apply₂, chC, dk, Complex.finrank_real_complex]
        simp [← Complex.cpow_neg, ← Complex.cpow_add _ _ (two_ne_zero' ℂ)]
        congr 1; ring
      linear_combination (((-I) ^ (k i).natAbs)⁻¹ * Real.pi * Gammaℂ (1 - s - u i + ((k i).natAbs : ℂ) / 2)) * this
  convert this using 1
  funext s
  rw [gsC, one_mul, ← mul_assoc]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [nI]
  rw [← cst n]; ring
end RankinSelbergTheory.gj1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.gj1
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification WhittakerModels E5 RankinSelbergTheory.GodementJacquetArchimedean RankinSelbergTheory.GodementJacquetExactConstant
open LocalHarmonicAnalysis.Lr.Z (Mt PP τR τC un measurable_un)
theorem archimedeanExactConstant_holds : ArchimedeanExactConstant := by
  intro K _ _ n π e u l z hn hu hI
  choose σR gR using fun w => godementJacquet_real_exact (e w) (u w)
  choose σC gC using fun w => godementJacquet_complex_exact (l w) (z w)
  obtain ⟨σ1, s1⟩ := (finite_range σR).bddAbove
  obtain ⟨σ2, s2⟩ := (finite_range σC).bddAbove
  refine ⟨max σ1 σ2, fun P Q => ?_⟩
  choose aR a1 a2 a3 a4 a5 using fun w => exists_localKernelIdentities (plR w) hu (fun i => LocalHarmonicAnalysis.Lr.C.qcR _ _) (hI.1 w) (gR w (P w))
  choose aC b1 b2 b3 b4 b5 using fun w => exists_localKernelIdentities (plC w) hu (fun i => LocalHarmonicAnalysis.Lr.C.qcC _ _) (hI.2 w) (gC w (Q w))
  have t1 : ∀ w, σR w ≤ max σ1 σ2 := fun w => (s1 ⟨w, rfl⟩).trans (le_max_left _ _)
  have t2 : ∀ w, σC w ≤ max σ1 σ2 := fun w => (s2 ⟨w, rfl⟩).trans (le_max_right _ _)
  refine ⟨fun s x => (∏ w, aR w s (x.1 w)) * ∏ w, aC w s (x.2 w), fun x =>
    (Differentiable.fun_finsetProd fun w _ => a1 w _).mul (Differentiable.fun_finsetProd fun w _ => b1 w _),
    fun s => (Integrable.fintype_prod fun w => a2 w s).mul_prod (Integrable.fintype_prod fun w => b2 w s), fun s₀ => ?_,
    fun s hs => (Integrable.fintype_prod fun w => (a4 w s ((t1 w).trans_lt hs)).1).mul_prod
      (Integrable.fintype_prod fun w => (b4 w s ((t2 w).trans_lt hs)).1),
    fun s hs => (Integrable.fintype_prod fun w => (a5 w s (by linarith [t1 w])).1).mul_prod
      (Integrable.fintype_prod fun w => (b5 w s (by linarith [t2 w])).1), fun φ hφ C hC y => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · choose c1 c2 c3 using fun w => a3 w s₀
    choose d1 d2 d3 using fun w => b3 w s₀
    refine ⟨fun x => (∏ w, c1 w (x.1 w)) * ∏ w, d1 w (x.2 w),
      (Integrable.fintype_prod c2).mul_prod (Integrable.fintype_prod d2), ?_⟩
    filter_upwards [eventually_all.2 c3, eventually_all.2 d3] with s p q x
    rw [norm_mul, norm_prod, norm_prod]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => p w _)
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => q w _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_nonneg fun w _ => (norm_nonneg _).trans (p w _))
  · have p := fun w => a4 w s ((t1 w).trans_lt hs)
    have q := fun w => b4 w s ((t2 w).trans_lt hs)
    refine (two (π.cont hφ) hC (fun w => (p w).1) (fun _ => measurable_un) (fun w => (a2 w s).const_mul _) (fun _ => measurable_un)
      (fun w => (q w).1) (fun _ => measurable_un) (fun w => (b2 w s).const_mul _) (fun _ => measurable_un)
      (fun w => (p w).2 φ hφ C hC) (fun w => (q w).2 φ hφ C hC) y).trans ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ArchimedeanPrincipalSeriesGammaFactor, E5.eI, Finset.prod_mul_distrib]; ring
  · have p := fun w => a5 w s (by linarith [t1 w])
    have q := fun w => b5 w s (by linarith [t2 w])
    refine (two (π.cont hφ) hC (fun w => (p w).1) (fun _ => measurable_starGL_un) (fun w => (a2 w s).const_mul _) (fun _ => measurable_un)
      (fun w => (q w).1) (fun _ => measurable_starGL_un) (fun w => (b2 w s).const_mul _) (fun _ => measurable_un)
      (fun w => (p w).2 φ hφ C hC) (fun w => (q w).2 φ hφ C hC) y).trans ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ArchimedeanPrincipalSeriesGammaFactor, E5.eI, archimedeanRootNumber, Finset.prod_mul_distrib, ← sub_eq_add_neg, Finset.prod_const, Finset.card_univ, pow_mul]; ring
end RankinSelbergTheory.gj1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.gj2
open RankinSelbergTheory.GodementJacquetTestFunction₂
open AutomorphicRepresentationsGL SymplecticTransfer
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
open RankinSelbergTheory.D (pf)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem aP_zero : E5.aP (K := K) (n := n) (fun _ => 1) (fun _ => 1) 0 = 1 := by
  have h1 : ∀ w, E1.PolynomialGaussian τR (1 : PP Unit n) (fun a b => ((0 : ArchimedeanRowVector K (Fin n × Fin n)) (a, b)).1 w) = 1 := fun w => by
    simp [E1.PolynomialGaussian, gs, qq]
  have h2 : ∀ w, E1.PolynomialGaussian τC (1 : PP Bool n) (fun a b => ((0 : ArchimedeanRowVector K (Fin n × Fin n)) (a, b)).2 w) = 1 := fun w => by
    simp [E1.PolynomialGaussian, gs, qq]
  simp only [E5.aP, h1, h2, Finset.prod_const_one, one_mul]
theorem key {c : ℝ} (h : ∀ f : RankinSelbergTheory.GodementJacquetTestFunction₂.InfinitePlaceMatrixSpace K n → ℂ, ∫ x, f (T x) ∂μI K (Fin n × Fin n) = c * ∫ p, f p ∂mW K n)
    (S : Finset (Pl K)) (hU : ∀ v ∉ S, SymplecticTransfer.Unram v (psi v)) :
    (c * c * (4⁻¹ : ℂ) ^ (n * n * Fintype.card (CP K))) * ∏ v ∈ S, (qv v : ℂ) ^ (E5.additiveConductorExponent v * n * n) = 1 := by
  let P1 : AutomorphicRepresentationsGL.RP K → PP Unit n := fun _ => 1
  let Q1 : CP K → PP Bool n := fun _ => 1
  let Φ0 : ∀ v : Pl K, E5.LocalMatrix₄ K v n → ℂ := fun v => bx v 0
  let Φ1 : ∀ v : Pl K, E5.LocalMatrix₄ K v n → ℂ := fun v => bx v (E5.additiveConductorExponent v)
  have h0 : ∀ v ∈ S, IsLocallyConstant (Φ0 v) ∧ HasCompactSupport (Φ0 v) := fun v _ => isLocallyConstant_bx v 0
  have h1 : ∀ v ∈ S, IsLocallyConstant (Φ1 v) ∧ HasCompactSupport (Φ1 v) := fun v _ => isLocallyConstant_bx v _
  obtain ⟨s, hs⟩ := exists_schwartzMap_eq_aP P1 Q1
  have e0 : E5.fP S Φ0 = pf (Pt S Φ0) := (funext (product_localMatrixFactor_eq S Φ0)).symm
  have e1 : E5.fP S Φ1 = pf (Pt S Φ1) := (funext (product_localMatrixFactor_eq S Φ1)).symm
  have sb : RapidDecayWithFourier (pureTensor₃ (E5.aP P1 Q1) (E5.fP S Φ0)) := by
    rw [e0, ← hs]; exact RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor s (RankinSelbergTheory.D.IsLocalBruhatFamily.finiteSchwartzBruhat_prod₂ (adm h0))
  have hh : (fun v => E5.localMatrixFourierTransform v (Φ0 v)) = Φ1 := funext fun v => funext fun y => fourier_matrixBoxIndicator_apply v y
  have f0 : Ff (E5.fP S Φ0) = E5.fP S Φ1 := funext fun y => by rw [e0, finiteAdelicFourierTransform_Pt h0 hU, hh]
  have z : ∀ v : Pl K, (fun a b => ev v ((0 : Fin n × Fin n → FiniteAdeles₄ K) (a, b))) = (0 : E5.LocalMatrix₄ K v n) := fun v => by
    ext a b; simp
  have f1 : Ff (E5.fP S Φ1) 0 = ∏ v ∈ S, (qv v : ℂ) ^ (E5.additiveConductorExponent v * n * n) := by
    rw [e1, finiteAdelicFourierTransform_Pt h1 hU, E5.fP]
    simp only [z]
    rw [if_pos (fun v _ a b => by simp), mul_one]
    exact Finset.prod_congr rfl fun v _ => fourier_matrixBoxIndicator_zero v _
  have p0 : E5.fP S Φ0 0 = 1 := by
    rw [E5.fP]
    simp only [z]
    rw [if_pos (fun v _ a b => by simp), mul_one]
    exact Finset.prod_eq_one fun v _ => if_pos fun a b => by simp
  obtain ⟨⟨hc, N, N0, hb⟩, _, N', N0', hb'⟩ := sb
  obtain ⟨C, hC⟩ := hb (nd K (Fin n × Fin n) + 1)
  obtain ⟨C', hC'⟩ := hb' (nd K (Fin n × Fin n) + 1)
  have := adelic_fourier_inversion hc hC hC' N0 N0' (lt_add_one _) 0
  rw [neg_zero, RankinSelbergTheory.D.fourier_pure_tensor, RankinSelbergTheory.D.fourier_pure_tensor] at this
  simp only [pureTensor₃] at this
  have i0 : inf (0 : AdelicRowVector K (Fin n × Fin n)) = 0 := rfl
  have j0 : fin (0 : AdelicRowVector K (Fin n × Fin n)) = 0 := rfl
  rw [i0, j0, f0, f1, p0, mul_one] at this
  rw [← FI_FI_aP_one_zero h]
  have a0 := aP_zero (K := K) (n := n)
  exact this.trans a0
theorem const {c : ℝ} (c0 : 0 < c) (h : ∀ f : RankinSelbergTheory.GodementJacquetTestFunction₂.InfinitePlaceMatrixSpace K n → ℂ, ∫ x, f (T x) ∂μI K (Fin n × Fin n) = c * ∫ p, f p ∂mW K n)
    (S : Finset (Pl K)) (hU : ∀ v ∉ S, SymplecticTransfer.Unram v (psi v)) :
    (c : ℂ) * ∏ v ∈ S, (qv v : ℂ) ^ ((E5.additiveConductorExponent v : ℂ) * n * n / 2) = 2 ^ (n * n * Fintype.card (CP K)) := by
  let R : Pl K → ℝ := fun v => qv v ^ ((E5.additiveConductorExponent v : ℝ) * n * n / 2)
  have R0 : ∀ v, 0 < R v := fun v => Real.rpow_pos_of_pos (residueCard_pos₃ v) _
  have Rc : ∀ v, (qv v : ℂ) ^ ((E5.additiveConductorExponent v : ℂ) * n * n / 2) = (R v : ℂ) := fun v => by
    simp only [R]
    rw [Complex.ofReal_cpow (residueCard_pos₃ v).le]
    push_cast; rfl
  have R2 : ∀ v, R v ^ 2 = qv v ^ (E5.additiveConductorExponent v * n * n) := fun v => by
    simp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (residueCard_pos₃ v).le, ← Real.rpow_intCast]
    congr 1
    push_cast; ring
  have k := key h S hU
  have k' : (c * c * (4⁻¹ : ℝ) ^ (n * n * Fintype.card (CP K))) * ∏ v ∈ S, qv v ^ (E5.additiveConductorExponent v * n * n) = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact k
  simp only [Rc]
  have A0 : 0 < ∏ v ∈ S, R v := Finset.prod_pos fun v _ => R0 v
  have A2 : (∏ v ∈ S, R v) ^ 2 = ∏ v ∈ S, qv v ^ (E5.additiveConductorExponent v * n * n) := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun v _ => R2 v
  rw [← A2] at k'
  have : c * ∏ v ∈ S, R v = 2 ^ (n * n * Fintype.card (CP K)) := by
    refine (sq_eq_sq₀ (mul_pos c0 A0).le (by positivity)).1 ?_
    have f : ∀ m : ℕ, (4⁻¹ : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2 = 1 := fun m => by
      rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num
    have g : (4⁻¹ : ℝ) ^ (n * n * Fintype.card (CP K)) ≠ 0 := by positivity
    refine mul_left_cancel₀ g ?_
    rw [f, ← k']; ring
  exact_mod_cast this
theorem globalTestFunctionExactConstant_holds : RankinSelbergTheory.GodementJacquetExactConstant.GlobalTestFunctionExactConstant := by
  intro K _ _ n
  obtain ⟨c, c0, h⟩ := int_T (K := K) (n := n)
  refine ⟨c, fun S hU => const c0 h S hU, fun P Q S Φ hΦ hU => ?_⟩
  obtain ⟨s, hs⟩ := exists_schwartzMap_eq_aP P Q
  have e : E5.fP S Φ = pf (Pt S Φ) := (funext (product_localMatrixFactor_eq S Φ)).symm
  refine ⟨?_, fun y => ?_⟩
  · rw [e, ← hs]; exact RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor s (RankinSelbergTheory.D.IsLocalBruhatFamily.finiteSchwartzBruhat_prod₂ (adm hΦ))
  · rw [RankinSelbergTheory.D.fourier_pure_tensor, pureTensor₃, FI_aP_eq_const_mul_prod_hat h, e, finiteAdelicFourierTransform_Pt hΦ hU]; rfl
end RankinSelbergTheory.gj2
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open WeilDeligneTheory hiding ind dg
open Matrix hiding zpow_neg zpow_neg_one zpow_mul zpow_add
open WeilDeligneTheory.F ClassFieldsTheory.H IsDedekindDomain NumberField Filter MeasureTheory WithZero SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja LocalCoefficients.Loc LocalCoefficients.Stab LocalCoefficients
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RankinSelbergTheory.gj3
open AutomorphicComparison (Rp GLv)
open RankinSelbergTheory.E5 (additiveConductorExponent localCharacterConductorExponent localMatrixHaarMeasure LocalMatrix₄ DetCharCongruenceIndicator IsCongruentOneMatrix dU)
open RankinSelbergTheory.GodementJacquetExactConstant (IsGaussParameter gM fG)
open RankinSelbergTheory.LocalMatrixFourier (norm_le_qv_zpow_iff_valued_le_exp norm_eq_one_iff_valued_eq_one cond_eq dpsi_eq_nPsi)
def e1 (x : Pt) : LocalMatrix₄ x.k x.v 1 ≃ₜ+ x.K where
  toFun y := y 0 0
  invFun t _ _ := t
  left_inv y := by
    funext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def m1 (x : Pt) : Measure x.K := (localMatrixHaarMeasure x.v 1).map (e1 x)
instance (x : Pt) : (m1 x).IsAddHaarMeasure := (e1 x).isAddHaarMeasure_map _
theorem int_m1 (x : Pt) (f : x.K → ℂ) : ∫ y, f y ∂m1 x = ∫ y, f (e1 x y) ∂localMatrixHaarMeasure x.v 1 :=
  (e1 x).toHomeomorph.measurableEmbedding.integral_map f
theorem m1_O (x : Pt) : m1 x x.O = 1 := by
  have hc : Measurable (e1 x : LocalMatrix₄ x.k x.v 1 → x.K) := (e1 x).continuous.measurable
  have ms : MeasurableSet x.O := by
    have : x.O = {y : x.K | ‖y‖ ≤ 1} := by
      ext y
      have := norm_le_qv_zpow_iff_valued_le_exp (k := x.k) (v := x.v) y 0
      simp only [zpow_zero, WithZero.exp_zero] at this
      exact this.symm
    rw [this]; exact (SymplecticTransfer.isOpen_int x.v).measurableSet
  rw [m1, Measure.map_apply hc ms, ← (RankinSelbergTheory.GodementJacquetTestFunction₂.matrixVolume_isAddHaarMeasure_and_unitBox_eq_one (n := 1) x.v).2]
  congr 1; ext y
  have := norm_le_qv_zpow_iff_valued_le_exp (k := x.k) (v := x.v) (y 0 0) 0
  simp only [zpow_zero, WithZero.exp_zero] at this
  simp only [Set.mem_preimage, Pt.O, Set.mem_ofPred_eq]
  constructor
  · intro h a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; exact this.2 h
  · intro h; exact this.1 (h 0 0)
theorem sd_m1 (x : Pt) {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) (f : x.K → ℂ) :
    ∫ y, f y ∂sd x ψ = ((x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2) : ℝ) * ∫ y, f (e1 x y) ∂localMatrixHaarMeasure x.v 1 := by
  obtain ⟨h1, h2⟩ := WeilGroupRankOne.psi.sd x ψ g
  have e := Measure.isAddLeftInvariant_eq_smul (sd x ψ) (m1 x)
  set c := Measure.addHaarScalarFactor (sd x ψ) (m1 x) with hc
  have : (c : ℝ) = (x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2) := by
    rw [← h2, e, Measure.real, Measure.smul_apply, m1_O]
    simp
  rw [← this, ← int_m1, e, integral_smul_nnreal_measure]
  simp [NNReal.smul_def]
theorem fU_e1_mul_psi_eq_fG (x : Pt) (ω : x.Kˣ →* ℂˣ) (γ : x.Kˣ) (r : ℕ) (r1 : 1 ≤ r) (y : LocalMatrix₄ x.k x.v 1) :
    fU ω r (e1 x y) * ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) (e1 x y / γ) : ℂ) = fG x.v ω γ r y := by
  have eU : U (r : ℤ) (e1 x y) ↔ IsCongruentOneMatrix x.v r y := by
    have := norm_le_qv_zpow_iff_valued_le_exp (k := x.k) (v := x.v) (y 0 0 - 1) (-(r : ℤ))
    rw [← RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow] at this
    refine Iff.trans this.symm ⟨fun h a b => ?_, fun h => ?_⟩
    · rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simpa using h
    · simpa using h 0 0
  have tr : (Matrix.of y).trace = y 0 0 := by simp [Matrix.trace]
  unfold fG DetCharCongruenceIndicator
  rw [tr]
  by_cases h : IsCongruentOneMatrix x.v r y
  · have u := eU.2 h
    have y0 : y 0 0 ≠ 0 := u.ne (by omega)
    have d : (Matrix.of y).det = y 0 0 := by simp
    have : dU y = Units.mk0 (y 0 0) y0 := by
      unfold dU
      rw [dif_pos (by rw [d]; exact y0)]
      exact Units.ext d
    rw [fU, if_pos u, if_pos h, this, cz, dif_neg (show e1 x y ≠ 0 from y0)]
    rfl
  · rw [fU, if_neg (fun a => h (eU.1 a)), if_neg h]; simp
theorem kap_gM (x : Pt) {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) (hψ : ψ = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) (ω : x.Kˣ →* ℂˣ) (γ : x.Kˣ)
    (r : ℕ) (r1 : 1 ≤ r) : kap (sd x ψ) ψ ω r γ = ((x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2) : ℝ) * gM x.v ω γ r 1 := by
  rw [kap, sd_m1 x g, gM]
  congr 2; funext y
  rw [hψ]; exact fU_e1_mul_psi_eq_fG x ω γ r r1 y
theorem tate_gM (x : Pt) (ω : x.Kˣ →* ℂˣ) (γ : x.Kˣ) (r : ℕ) (D : Dat (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) ω r γ) :
    tate x ω (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) (sd x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v)) =
      ω γ * (qv x.v : ℂ) ^ ((localCharacterConductorExponent x.v ω : ℂ) + (additiveConductorExponent x.v : ℂ) / 2) * gM x.v ω γ r 1 := by
  have m0 := D.m0
  have := (WeilGroupRankOne.psi.sd x _ D.g).1
  rw [tate_kap D, kap_gM x D.g rfl ω γ r m0, D.od, cond_eq, ← dpsi_eq_nPsi]
  have q0 : (qv x.v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ x.v
  have e1 : ((x.q : ℂ)) = (qv x.v : ℂ) := by
    rw [← residueCard_cast_eq]; simp
  have e2 : (((x.q : ℝ) ^ (-(additiveConductorExponent x.v : ℝ) / 2) : ℝ) : ℂ) = (qv x.v : ℂ) ^ (-(additiveConductorExponent x.v : ℂ) / 2) := by
    rw [residueCard_cast_eq, Complex.ofReal_cpow (residueCard_pos₃ x.v).le]
    push_cast; rfl
  rw [e2, e1, ← Complex.cpow_intCast]
  have e3 : (qv x.v : ℂ) ^ ((((localCharacterConductorExponent x.v ω : ℤ) + additiveConductorExponent x.v : ℤ)) : ℂ) * (qv x.v : ℂ) ^ (-(additiveConductorExponent x.v : ℂ) / 2) =
      (qv x.v : ℂ) ^ ((localCharacterConductorExponent x.v ω : ℂ) + (additiveConductorExponent x.v : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ q0]; congr 1; push_cast; ring
  rw [← e3]; ring
theorem isG_of_Gm (x : Pt) (ω : x.Kˣ →* ℂˣ) (γ : x.Kˣ) (h : IsAdditiveLinearisation (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) ω γ)
    (o : od γ = cond x ω + nPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v)) : IsGaussParameter x.v ω γ := by
  refine ⟨?_, fun u hu => h u ?_⟩
  · rw [norm_of_val x.v (k := -od γ), o, cond_eq, dpsi_eq_nPsi]
    exact completion_valued_eq_exp_neg_ord₂ γ
  · rw [cond_eq, ← map_pow]
    rw [← norm_pow, RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow] at hu
    exact (norm_le_qv_zpow_iff_valued_le_exp _ _).1 hu
end RankinSelbergTheory.gj3
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open WeilDeligneTheory hiding ind dg
open Matrix hiding zpow_neg zpow_neg_one zpow_mul zpow_add
open WeilDeligneTheory.F ClassFieldsTheory.H IsDedekindDomain NumberField Filter MeasureTheory WithZero SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja LocalCoefficients.Loc LocalCoefficients.Stab LocalCoefficients
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RankinSelbergTheory.gj3
open AutomorphicComparison (Rp GLv)
open RankinSelbergTheory.E5 (additiveConductorExponent localCharacterConductorExponent)
open RankinSelbergTheory.GodementJacquetExactConstant (IsGaussParameter gM fG)
open RankinSelbergTheory.LocalMatrixFourier (norm_le_qv_zpow_iff_valued_le_exp norm_eq_one_iff_valued_eq_one cond_eq dpsi_eq_nPsi cp tate_sh)
theorem eps_form (x : Pt) (n : ℕ) (ω₀ χ : x.Kˣ →* ℂˣ) (γ : x.Kˣ) (r : ℕ) (D : Dat (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) χ r γ) (s : ℂ) :
    ω₀ γ * tate x (χ * E.om x s) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) (sd x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v)) ^ n =
      ω₀ γ * (χ γ * (qv x.v : ℂ) ^ ((localCharacterConductorExponent x.v χ : ℂ) + (additiveConductorExponent x.v : ℂ) / 2) * gM x.v χ γ r 1) ^ n *
        (qv x.v : ℂ) ^ (-(((n : ℤ) * (localCharacterConductorExponent x.v χ + additiveConductorExponent x.v) : ℤ) * s)) := by
  have e : ((localCharacterConductorExponent x.v χ : ℤ) + additiveConductorExponent x.v) = cond x χ + nPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) := by rw [cond_eq, dpsi_eq_nPsi]
  rw [tate_sh D.c D.g s, tate_gM x χ γ r D, mul_pow, ← Complex.cpow_nat_mul, e]
  have : (n : ℂ) * -(((cond x χ + nPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) : ℤ) : ℂ) * s) =
      -((((n : ℤ) * (cond x χ + nPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v)) : ℤ) : ℂ) * s) := by push_cast; ring
  rw [this]; ring
theorem deepX2 (x : Pt) (j : ℕ) (ρ : Rp (GLv (Fin (j + 2)) x.v)) ω₀ (g : ρ.Good) (gn : Generic ρ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v))
    (c : IsLocalCentralCharacter ρ ω₀) : ∃ N₀ : ℕ, ∀ (ω : x.Kˣ →* ℂˣ), Continuous ω → N₀ ≤ localCharacterConductorExponent x.v ω → ∃ γ, IsGaussParameter x.v ω γ ∧
    ∀ (ρ' : Rp (GLv (Fin 1) x.v)) P Pd ε (r : ℕ), 1 ≤ r → 2 * r ≤ localCharacterConductorExponent x.v ω →
    IsIsomorphicRep ρ' (twC (triv _) (ω.comp GeneralLinearGroup.det)) → HasPairLAndEpsilonFactors ρ ρ' (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) P Pd ε → P = 1 ∧ Pd = 1 ∧ ∀ s, ε s =
      ω₀ γ * (ω γ * (qv x.v : ℂ) ^ ((localCharacterConductorExponent x.v ω : ℂ) + (additiveConductorExponent x.v : ℂ) / 2) * gM x.v ω γ r 1) ^ (j + 2) *
        (qv x.v : ℂ) ^ (-((((j + 2 : ℕ) : ℤ) * (localCharacterConductorExponent x.v ω + additiveConductorExponent x.v) : ℤ) * s)) := by
  have G : GoodPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) := ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont _, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne _⟩
  set ψ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v with hψ
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic G.1 G.2 g gn
  obtain ⟨m, hm, m0⟩ := ((eps_lt S c).and (eventually_gt_atTop 0)).exists
  obtain ⟨N, h1, h2, h5, h6⟩ := ((eventually_exists_zeta_quotient_of_conductor S (by omega)).and ((eventually_exists_zeta_quotient_of_conductor S.tilde_whittakerData (by omega)).and
    ((eventually_ge_atTop (2 * m)).and (eventually_ge_atTop (m - nPsi x ψ).toNat)))).exists
  refine ⟨N, fun χ cχ l0 => ?_⟩
  have l : N ≤ cond x χ := by rw [cond_eq]; exact l0
  obtain ⟨γ, hγ⟩ := (ClassFieldsTheory.stab x ψ _ χ G (WeilGroupRankOne.psi.sd x ψ G).1 cχ (by omega)).1
  have D : Dat ψ χ m γ := ⟨G, cχ, m0, by omega, hγ⟩
  refine ⟨γ, isG_of_Gm x χ γ hγ D.od, fun ρ' P Pd ε r r1 r2 i L => ?_⟩
  have A : ∀ P, GeneratesLFactorIdeal x.v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, Ψ = PsiJ ψ 0 W W'} P → P = 1 := fun P a => P_one a (by
    rintro _ ⟨W, b, W', d, rfl⟩
    obtain ⟨y, rfl⟩ := S.wh.1 b
    obtain ⟨z, rfl⟩ := (mem_whittaker_iff_eq_wf i).1 d
    rw [psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ (by omega : 1 ≤ j + 2)]
    simpa only [IJ_zero_eq_Wf, zero_mul, pow_zero, Complex.ofReal_one, one_mul] using h1 χ cχ l y z _)
  rcases L with ⟨-, a⟩ | ⟨l', -⟩ | ⟨l', -⟩
  rotate_left; omega; omega
  obtain rfl := A P a.1
  obtain rfl : Pd = 1 := P_one a.2.1 (by
    rintro _ ⟨W, b, W', d, rfl⟩
    obtain ⟨y, rfl⟩ := S.wh.1 b
    obtain ⟨z, rfl⟩ := (mem_whittaker_iff_eq_wf i).1 d
    rw [tilde_Wf, tilde_whittaker_eq_inv, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ (by omega : 1 ≤ j + 2)]
    simpa only [IJ_zero_eq_Wf, zero_mul, pow_zero, Complex.ofReal_one, one_mul] using
      h2 χ⁻¹ cχ.inv (cond_inv.symm ▸ l) y z _)
  have Dr : Dat ψ χ r γ := ⟨G, cχ, r1, by rw [cond_eq]; exact r2, hγ⟩
  exact ⟨rfl, rfl, fun s => (hm χ γ ρ' ε D (by rw [D.od]; omega) i a s).trans (eps_form x (j + 2) ω₀ χ γ r Dr s)⟩
theorem deepX1 (x : Pt) (ρ : Rp (GLv (Fin 1) x.v)) ω₀ (g : ρ.Good) (c : IsLocalCentralCharacter ρ ω₀) :
    ∃ N₀ : ℕ, ∀ (ω : x.Kˣ →* ℂˣ), Continuous ω → N₀ ≤ localCharacterConductorExponent x.v ω → ∃ γ, IsGaussParameter x.v ω γ ∧
    ∀ (ρ' : Rp (GLv (Fin 1) x.v)) P Pd ε (r : ℕ), 1 ≤ r → 2 * r ≤ localCharacterConductorExponent x.v ω →
    IsIsomorphicRep ρ' (twC (triv _) (ω.comp GeneralLinearGroup.det)) → HasPairLAndEpsilonFactors ρ ρ' (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) P Pd ε → P = 1 ∧ Pd = 1 ∧ ∀ s, ε s =
      ω₀ γ * (ω γ * (qv x.v : ℂ) ^ ((localCharacterConductorExponent x.v ω : ℂ) + (additiveConductorExponent x.v : ℂ) / 2) * gM x.v ω γ r 1) ^ 1 *
        (qv x.v : ℂ) ^ (-((((1 : ℕ) : ℤ) * (localCharacterConductorExponent x.v ω + additiveConductorExponent x.v) : ℤ) * s)) := by
  have G : GoodPsi x (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v) := ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont _, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne _⟩
  set ψ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v with hψ
  obtain ⟨cω, i⟩ := ch1_spec g
  obtain rfl : ω₀ = ch1 ρ := IsCharacterOfDet.uniq g (fun a y => by
    rw [show a = GeneralLinearGroup.scalar _ (dt a) from Units.ext (Matrix.ext fun p q => by
      simp [GeneralLinearGroup.scalar, Subsingleton.elim p 0, Subsingleton.elim q 0]), c, dt_scalar]; rfl) (sc_of i)
  refine ⟨2 * cond x (ch1 ρ) + 2, fun χ cχ l0 => ?_⟩
  have l : 2 * cond x (ch1 ρ) + 2 ≤ cond x χ := by rw [cond_eq x χ]; exact l0
  have := (WeilGroupRankOne.psi.sd x ψ G).1
  obtain ⟨γ, hγ⟩ := (ClassFieldsTheory.stab x ψ _ χ G (WeilGroupRankOne.psi.sd x ψ G).1 cχ (by omega)).1
  have T := ((ClassFieldsTheory.stab x ψ _ χ G (WeilGroupRankOne.psi.sd x ψ G).1 cχ (by omega)).2 γ hγ)
  have od := T.1
  obtain ⟨e0, t0⟩ := T.2 (ch1 ρ) cω (by omega)
  refine ⟨γ, isG_of_Gm x χ γ hγ od, fun ρ' P Pd ε r r1 r2 i' L => ?_⟩
  have c0 : cond x (ch1 ρ * χ) ≠ 0 := by omega
  have cc : Continuous ⇑(ch1 ρ * χ) := cω.mul cχ
  have L1 := linv (ω := ch1 ρ * χ) cc
  have L2 := linv (ω := (ch1 ρ * χ)⁻¹) cc.inv
  simp only [Loc.al, cond_inv, if_neg c0, zero_mul, sub_zero] at L1 L2
  obtain ⟨a, b⟩ := LocalCoefficients.tate11 x _ _ ρ ρ' ψ cω cχ (Lc.RIso.symm i) i' G
  have Dr : Dat ψ χ r γ := ⟨G, cχ, r1, by rw [cond_eq]; exact r2, hγ⟩
  refine ⟨ev_one fun s => (b P Pd ε L s).1.trans (L1 s), ev_one fun s => (b P Pd ε L s).2.1.trans (L2 s), fun s => ?_⟩
  have e : ((localCharacterConductorExponent x.v χ : ℤ) + additiveConductorExponent x.v) = cond x χ + nPsi x ψ := by rw [cond_eq, dpsi_eq_nPsi]
  rw [(b P Pd ε L s).2.2, LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 cc G, cp, e0, t0, tate_gM x χ γ r Dr, pow_one, e]
  have : ((cond x χ + nPsi x ψ : ℤ) : ℂ) * s = (((1 : ℕ) : ℤ) * (cond x χ + nPsi x ψ) : ℤ) * s := by push_cast; ring
  rw [this]
theorem stabilityExactConstant_holds : RankinSelbergTheory.GodementJacquetExactConstant.StabilityExactConstant := by
  intro k _ v n ρ ω₀ hn g G c
  match n, ρ, hn, g, G, c with
  | 1, ρ, _, g, G, c => exact deepX1 (ptV k v) ρ ω₀ g c
  | j + 2, ρ, _, g, G, c => exact deepX2 (ptV k v) j ρ ω₀ g G c
end RankinSelbergTheory.gj3
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.gj1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5 RankinSelbergTheory.GodementJacquetExactConstant RankinSelbergTheory.LocalMatrixFourier
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
def MatrixIdealBox (v : Pl K) (n m : ℕ) : Set (LocalMatrix₄ K v n) := {x | ∀ a b, ‖x a b‖ ≤ (qv v)⁻¹ ^ m}
theorem nu_pi (v : Pl K) : RankinSelbergTheory.GodementJacquetTestFunction₂.nu n v = Measure.pi fun _ => localFieldHaar v := by
  have h : Measure.pi (fun _ : RankinSelbergTheory.GodementJacquetTestFunction₂.MatrixEntryIndex₂ n => localFieldHaar v) {x | ‖x‖ ≤ 1} = 1 := by
    simpa [vec_ball_eq] using pi_box (v := v) (fun _ : RankinSelbergTheory.GodementJacquetTestFunction₂.MatrixEntryIndex₂ n => 0)
  exact addHaar_unique _ _ ((RankinSelbergTheory.GodementJacquetTestFunction₂.nu_O v).trans h.symm) (by simp [h]) (by simp [h])
theorem matrixIdealBox_eq (v : Pl K) (n m : ℕ) : MatrixIdealBox v n m = (RankinSelbergTheory.GodementJacquetTestFunction₂.cE (n := n) v) ⁻¹' {x | ∀ i, ‖x i‖ ≤ qv v ^ (-(m : ℤ))} := by
  ext x
  rw [← RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow]
  exact ⟨fun h i => h i.1 i.2, fun h a b => h (a, b)⟩
theorem measurable_cE (v : Pl K) (n : ℕ) : Measurable (RankinSelbergTheory.GodementJacquetTestFunction₂.cE (n := n) v : LocalMatrix₄ K v n → (RankinSelbergTheory.GodementJacquetTestFunction₂.MatrixEntryIndex₂ n → Fv K v)) :=
  (RankinSelbergTheory.GodementJacquetTestFunction₂.cE v).continuous.measurable
theorem measurableSet_norm_le_qv_zpow_box (v : Pl K) (n m : ℕ) : MeasurableSet {x : RankinSelbergTheory.GodementJacquetTestFunction₂.MatrixEntryIndex₂ n → Fv K v | ∀ i, ‖x i‖ ≤ qv v ^ (-(m : ℤ))} := by
  rw [← vec_ball_eq (zpow_pos (residueCard_pos₃ v) _).le]
  exact (vec_ball_open (zpow_pos (residueCard_pos₃ v) _)).measurableSet
theorem measurableSet_matrixIdealBox (v : Pl K) (n m : ℕ) : MeasurableSet (MatrixIdealBox v n m) := by
  rw [matrixIdealBox_eq]; exact measurable_cE v n (measurableSet_norm_le_qv_zpow_box v n m)
theorem localMatrixHaarMeasure_matrixIdealBox (v : Pl K) (n m : ℕ) : localMatrixHaarMeasure v n (MatrixIdealBox v n m) = ENNReal.ofReal ((qv v)⁻¹ ^ (m * n * n)) := by
  rw [matrixIdealBox_eq, ← Measure.map_apply (measurable_cE v n) (measurableSet_norm_le_qv_zpow_box v n m)]
  change RankinSelbergTheory.GodementJacquetTestFunction₂.nu n v _ = _
  rw [nu_pi, pi_box (v := v) (fun _ : RankinSelbergTheory.GodementJacquetTestFunction₂.MatrixEntryIndex₂ n => -(m : ℤ))]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow v (m * n * n)]
  congr 1
  push_cast; ring
def I1 (v : Pl K) (n : ℕ) : LocalMatrix₄ K v n := fun a b => (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b
theorem pr_I1_left_eq_trace (y : LocalMatrix₄ K v n) : pr (I1 v n) y = (of y).trace := by
  simp only [pr, I1, Matrix.trace, Matrix.diag, Matrix.one_apply, of_apply, ite_mul, one_mul, zero_mul]
  simp
theorem pr_I1_right_eq_trace (y : LocalMatrix₄ K v n) : pr y (I1 v n) = (of y).trace := by
  simp only [pr, I1, Matrix.trace, Matrix.diag, Matrix.one_apply, of_apply, mul_ite, mul_one, mul_zero]
  simp
theorem isCongruentOneMatrix_one_add_iff_mem_matrixIdealBox {m : ℕ} {z : LocalMatrix₄ K v n} : IsCongruentOneMatrix v m (I1 v n + z) ↔ z ∈ MatrixIdealBox v n m := by
  refine forall_congr' fun a => forall_congr' fun b => ?_
  simp [I1]
theorem of_I1 (z : LocalMatrix₄ K v n) : of (I1 v n + z) = 1 + of z := rfl
variable {ω : (Fv K v)ˣ →* ℂˣ} {γ : (Fv K v)ˣ} {m r : ℕ}
theorem g_ne (h : IsGaussParameter v ω γ) : (γ : Fv K v) ≠ 0 := Units.ne_zero _
theorem character_det_one_add_eq_psi_trace_div (h : IsGaussParameter v ω γ) (h1 : 1 ≤ r) (h2 : r ≤ m) (h3 : m + r = localCharacterConductorExponent v ω) {z : LocalMatrix₄ K v n} (hz : z ∈ MatrixIdealBox v n m) :
    (ω (dU (I1 v n + z)) : ℂ) = psi v ((of z).trace / γ) := by
  obtain ⟨e, e1, e2⟩ := exists_det_one_add_eq_one_add_trace_add m (of z) hz
  have hm : 1 ≤ m := h1.trans h2
  have lt := inv_qv_pow_lt_one v hm
  have le2 : (qv v)⁻¹ ^ (2 * m) ≤ (qv v)⁻¹ ^ m := inv_qv_pow_le_inv_qv_pow_of_le v (by omega)
  have T := tr_le m (of z) hz
  have dd : (of (I1 v n + z)).det = 1 + (of z).trace + e := by rw [of_I1, e1]
  have nb : ‖(of (I1 v n + z)).det - 1‖ ≤ (qv v)⁻¹ ^ m := by
    rw [dd, show 1 + (of z).trace + e - 1 = (of z).trace + e by ring]
    exact nonarch_norm_add_le_of_le T (e2.trans le2)
  obtain ⟨b0, -⟩ := ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (nb.trans_lt lt)
  have dv : (dU (I1 v n + z) : Fv K v) = (of (I1 v n + z)).det := by simp [dU, b0]
  have := h.2 (dU (I1 v n + z)) (by
    rw [dv]
    calc ‖(of (I1 v n + z)).det - 1‖ ^ 2 ≤ ((qv v)⁻¹ ^ m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nb 2
      _ = (qv v)⁻¹ ^ (2 * m) := by rw [← pow_mul, mul_comm]
      _ ≤ (qv v)⁻¹ ^ localCharacterConductorExponent v ω := inv_qv_pow_le_inv_qv_pow_of_le v (by omega))
  rw [this, dv, dd, show 1 + (of z).trace + e - 1 = (of z).trace + e by ring, add_div, AddChar.map_add_eq_mul, Circle.coe_mul]
  have g0 := g_ne h
  have : psi v (e / γ) = 1 := (psi_eq_one_of_norm_le_dpsi_and_exists_ne_one v).1 _ (by
    rw [norm_div, h.1, div_le_iff₀ (zpow_pos (residueCard_pos₃ v) _), ← zpow_add₀ (residueCard_ne_zero₄ v)]
    refine e2.trans ?_
    rw [RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow, ← h3]
    refine zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le ?_
    push_cast; omega)
  rw [this]; simp
theorem w_le (h : IsGaussParameter v ω γ) (h3 : m + r = localCharacterConductorExponent v ω) (y : LocalMatrix₄ K v n) (a b) :
    ‖y a b - I1 v n a b / γ‖ ≤ qv v ^ (additiveConductorExponent v + m) ↔
      ‖((γ : Fv K v) • y) a b - (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b‖ ≤ (qv v)⁻¹ ^ r := by
  have g0 := g_ne h
  have e : y a b - I1 v n a b / γ = (((γ : Fv K v) • y) a b - (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b) / γ := by
    simp only [I1, Pi.smul_apply, smul_eq_mul]; field_simp
  rw [e, norm_div, h.1, RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow, div_le_iff₀ (zpow_pos (residueCard_pos₃ v) _), ← zpow_add₀ (residueCard_ne_zero₄ v),
    show additiveConductorExponent v + (m : ℤ) + -((localCharacterConductorExponent v ω : ℤ) + additiveConductorExponent v) = -(r : ℤ) by omega]
theorem pr_sub_one_div_eq_sub_trace_div (z y : LocalMatrix₄ K v n) (g : Fv K v) : pr z (fun a b => y a b - I1 v n a b / g) = pr z y - (of z).trace / g := by
  rw [← pr_I1_right_eq_trace, pr, pr, pr, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring
theorem add_mem_Bx_iff {m : ℕ} {z s : LocalMatrix₄ K v n} (hs : s ∈ MatrixIdealBox v n m) : z + s ∈ MatrixIdealBox v n m ↔ z ∈ MatrixIdealBox v n m := by
  rw [← isCongruentOneMatrix_one_add_iff_mem_matrixIdealBox, ← isCongruentOneMatrix_one_add_iff_mem_matrixIdealBox, ← add_assoc]
  exact isCongruentOneMatrix_add_iff hs
theorem congruenceTestFourierTransform_holds : CongruenceTestFourierTransform := by
  intro K _ _ v n ω γ m r h h1 h2 h3 y
  set w : LocalMatrix₄ K v n := fun a b => y a b - I1 v n a b / γ with hw
  let G : LocalMatrix₄ K v n → ℂ := (MatrixIdealBox v n m).indicator fun z => (psi v (pr z w) : ℂ)
  have e1 : localMatrixFourierTransform v (DetCharCongruenceIndicator v ω m) y = psi v (of y).trace * ∫ z, G z ∂localMatrixHaarMeasure v n := by
    rw [RankinSelbergTheory.GodementJacquetArchimedean.hat_eq, ← integral_add_left_eq_self _ (I1 v n), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ MatrixIdealBox v n m
    · have a := character_det_one_add_eq_psi_trace_div h h1 h2 h3 hz
      simp only [DetCharCongruenceIndicator, if_pos (isCongruentOneMatrix_one_add_iff_mem_matrixIdealBox.2 hz), G, Set.indicator_of_mem hz, pr_add_left₂, pr_I1_left_eq_trace, hw, pr_sub_one_div_eq_sub_trace_div, AddChar.map_add_eq_mul,
        AddChar.map_sub_eq_div, Circle.coe_mul, Circle.coe_div, Units.val_inv_eq_inv_val, a]
      rw [div_eq_mul_inv]; ring
    · simp [DetCharCongruenceIndicator, if_neg (fun e => hz (isCongruentOneMatrix_one_add_iff_mem_matrixIdealBox.1 e)), G, Set.indicator_of_notMem hz]
  by_cases hy : IsCongruentOneMatrix v r ((γ : Fv K v) • y)
  · rw [if_pos hy, e1]
    have wl := fun a b => (w_le h h3 y a b).2 (hy a b)
    have : G = (MatrixIdealBox v n m).indicator fun _ => (1 : ℂ) := by
      refine Set.indicator_congr fun z hz => ?_
      have : psi v (pr z w) = 1 := (psi_eq_one_of_norm_le_dpsi_and_exists_ne_one v).1 _ (nonarch_norm_sum_le_of_le _ _ (zpow_pos (residueCard_pos₃ v) _).le fun a _ =>
        nonarch_norm_sum_le_of_le _ _ (zpow_pos (residueCard_pos₃ v) _).le fun b _ => by
          rw [norm_mul]
          refine (mul_le_mul (hz a b) (wl a b) (norm_nonneg _) (q0 v m)).trans (le_of_eq ?_)
          rw [RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow, ← zpow_add₀ (residueCard_ne_zero₄ v)]
          congr 1; ring)
      simp [this]
    rw [this, integral_indicator_const _ (measurableSet_matrixIdealBox v n m), Measure.real, localMatrixHaarMeasure_matrixIdealBox,
      ENNReal.toReal_ofReal (pow_pos (inv_pos.2 (residueCard_pos₃ v)) _).le]
    simp [mul_comm]
  · rw [if_neg hy, e1]
    obtain ⟨a, b, hab⟩ : ∃ a b, ¬ ‖((γ : Fv K v) • y) a b - (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b‖ ≤ (qv v)⁻¹ ^ r := by
      simpa [IsCongruentOneMatrix] using hy
    have : ¬ ‖w a b‖ ≤ qv v ^ (additiveConductorExponent v + m) := fun e => hab ((w_le h h3 y a b).1 e)
    obtain ⟨t, ht, k⟩ : ∃ t : Fv K v, ‖t‖ ≤ qv v ^ (-(m : ℤ)) ∧ psi v (t * w a b) ≠ 1 := by
      by_contra! c
      exact this (up_le _ m c)
    have st : sg a b t ∈ MatrixIdealBox v n m := norm_sg_apply_le a b (q0 v m) (by rw [RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow]; exact ht)
    have I := integral_add_right_eq_self (μ := localMatrixHaarMeasure v n) G (sg a b t)
    have sh : ∀ z, G (z + sg a b t) = psi v (t * w a b) * G z := fun z => by
      by_cases hz : z ∈ MatrixIdealBox v n m
      · simp only [G, Set.indicator_of_mem hz, Set.indicator_of_mem ((add_mem_Bx_iff st).2 hz), pr_add_left₂, pr_sg_eq_mul_apply, AddChar.map_add_eq_mul,
          Circle.coe_mul]
        ring
      · simp only [G, Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun e => hz ((add_mem_Bx_iff st).1 e)), mul_zero]
    simp only [sh, integral_const_mul] at I
    have z0 : ∫ z, G z ∂localMatrixHaarMeasure v n = 0 := by
      by_contra c
      exact k (Circle.ext (by simpa using (mul_eq_right₀ c).1 I))
    rw [z0, mul_zero]
end RankinSelbergTheory.gj1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetMatrixShift
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5 RankinSelbergTheory.GodementJacquetExactConstant RankinSelbergTheory.LocalMatrixFourier RankinSelbergTheory.GodementJacquetArchimedean
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem inv_ent {r : ℕ} (hr : 1 ≤ r) {x : LocalMatrix₄ K v n} (hx : IsCongruentOneMatrix v r x) :
    ∃ w : Matrix (Fin n) (Fin n) (Fv K v), of x * w = 1 ∧
      ∀ a b, ‖(w - 1 : Matrix (Fin n) (Fin n) (Fv K v)) a b‖ ≤ (qv v)⁻¹ ^ r := by
  have d0 := (det_ne_zero_and_norm_det_eq_one_of_isCongruentOneMatrix hr hx).1
  let X : Matrix (Fin n) (Fin n) (Fv K v) := of x
  let w := X⁻¹
  have hw : X * w = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 d0)
  refine ⟨w, hw, ?_⟩
  let y : Matrix (Fin n) (Fin n) (Fv K v) := X - 1
  have hy : ∀ a b, ‖y a b‖ ≤ (qv v)⁻¹ ^ r := hx
  have e : w - 1 = -(y * w) := by
    have : w + y * w = 1 := by
      have : X = 1 + y := by simp [y]
      rw [this, add_mul, one_mul] at hw; exact hw
    rw [← this]; abel
  let M : ℝ := ‖(fun a b => w a b : LocalMatrix₄ K v n)‖
  have M0 : 0 ≤ M := norm_nonneg _
  have ent : ∀ a b, ‖w a b‖ ≤ M := fun a b =>
    (norm_le_pi_norm (fun b => w a b) b).trans (norm_le_pi_norm (fun a b => w a b : LocalMatrix₄ K v n) a)
  have s1 : ∀ a b, ‖(w - 1 : Matrix (Fin n) (Fin n) (Fv K v)) a b‖ ≤ (qv v)⁻¹ ^ r * M := fun a b => by
    rw [e, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
    refine nonarch_norm_sum_le_of_le _ _ (mul_nonneg (q0 v r) M0) fun c _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hy a c) (ent c b) (norm_nonneg _) (q0 v r)
  have lt := inv_qv_pow_lt_one v hr
  have M1 : M ≤ 1 := by
    by_contra! c
    have b : M ≤ max 1 ((qv v)⁻¹ ^ r * M) := by
      refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)).2 fun a =>
        (pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)).2 fun b => ?_
      have : w a b = (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b + (w - 1 : Matrix (Fin n) (Fin n) (Fv K v)) a b := by
        simp
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (s1 a b))
      by_cases ab : a = b <;> simp [Matrix.one_apply, ab]
    rcases le_max_iff.1 b with b | b
    · linarith
    · nlinarith
  exact fun a b => (s1 a b).trans (mul_le_of_le_one_right (q0 v r) M1)
theorem det_shift {r m : ℕ} (hr : 1 ≤ r) (hm : r ≤ m) {x z : LocalMatrix₄ K v n} (hx : IsCongruentOneMatrix v r x)
    (hz : ∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ m) :
    ∃ e, (of (x + z)).det = (of x).det * (1 + (of z).trace + e) ∧ ‖e‖ ≤ (qv v)⁻¹ ^ (m + r) := by
  obtain ⟨w, hw, hw1⟩ := inv_ent hr hx
  let Z : Matrix (Fin n) (Fin n) (Fv K v) := of z
  have hq : (qv v)⁻¹ ^ r ≤ 1 := (inv_qv_pow_lt_one v hr).le
  have e0 : of (x + z) = of x * (1 + w * Z) := by
    rw [mul_add, mul_one, ← mul_assoc, hw, one_mul]; rfl
  have hd : ∀ a b, ‖((w - 1) * Z) a b‖ ≤ (qv v)⁻¹ ^ (m + r) := fun a b => by
    rw [Matrix.mul_apply]
    refine nonarch_norm_sum_le_of_le _ _ (q0 v _) fun c _ => ?_
    rw [norm_mul, add_comm, pow_add]
    exact mul_le_mul (hw1 a c) (hz c b) (norm_nonneg _) (q0 v r)
  have hwz : ∀ a b, ‖(w * Z) a b‖ ≤ (qv v)⁻¹ ^ m := fun a b => by
    have : w * Z = (w - 1) * Z + Z := by rw [sub_mul, one_mul]; abel
    rw [this]
    refine nonarch_norm_add_le_of_le ((hd a b).trans (inv_qv_pow_le_inv_qv_pow_of_le v (by omega))) (hz a b)
  obtain ⟨e1, a1, a2⟩ := exists_det_one_add_eq_one_add_trace_add m (w * Z) hwz
  refine ⟨(((w - 1) * Z).trace) + e1, ?_, ?_⟩
  · rw [e0, Matrix.det_mul, a1]
    congr 1
    have : (w * Z).trace = Z.trace + ((w - 1) * Z).trace := by
      rw [sub_mul, one_mul, Matrix.trace_sub]; ring
    rw [this]; ring
  · exact nonarch_norm_add_le_of_le (tr_le _ _ hd) (a2.trans (inv_qv_pow_le_inv_qv_pow_of_le v (by omega)))
theorem character_det_add_eq_mul_psi_trace_div {ω : (Fv K v)ˣ →* ℂˣ} {γ : (Fv K v)ˣ} {r m : ℕ} (hG : IsGaussParameter v ω γ) (hr : 1 ≤ r) (hm : r ≤ m)
    (hN : m + r = localCharacterConductorExponent v ω) {x z : LocalMatrix₄ K v n} (hx : IsCongruentOneMatrix v r x) (hz : ∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ m) :
    ((ω (dU (x + z)) : ℂˣ) : ℂ) = (ω (dU x) : ℂˣ) * psi v ((of z).trace / γ) := by
  obtain ⟨e, de, he⟩ := det_shift hr hm hx hz
  have hz' : ∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ r := fun a b => (hz a b).trans (inv_qv_pow_le_inv_qv_pow_of_le v hm)
  have hxz := (isCongruentOneMatrix_add_iff hz').2 hx
  have d1 := (det_ne_zero_and_norm_det_eq_one_of_isCongruentOneMatrix hr hx).1
  have d2 := (det_ne_zero_and_norm_det_eq_one_of_isCongruentOneMatrix hr hxz).1
  set T := (of z).trace
  have u0 : 1 + T + e ≠ 0 := fun c => d2 (by rw [de, c, mul_zero])
  let u : (Fv K v)ˣ := Units.mk0 _ u0
  have hU : dU (x + z) = dU x * u := Units.ext (by
    rw [Units.val_mul, coe_dU_eq_det d2, coe_dU_eq_det d1, de]; rfl)
  have hT : ‖T‖ ≤ (qv v)⁻¹ ^ m := tr_le m _ hz
  have hu : ‖(u : Fv K v) - 1‖ ≤ (qv v)⁻¹ ^ m := by
    change ‖1 + T + e - 1‖ ≤ _
    rw [show 1 + T + e - 1 = T + e by ring]
    exact nonarch_norm_add_le_of_le hT (he.trans (inv_qv_pow_le_inv_qv_pow_of_le v (by omega)))
  have hu2 : ‖(u : Fv K v) - 1‖ ^ 2 ≤ (qv v)⁻¹ ^ localCharacterConductorExponent v ω := by
    rw [← hN]
    calc ‖(u : Fv K v) - 1‖ ^ 2 ≤ ((qv v)⁻¹ ^ m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      _ = (qv v)⁻¹ ^ (m + m) := by rw [← pow_mul, mul_two]
      _ ≤ _ := inv_qv_pow_le_inv_qv_pow_of_le v (by omega)
  have g0 : (γ : Fv K v) ≠ 0 := γ.ne_zero
  have hpe : psi v (e / γ) = 1 := by
    refine (psi_eq_one_of_norm_le_dpsi_and_exists_ne_one v).1 _ ?_
    rw [norm_div, hG.1, div_le_iff₀ (zpow_pos (residueCard_pos₃ v) _), ← zpow_add₀ (residueCard_ne_zero₄ v)]
    refine he.trans (le_of_eq ?_)
    rw [RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow, ← hN]; congr 1; push_cast; ring
  have hw : ((ω u : ℂˣ) : ℂ) = psi v (T / γ) := by
    rw [hG.2 u hu2]
    have : ((u : Fv K v) - 1) / γ = T / γ + e / γ := by
      change (1 + T + e - 1) / _ = _
      ring
    rw [this, AddChar.map_add_eq_mul, hpe, mul_one]
  rw [hU, map_mul, Units.val_mul, hw]
theorem fG_add_eq_of_norm_le {ω : (Fv K v)ˣ →* ℂˣ} {γ : (Fv K v)ˣ} {r m : ℕ} (hG : IsGaussParameter v ω γ) (hr : 1 ≤ r) (hm : r ≤ m)
    (hN : m + r = localCharacterConductorExponent v ω) (x z : LocalMatrix₄ K v n) (hz : ∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ m) :
    fG v ω γ r (x + z) = fG v ω γ r x := by
  have hz' : ∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ r := fun a b => (hz a b).trans (inv_qv_pow_le_inv_qv_pow_of_le v hm)
  have e := isCongruentOneMatrix_add_iff (x := x) hz'
  by_cases hx : IsCongruentOneMatrix v r x
  · rw [fG, fG, DetCharCongruenceIndicator, DetCharCongruenceIndicator, if_pos (e.2 hx), if_pos hx, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, character_det_add_eq_mul_psi_trace_div hG hr hm hN hx hz]
    have : (of (x + z)).trace = (of x).trace + (of z).trace := Matrix.trace_add _ _
    rw [this, add_div, AddChar.map_add_eq_mul, Circle.coe_mul]
    have p0 : ((psi v ((of z).trace / γ) : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have o0 : ((ω (dU x) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    field_simp
  · rw [fG, fG, DetCharCongruenceIndicator, DetCharCongruenceIndicator, if_neg (fun h => hx (e.1 h)), if_neg hx, zero_mul, zero_mul]
end RankinSelbergTheory.GodementJacquetMatrixShift
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetMatrixShift
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5 RankinSelbergTheory.GodementJacquetExactConstant RankinSelbergTheory.LocalMatrixFourier RankinSelbergTheory.GodementJacquetArchimedean
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
def E (d : Fv K v) (y : Fin n → Fv K v × Fv K v) (A : LocalMatrix₄ K v n) : LocalMatrix₄ K v (n + 1) := fun a b =>
  Fin.lastCases (motive := fun _ => Fv K v) (Fin.lastCases (motive := fun _ => Fv K v) d (fun j => (y j).1) b)
    (fun i => Fin.lastCases (motive := fun _ => Fv K v) (y i).2 (fun j => A i j) b) a
@[simp] theorem E_last_last (d : Fv K v) (y : Fin n → Fv K v × Fv K v) (A : LocalMatrix₄ K v n) : E d y A (Fin.last n) (Fin.last n) = d := by simp [E]
@[simp] theorem E_lc (d : Fv K v) (y : Fin n → Fv K v × Fv K v) (A : LocalMatrix₄ K v n) (j : Fin n) :
    E d y A (Fin.last n) j.castSucc = (y j).1 := by simp [E]
@[simp] theorem E_cl (d : Fv K v) (y : Fin n → Fv K v × Fv K v) (A : LocalMatrix₄ K v n) (i : Fin n) :
    E d y A i.castSucc (Fin.last n) = (y i).2 := by simp [E]
@[simp] theorem E_cc (d : Fv K v) (y : Fin n → Fv K v × Fv K v) (A : LocalMatrix₄ K v n) (i j : Fin n) :
    E d y A i.castSucc j.castSucc = A i j := by simp [E]
def eE (v : Pl K) (n : ℕ) : (Fv K v × ((Fin n → Fv K v × Fv K v) × LocalMatrix₄ K v n)) ≃ₜ+ LocalMatrix₄ K v (n + 1) where
  toFun p := E p.1 p.2.1 p.2.2
  invFun x := (x (Fin.last n) (Fin.last n), (fun i => (x (Fin.last n) i.castSucc, x i.castSucc (Fin.last n))),
    fun i j => x i.castSucc j.castSucc)
  left_inv p := by simp
  right_inv x := by
    funext a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp
  map_add' p p' := by
    funext a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp
  continuous_toFun := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp <;> fun_prop
  continuous_invFun := by fun_prop
def mu (v : Pl K) (n : ℕ) : Measure (Fv K v × ((Fin n → Fv K v × Fv K v) × LocalMatrix₄ K v n)) :=
  (localFieldHaar v).prod ((Measure.pi fun _ => (localFieldHaar v).prod (localFieldHaar v)).prod (localMatrixHaarMeasure v n))
instance : SigmaFinite (Measure.pi fun _ : Fin n => (localFieldHaar v).prod (localFieldHaar v)) := Measure.pi.sigmaFinite _
instance : (Measure.pi fun _ : Fin n => (localFieldHaar v).prod (localFieldHaar v)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
instance : (mu v n).IsAddHaarMeasure := by
  unfold mu
  have h0 : (localMatrixHaarMeasure v n).IsAddHaarMeasure := inferInstance
  have h1 : SFinite (localMatrixHaarMeasure v n) := inferInstance
  have h4 : ((Measure.pi fun _ : Fin n => (localFieldHaar v).prod (localFieldHaar v)).prod (localMatrixHaarMeasure v n)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _
theorem box_meas (n : ℕ) : MeasurableSet {x : LocalMatrix₄ K v n | ∀ a b, ‖x a b‖ ≤ 1} := by
  rw [RankinSelbergTheory.GodementJacquetTestFunction₂.B_eq]
  exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => SymplecticTransfer.isCompact_int v).measurableSet
theorem mu_map : (mu v n).map (eE v n) = localMatrixHaarMeasure v (n + 1) := by
  have := (eE v n).isAddHaarMeasure_map (mu v n)
  have hB : (eE v n) ⁻¹' {x | ∀ a b, ‖x a b‖ ≤ 1} = {x | ‖x‖ ≤ 1} ×ˢ ((Set.pi univ fun _ => {x | ‖x‖ ≤ 1} ×ˢ {x | ‖x‖ ≤ 1}) ×ˢ {x | ∀ a b, ‖x a b‖ ≤ 1}) := by
    ext ⟨d, y, A⟩
    change (∀ a b, ‖E d y A a b‖ ≤ 1) ↔ ‖d‖ ≤ 1 ∧ (∀ i ∈ univ, ‖(y i).1‖ ≤ 1 ∧ ‖(y i).2‖ ≤ 1) ∧ ∀ a b, ‖A a b‖ ≤ 1
    refine ⟨fun h => ⟨?_, fun i _ => ⟨?_, ?_⟩, fun a b => ?_⟩, fun ⟨h1, h2, h3⟩ a b => ?_⟩
    · have := h (Fin.last n) (Fin.last n); rwa [E_last_last] at this
    · have := h (Fin.last n) i.castSucc; rwa [E_lc] at this
    · have := h i.castSucc (Fin.last n); rwa [E_cl] at this
    · have := h a.castSucc b.castSucc; rwa [E_cc] at this
    · induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rwa [E_last_last]
        | cast j => rw [E_lc]; exact (h2 j (mem_univ _)).1
      | cast i =>
        induction b using Fin.lastCases with
        | last => rw [E_cl]; exact (h2 i (mem_univ _)).2
        | cast j => rw [E_cc]; exact h3 i j
  have h1 : (mu v n).map (eE v n) {x | ∀ a b, ‖x a b‖ ≤ 1} = 1 := by
    rw [Measure.map_apply (map_continuous (eE v n)).measurable (box_meas _), hB, mu, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
    simp only [Measure.prod_prod, localVolume_unitBall, (RankinSelbergTheory.GodementJacquetTestFunction₂.matrixVolume_isAddHaarMeasure_and_unitBox_eq_one v).2, mul_one, Finset.prod_const_one]
  have h2 := (RankinSelbergTheory.GodementJacquetTestFunction₂.matrixVolume_isAddHaarMeasure_and_unitBox_eq_one (n := n + 1) v).2
  exact addHaar_unique _ _ (h1.trans h2.symm) (by rw [h2]; exact one_ne_zero) (by rw [h2]; exact ENNReal.one_ne_top)
def S (d : Fv K v) (y : Fin n → Fv K v × Fv K v) : LocalMatrix₄ K v n := fun i j => (y i).2 * (y j).1 / d
theorem det_E {d : Fv K v} (d0 : d ≠ 0) (y : Fin n → Fv K v × Fv K v) (A : LocalMatrix₄ K v n) :
    (of (E d y (A + S d y))).det = d * (of A).det := by
  let B : Matrix (Fin n) (Fin 1) (Fv K v) := of fun i _ => (y i).2
  let C : Matrix (Fin 1) (Fin n) (Fv K v) := of fun _ j => (y j).1
  let D : Matrix (Fin 1) (Fin 1) (Fv K v) := of fun _ _ => d
  let D' : Matrix (Fin 1) (Fin 1) (Fv K v) := of fun _ _ => d⁻¹
  let M := fromBlocks (of (A + S d y)) B C D
  have e : of (E d y (A + S d y)) = M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [M, B, C, D, finSumFinEquiv_symm_last, finSumFinEquiv_symm_apply_castSucc]
  let _ : Invertible D := ⟨D', Matrix.ext fun i j => by
      rw [Subsingleton.elim i j, Matrix.one_apply_eq]; simp [D, D', Matrix.mul_apply, d0],
    Matrix.ext fun i j => by
      rw [Subsingleton.elim i j, Matrix.one_apply_eq]; simp [D, D', Matrix.mul_apply, d0]⟩
  have e2 : of (A + S d y) - B * ⅟D * C = of A := by
    have : ⅟D = D' := rfl
    rw [this]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply, B, C, D', S, Pi.add_apply]
    rw [div_eq_mul_inv]
    ring_nf
  rw [e, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₂₂, e2]
  simp [D]
theorem tr_E (d : Fv K v) (y : Fin n → Fv K v × Fv K v) (A : LocalMatrix₄ K v n) :
    (of (E d y A)).trace = (of A).trace + d := by
  simp [Matrix.trace, Fin.sum_univ_castSucc]
theorem tr_S (d : Fv K v) (y : Fin n → Fv K v × Fv K v) :
    (of (S d y)).trace = ∑ i, (y i).1 * (y i).2 / d := by
  simp [Matrix.trace, S, mul_comm]
theorem isCongruentOneMatrix_E_iff {r : ℕ} (d : Fv K v) (y : Fin n → Fv K v × Fv K v) (A : LocalMatrix₄ K v n) :
    IsCongruentOneMatrix v r (E d y A) ↔ ‖d - 1‖ ≤ (qv v)⁻¹ ^ r ∧ (∀ i, ‖(y i).1‖ ≤ (qv v)⁻¹ ^ r ∧ ‖(y i).2‖ ≤ (qv v)⁻¹ ^ r) ∧ IsCongruentOneMatrix v r A := by
  have ne1 : ∀ i : Fin n, Fin.last n ≠ i.castSucc := fun i => (Fin.castSucc_lt_last i).ne'
  refine ⟨fun h => ⟨?_, fun i => ⟨?_, ?_⟩, fun a b => ?_⟩, fun ⟨h1, h2, h3⟩ a b => ?_⟩
  · have := h (Fin.last n) (Fin.last n); simpa only [E_last_last, Matrix.one_apply_eq] using this
  · have := h (Fin.last n) i.castSucc
    simpa only [E_lc, Matrix.one_apply_ne (ne1 i), sub_zero] using this
  · have := h i.castSucc (Fin.last n)
    simpa only [E_cl, Matrix.one_apply_ne (ne1 i).symm, sub_zero] using this
  · have := h a.castSucc b.castSucc
    have e : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Fv K v)) a.castSucc b.castSucc = (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b := by
      by_cases ab : a = b <;> simp [Matrix.one_apply, ab]
    rwa [E_cc, e] at this
  · induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => simpa only [E_last_last, Matrix.one_apply_eq] using h1
      | cast j => simpa only [E_lc, Matrix.one_apply_ne (ne1 j), sub_zero] using (h2 j).1
    | cast i =>
      induction b using Fin.lastCases with
      | last => simpa only [E_cl, Matrix.one_apply_ne (ne1 i).symm, sub_zero] using (h2 i).2
      | cast j =>
        have e : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Fv K v)) i.castSucc j.castSucc = (1 : Matrix (Fin n) (Fin n) (Fv K v)) i j := by
          by_cases ab : i = j <;> simp [Matrix.one_apply, ab]
        rw [E_cc, e]; exact h3 i j
end RankinSelbergTheory.GodementJacquetMatrixShift
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetMatrixShift
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5 RankinSelbergTheory.GodementJacquetExactConstant RankinSelbergTheory.LocalMatrixFourier RankinSelbergTheory.GodementJacquetArchimedean
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {ω : (Fv K v)ˣ →* ℂˣ} {γ : (Fv K v)ˣ} {r m : ℕ}
def uU (d : Fv K v) : (Fv K v)ˣ := if h : d ≠ 0 then Units.mk0 d h else 1
def gS (v : Pl K) (ω : (Fv K v)ˣ →* ℂˣ) (γ : (Fv K v)ˣ) (r : ℕ) (d : Fv K v) : ℂ :=
  if ‖d - 1‖ ≤ (qv v)⁻¹ ^ r then ((ω (uU d))⁻¹ : ℂˣ) * psi v (d / γ) else 0
def kS (v : Pl K) (γ : (Fv K v)ˣ) (r : ℕ) (d : Fv K v) (p : Fv K v × Fv K v) : ℂ :=
  if ‖p.1‖ ≤ (qv v)⁻¹ ^ r ∧ ‖p.2‖ ≤ (qv v)⁻¹ ^ r then psi v (p.1 * p.2 / d / γ) else 0
theorem psi_sum {ι : Type} (s : Finset ι) (f : ι → Fv K v) :
    ((psi v (∑ i ∈ s, f i) : Circle) : ℂ) = ∏ i ∈ s, ((psi v (f i) : Circle) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, Circle.coe_mul, ih]
theorem E_val (hr : 1 ≤ r) {d : Fv K v} {y : Fin n → Fv K v × Fv K v} (h1 : ‖d - 1‖ ≤ (qv v)⁻¹ ^ r)
    (h2 : ∀ i, ‖(y i).1‖ ≤ (qv v)⁻¹ ^ r ∧ ‖(y i).2‖ ≤ (qv v)⁻¹ ^ r) (A : LocalMatrix₄ K v n) :
    fG v ω γ r (E d y (A + S d y)) = gS v ω γ r d * (∏ i, kS v γ r d (y i)) * fG v ω γ r A := by
  obtain ⟨d0, dn⟩ := ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (h1.trans_lt (inv_qv_pow_lt_one v hr))
  have hq : (qv v)⁻¹ ^ r ≤ 1 := (inv_qv_pow_lt_one v hr).le
  have hS : ∀ a b, ‖S d y a b‖ ≤ (qv v)⁻¹ ^ r := fun a b => by
    rw [S, norm_div, dn, div_one, norm_mul]
    exact (mul_le_mul (h2 a).2 ((h2 b).1.trans hq) (norm_nonneg _) (q0 v r)).trans (by rw [mul_one])
  have eO : IsCongruentOneMatrix v r (E d y (A + S d y)) ↔ IsCongruentOneMatrix v r A := by
    rw [isCongruentOneMatrix_E_iff, isCongruentOneMatrix_add_iff hS]
    exact ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩
  have hk : (∏ i, kS v γ r d (y i)) = psi v ((of (S d y)).trace / γ) := by
    rw [tr_S, Finset.sum_div, psi_sum]
    exact Finset.prod_congr rfl fun i _ => if_pos (h2 i)
  by_cases hA : IsCongruentOneMatrix v r A
  · have b := (det_ne_zero_and_norm_det_eq_one_of_isCongruentOneMatrix hr hA).1
    have a := (det_ne_zero_and_norm_det_eq_one_of_isCongruentOneMatrix hr (eO.2 hA)).1
    have dE : dU (E d y (A + S d y)) = uU d * dU A := Units.ext (by
      rw [Units.val_mul, coe_dU_eq_det a, coe_dU_eq_det b, det_E d0, uU, dif_pos d0]; rfl)
    have tE : (of (E d y (A + S d y))).trace / γ = (of A).trace / γ + (of (S d y)).trace / γ + d / γ := by
      rw [tr_E, show (of (A + S d y)).trace = (of A).trace + (of (S d y)).trace from Matrix.trace_add _ _, add_div, add_div]
    rw [fG, fG, DetCharCongruenceIndicator, DetCharCongruenceIndicator, if_pos (eO.2 hA), if_pos hA, gS, if_pos h1, hk, dE, tE, map_mul, mul_inv,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Units.val_mul, Circle.coe_mul, Circle.coe_mul]
    ring
  · rw [fG, fG, DetCharCongruenceIndicator, DetCharCongruenceIndicator, if_neg (fun h => hA (eO.1 h)), if_neg hA]
    simp
theorem inner_A (hr : 1 ≤ r) (d : Fv K v) (y : Fin n → Fv K v × Fv K v) :
    ∫ A, fG v ω γ r (E d y A) ∂localMatrixHaarMeasure v n = gS v ω γ r d * (∏ i, kS v γ r d (y i)) * gM v ω γ r n := by
  by_cases hc : ‖d - 1‖ ≤ (qv v)⁻¹ ^ r ∧ ∀ i, ‖(y i).1‖ ≤ (qv v)⁻¹ ^ r ∧ ‖(y i).2‖ ≤ (qv v)⁻¹ ^ r
  · rw [← integral_add_right_eq_self (fun A => fG v ω γ r (E d y A)) (S d y)]
    simp_rw [E_val hr hc.1 hc.2]
    rw [integral_const_mul]; rfl
  · have z : ∀ A, fG v ω γ r (E d y A) = 0 := fun A => by
      rw [fG, DetCharCongruenceIndicator, if_neg fun h => hc (let ⟨a, b, _⟩ := (isCongruentOneMatrix_E_iff d y A).1 h; ⟨a, b⟩), zero_mul]
    simp_rw [z]
    rw [integral_zero]
    by_cases h1 : ‖d - 1‖ ≤ (qv v)⁻¹ ^ r
    · have : ¬ ∀ i, ‖(y i).1‖ ≤ (qv v)⁻¹ ^ r ∧ ‖(y i).2‖ ≤ (qv v)⁻¹ ^ r := fun h => hc ⟨h1, h⟩
      push Not at this
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => (not_le.2 (hi h.1)) h.2)]
      simp
    · rw [gS, if_neg h1]; simp
end RankinSelbergTheory.GodementJacquetMatrixShift
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetMatrixShift
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5 RankinSelbergTheory.GodementJacquetExactConstant RankinSelbergTheory.LocalMatrixFourier RankinSelbergTheory.GodementJacquetArchimedean
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {ω : (Fv K v)ˣ →* ℂˣ} {γ : (Fv K v)ˣ} {r m : ℕ}
theorem triv_iff (hG : IsGaussParameter v ω γ) (hN : m + r = localCharacterConductorExponent v ω) {d s : Fv K v} (hd : ‖d‖ = 1) :
    (∀ t : Fv K v, ‖t‖ ≤ (qv v)⁻¹ ^ r → psi v (t * (s / d / γ)) = 1) ↔ ‖s‖ ≤ (qv v)⁻¹ ^ m := by
  have hc : ‖s / d / γ‖ = ‖s‖ * qv v ^ ((localCharacterConductorExponent v ω : ℤ) + additiveConductorExponent v) := by
    rw [norm_div, norm_div, hd, div_one, hG.1, _root_.zpow_neg, div_inv_eq_mul]
  have qp : ∀ k : ℤ, 0 < qv v ^ k := fun k => zpow_pos (residueCard_pos₃ v) k
  constructor
  · intro h
    have := up_le (s / d / (γ : Fv K v)) r (fun t ht => h t (by rwa [RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow]))
    rw [hc, ← le_div_iff₀ (qp _), ← zpow_sub₀ (residueCard_ne_zero₄ v)] at this
    refine this.trans (le_of_eq ?_)
    rw [RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow, ← hN]; congr 1; push_cast; ring
  · intro h t ht
    refine (psi_eq_one_of_norm_le_dpsi_and_exists_ne_one v).1 _ ?_
    rw [norm_mul, hc]
    calc ‖t‖ * (‖s‖ * qv v ^ ((localCharacterConductorExponent v ω : ℤ) + additiveConductorExponent v))
        ≤ qv v ^ (-(r : ℤ)) * (qv v ^ (-(m : ℤ)) * qv v ^ ((localCharacterConductorExponent v ω : ℤ) + additiveConductorExponent v)) := by
          rw [RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow] at ht h
          exact mul_le_mul ht (mul_le_mul_of_nonneg_right h (qp _).le) (mul_nonneg (norm_nonneg _) (qp _).le) (qp _).le
      _ = qv v ^ additiveConductorExponent v := by
          rw [← zpow_add₀ (residueCard_ne_zero₄ v), ← zpow_add₀ (residueCard_ne_zero₄ v), ← hN]; congr 1; push_cast; ring
theorem ball_meas (R : ℝ) : MeasurableSet {x : Fv K v | ‖x‖ ≤ R} := meas_ball R
theorem vol_p (k : ℕ) : localFieldHaar v {x | ‖x‖ ≤ (qv v)⁻¹ ^ k} = ENNReal.ofReal ((qv v)⁻¹ ^ k) := by
  rw [RankinSelbergTheory.LocalMatrixFourier.inv_residueCard_pow_eq_zpow]; exact localVolume_ball _
theorem ball_cpt (k : ℕ) : IsCompact {x : Fv K v | ‖x‖ ≤ (qv v)⁻¹ ^ k} := by
  have : {x : Fv K v | ‖x‖ ≤ (qv v)⁻¹ ^ k} = Metric.closedBall 0 ((qv v)⁻¹ ^ k) := by ext; simp
  rw [this]; exact isCompact_closedBall _ _
theorem inner_t (hG : IsGaussParameter v ω γ) (hr : 1 ≤ r) (hm : r ≤ m) (hN : m + r = localCharacterConductorExponent v ω) {d : Fv K v} (hd : ‖d‖ = 1) (s : Fv K v) :
    ∫ t, kS v γ r d (s, t) ∂localFieldHaar v = ({x | ‖x‖ ≤ (qv v)⁻¹ ^ m} : Set (Fv K v)).indicator (fun _ => (((qv v)⁻¹ ^ r : ℝ) : ℂ)) s := by
  let B : Set (Fv K v) := {x | ‖x‖ ≤ (qv v)⁻¹ ^ r}
  by_cases hs : ‖s‖ ≤ (qv v)⁻¹ ^ r
  · have e : ∀ t, kS v γ r d (s, t) = B.indicator (fun t => ((psi v (t * (s / d / γ)) : Circle) : ℂ)) t := fun t => by
      by_cases ht : t ∈ B
      · rw [Set.indicator_of_mem ht, kS, if_pos ⟨hs, ht⟩]
        congr 2
        simp only [div_eq_mul_inv]; ring_nf
      · rw [Set.indicator_of_notMem ht, kS, if_neg fun h => ht h.2]
    simp_rw [e]
    rw [integral_indicator (ball_meas _)]
    by_cases hc : ‖s‖ ≤ (qv v)⁻¹ ^ m
    · rw [Set.indicator_of_mem (show s ∈ {x | ‖x‖ ≤ (qv v)⁻¹ ^ m} from hc)]
      have h1 := (triv_iff hG hN hd).2 hc
      rw [setIntegral_congr_fun (g := fun _ => (1 : ℂ)) (ball_meas _) fun t ht => by simp [h1 t ht]]
      rw [setIntegral_const, Measure.real, vol_p, ENNReal.toReal_ofReal (q0 v r)]
      simp
    · rw [Set.indicator_of_notMem (show s ∉ {x | ‖x‖ ≤ (qv v)⁻¹ ^ m} from hc)]
      have h1 := mt (triv_iff hG hN hd).1 hc
      push Not at h1
      obtain ⟨t0, ht0, h0⟩ := h1
      have key := integral_char_zero (localFieldHaar v) ((psi v).mulShift (s / d / (γ : Fv K v))) (B := B) (y := t0)
        (fun x => ⟨fun h => ?_, fun h => nonarch_norm_add_le_of_le ht0 h⟩) (by rwa [AddChar.mulShift_apply, mul_comm])
      · have e2 : ∀ x, (((psi v).mulShift (s / d / (γ : Fv K v)) x : Circle) : ℂ) = psi v (x * (s / d / γ)) := fun x => by
          rw [AddChar.mulShift_apply, mul_comm]
        simp_rw [e2] at key
        exact key
      · have := nonarch_norm_sub_le_of_le (show ‖t0 + x‖ ≤ _ from h) ht0
        rwa [add_sub_cancel_left] at this
  · have h1 : ∀ t, kS v γ r d (s, t) = 0 := fun t => if_neg fun h => hs h.1
    simp_rw [h1]
    rw [integral_zero, Set.indicator_of_notMem]
    exact fun h => hs ((show ‖s‖ ≤ (qv v)⁻¹ ^ m from h).trans (inv_qv_pow_le_inv_qv_pow_of_le v hm))
theorem J (hG : IsGaussParameter v ω γ) (hr : 1 ≤ r) (hm : r ≤ m) (hN : m + r = localCharacterConductorExponent v ω) {d : Fv K v} (hd : ‖d‖ = 1) :
    ∫ p, kS v γ r d p ∂((localFieldHaar v).prod (localFieldHaar v)) = (qv v : ℂ) ^ (-(localCharacterConductorExponent v ω : ℂ)) := by
  let B : Set (Fv K v) := {x | ‖x‖ ≤ (qv v)⁻¹ ^ r}
  have hB : IsCompact (B ×ˢ B) := (ball_cpt r).prod (ball_cpt r)
  have e : kS v γ r d = (B ×ˢ B).indicator (fun p => ((psi v (p.1 * p.2 / d / γ) : Circle) : ℂ)) := funext fun p => by
    by_cases h : p ∈ B ×ˢ B
    · rw [Set.indicator_of_mem h]; exact if_pos h
    · rw [Set.indicator_of_notMem h]; exact if_neg h
  have c : Continuous fun p : Fv K v × Fv K v => ((psi v (p.1 * p.2 / d / γ) : Circle) : ℂ) :=
    continuous_induced_dom.comp ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v).comp (by fun_prop))
  have I : Integrable (kS v γ r d) ((localFieldHaar v).prod (localFieldHaar v)) := by
    rw [e]
    exact (c.continuousOn.integrableOn_compact hB).integrable_indicator hB.measurableSet
  rw [integral_prod _ I]
  simp_rw [inner_t hG hr hm hN hd]
  rw [integral_indicator_const _ (ball_meas _), Measure.real, vol_p, ENNReal.toReal_ofReal (q0 v m), ← hN,
    Complex.cpow_neg, Complex.cpow_natCast]
  simp only [Complex.real_smul]
  push_cast
  rw [pow_add, inv_pow, inv_pow, mul_inv]
end RankinSelbergTheory.GodementJacquetMatrixShift
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetMatrixShift
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5 RankinSelbergTheory.GodementJacquetExactConstant RankinSelbergTheory.LocalMatrixFourier RankinSelbergTheory.GodementJacquetArchimedean
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {ω : (Fv K v)ˣ →* ℂˣ} {γ : (Fv K v)ˣ} {r m : ℕ}
theorem continuous_fG (hG : IsGaussParameter v ω γ) (hr : 1 ≤ r) (hm : r ≤ m) (hN : m + r = localCharacterConductorExponent v ω) :
    Continuous (fG (n := n) v ω γ r) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  have hp : 0 < (qv v)⁻¹ ^ m := pow_pos (inv_pos.2 (residueCard_pos₃ v)) _
  filter_upwards [Metric.closedBall_mem_nhds x hp] with y hy
  have e : y = x + (y - x) := by abel
  rw [e]
  refine fG_add_eq_of_norm_le hG hr hm hN x (y - x) fun a b => ?_
  have := mem_closedBall_iff_norm.1 hy
  exact (norm_le_pi_norm (fun b => (y - x) a b) b).trans ((norm_le_pi_norm (y - x) a).trans this)
theorem hasCompactSupport_fG : HasCompactSupport (fG (n := n) v ω γ r) :=
  HasCompactSupport.intro (isCompact_setOf_isCongruentOneMatrix (v := v) (n := n) (m := r)) fun x hx => by
    rw [fG, DetCharCongruenceIndicator, if_neg (show ¬ IsCongruentOneMatrix v r x from hx), zero_mul]
theorem cs_sec {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {F : X × Y → ℂ} (h : HasCompactSupport F) (x : X) :
    HasCompactSupport fun y => F (x, y) :=
  HasCompactSupport.intro (h.isCompact.image continuous_snd) fun y hy => by
    by_contra c
    exact hy ⟨(x, y), subset_tsupport _ c, rfl⟩
theorem step (hG : IsGaussParameter v ω γ) (hr : 1 ≤ r) (hm : r ≤ m) (hN : m + r = localCharacterConductorExponent v ω) :
    gM v ω γ r (n + 1) = (∫ d, gS v ω γ r d ∂localFieldHaar v) * ((qv v : ℂ) ^ (-(localCharacterConductorExponent v ω : ℂ))) ^ n * gM v ω γ r n := by
  let F : Fv K v × ((Fin n → Fv K v × Fv K v) × LocalMatrix₄ K v n) → ℂ := fun p => fG v ω γ r (eE v n p)
  have Fc : Continuous F := (continuous_fG hG hr hm hN).comp (map_continuous (eE v n))
  have Fs : HasCompactSupport F := hasCompactSupport_fG.comp_homeomorph (eE v n).toHomeomorph
  have I : Integrable F (mu v n) := Fc.integrable_of_hasCompactSupport Fs
  have e1 : gM v ω γ r (n + 1) = ∫ p, F p ∂mu v n := by
    rw [gM, ← mu_map]
    exact (eE v n).toHomeomorph.measurableEmbedding.integral_map _
  have e2 : ∀ d, ∫ p, F (d, p) ∂((Measure.pi fun _ : Fin n => (localFieldHaar v).prod (localFieldHaar v)).prod (localMatrixHaarMeasure v n)) =
      gS v ω γ r d * ((qv v : ℂ) ^ (-(localCharacterConductorExponent v ω : ℂ))) ^ n * gM v ω γ r n := fun d => by
    have I2 : Integrable (fun p => F (d, p)) ((Measure.pi fun _ : Fin n => (localFieldHaar v).prod (localFieldHaar v)).prod (localMatrixHaarMeasure v n)) :=
      (Fc.comp (by fun_prop)).integrable_of_hasCompactSupport (cs_sec Fs d)
    rw [integral_prod _ I2]
    have e3 : ∀ y, ∫ A, F (d, (y, A)) ∂localMatrixHaarMeasure v n = gS v ω γ r d * (∏ i, kS v γ r d (y i)) * gM v ω γ r n :=
      fun y => inner_A hr d y
    simp_rw [e3]
    rw [integral_mul_const, integral_const_mul, integral_fintype_prod_eq_pow, Fintype.card_fin]
    by_cases h1 : ‖d - 1‖ ≤ (qv v)⁻¹ ^ r
    · rw [J hG hr hm hN (ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (h1.trans_lt (inv_qv_pow_lt_one v hr))).2]
    · rw [gS, if_neg h1, zero_mul, zero_mul, zero_mul, zero_mul]
  rw [e1, mu, integral_prod _ I]
  simp_rw [e2]
  rw [integral_mul_const, integral_mul_const]
theorem gM_zero : gM v ω γ r 0 = 1 := by
  have e : ∀ x : LocalMatrix₄ K v 0, fG v ω γ r x = 1 := fun x => by
    have h : IsCongruentOneMatrix v r x := fun a => a.elim0
    have d1 : dU x = 1 := Units.ext (by rw [coe_dU_eq_det (by simp)]; simp)
    rw [fG, DetCharCongruenceIndicator, if_pos h, d1]
    simp
  have u : (univ : Set (LocalMatrix₄ K v 0)) = {x | ∀ a b, ‖x a b‖ ≤ 1} := by
    ext x; simp
  simp_rw [gM, e]
  rw [integral_const, Measure.real, u, (RankinSelbergTheory.GodementJacquetTestFunction₂.matrixVolume_isAddHaarMeasure_and_unitBox_eq_one v).2]
  simp
theorem matrixGaussSumEvaluation_holds : MatrixGaussSumEvaluation := by
  intro K _ _ v n ω γ m r hG hc hr hm hN
  refine ⟨fun x z hz => fG_add_eq_of_norm_le hG hr hm hN x z hz, ?_⟩
  have qn : (qv v : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ v).ne'
  have g1 : gM v ω γ r 1 = ∫ d, gS v ω γ r d ∂localFieldHaar v := by
    rw [step hG hr hm hN (n := 0), gM_zero]; simp
  rw [g1]
  induction n with
  | zero => rw [gM_zero]; simp
  | succ n ih =>
    rw [step hG hr hm hN, ih, pow_succ]
    have : (qv v : ℂ) ^ (-((localCharacterConductorExponent v ω : ℂ) * ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) - 1) / 2)) =
        ((qv v : ℂ) ^ (-(localCharacterConductorExponent v ω : ℂ))) ^ n * (qv v : ℂ) ^ (-((localCharacterConductorExponent v ω : ℂ) * n * (n - 1) / 2)) := by
      rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ qn]
      congr 1; push_cast; ring
    rw [this]; ring
end RankinSelbergTheory.GodementJacquetMatrixShift
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetExactConstant
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.E5 RankinSelbergTheory.GodementJacquetArchimedean
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL.Loc (cp)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cp_starGL (v : Pl K) (y : GF K n) : cp v (starGL y) = starGL (cp v y) := Units.ext (Matrix.ext fun a b => by
  rw [starGL_val, ← map_inv]; rfl)
theorem ex_sc (S : Finset (Pl K)) (γ : ∀ v : Pl K, (Fv K v)ˣ) {φ : G K n → ℂ} {ω₀ : Hecke K}
    (h : ∀ z g, φ (scA z * g) = ω₀.χ z * φ g) : ∃ c : GF K n, (∀ v ∈ S, cp v c = GeneralLinearGroup.scalar _ (γ v)) ∧
      (∀ v ∉ S, cp v c = 1) ∧ ∀ y, φ (1, c * y) = (∏ v ∈ S, (ω₀.loc v (γ v) : ℂ)) * φ (1, y) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun v _ => map_one _, by simp⟩
  | insert v S hv ih =>
    obtain ⟨y, a, b, c⟩ := ih
    refine ⟨(finitePlaceEmbeddingGL v (GeneralLinearGroup.scalar _ (γ v)) : G K n).2 * y, fun u hu => ?_, fun u hu => ?_, fun x => ?_⟩
    · rcases Finset.mem_insert.1 hu with rfl | e
      · rw [map_mul, Loc.cp_jF_snd, b _ hv, mul_one]
      · rw [map_mul, Loc.localComponent_finiteEmbedding_of_ne₂ (ne_of_mem_of_not_mem e hv), a u e, one_mul]
    · rw [Finset.mem_insert, not_or] at hu
      rw [map_mul, Loc.localComponent_finiteEmbedding_of_ne₂ hu.1, b u hu.2, one_mul]
    · rw [Finset.prod_insert hv, mul_assoc (_ : ℂ), ← c, Hecke.loc_apply, ← h, ← Loc.jF_scalar_eq_scA_jI, mul_assoc]
      exact congrArg φ (Prod.ext (by simp [Loc.finiteEmbedding_fst]) rfl)
theorem inJ_starGL {S : Finset (Pl K)} {r : Pl K → ℕ} (hr : ∀ v ∈ S, 1 ≤ r v) {y : GF K n} (h : inJ S r y) : inJ S r (starGL y) :=
  ⟨fun v e a b => by
    have := ((isCongruentOneMatrix_iff_mem_principalCongruenceSubgroup (hr v e)).1 (h.1 v e)).2 b.rev a.rev
    simpa [cp_starGL, starGL_val, Matrix.sub_apply, one_apply, eq_comm] using this,
   fun v e => cp_starGL v y ▸ starGL_mem_integralGLSubgroup.2 (h.2 v e)⟩
theorem loc_w (H : CongruenceTestFourierTransform) {v : Pl K} {ω : (Fv K v)ˣ →* ℂˣ} {γ} {m r : ℕ} (g : IsGaussParameter v ω γ) (h1 : 1 ≤ r) (h2 : r ≤ m)
    (h3 : m + r = localCharacterConductorExponent v ω) (x : GLv (Fin n) v) :
    localMatrixFourierTransform v (DetCharCongruenceIndicator v ω m) (fun a b => ((GeneralLinearGroup.scalar _ γ)⁻¹ * x).val a.rev b.rev) *
      (((ω (GeneralLinearGroup.det ((GeneralLinearGroup.scalar _ γ)⁻¹ * x)))⁻¹ : ℂˣ) : ℂ) =
      (qv v : ℂ)⁻¹ ^ (m * n * n) * (ω γ : ℂ) ^ n * fG v ω γ r fun a b => x.val a b := by
  have e : ∀ a b, ((GeneralLinearGroup.scalar _ γ)⁻¹ * x).val a b = x.val a b / γ := fun a b => by
    rw [← map_inv]; simp [GeneralLinearGroup.scalar, div_eq_mul_inv, mul_comm]
  have o : IsCongruentOneMatrix v r ((γ : Fv K v) • fun a b : Fin n => x.val a.rev b.rev / γ) ↔ IsCongruentOneMatrix v r fun a b => x.val a b := by
    simp only [IsCongruentOneMatrix, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ γ.ne_zero]
    exact ⟨fun z a b => by simpa [one_apply] using z a.rev b.rev, fun z a b => by simpa [one_apply] using z a.rev b.rev⟩
  have d : dU (fun a b => x.val a b : LocalMatrix₄ K v n) = GeneralLinearGroup.det x :=
    Units.ext (coe_dU_eq_det (x := fun a b => x.val a b) (GeneralLinearGroup.det x).ne_zero)
  have t : (of fun a b : Fin n => x.val a.rev b.rev / (γ : Fv K v)).trace = (of fun a b => x.val a b).trace / γ := by
    simp only [Matrix.trace, Matrix.diag, of_apply, Finset.sum_div]
    exact Equiv.sum_comp Fin.revPerm fun a => x.val a a / (γ : Fv K v)
  simp only [e]
  rw [H K v n ω γ m r g h1 h2 h3, fG, DetCharCongruenceIndicator, t, d]
  simp only [o]
  split_ifs
  · rw [map_mul, map_inv, Loc.det_scalar]
    simp; ring
  · simp
theorem dual (H : CongruenceTestFourierTransform) (M : MatrixGaussSumEvaluation) [MeasurableSpace (GF K n)] [BorelSpace (GF K n)] (μf : Measure (GF K n)) [μf.IsHaarMeasure]
    (S : Finset (Pl K)) (ω ω₀ : Hecke K) (γ : ∀ v : Pl K, (Fv K v)ˣ) {m r : Pl K → ℕ}
    (h : ∀ v ∈ S, IsGaussParameter v (ω.loc v) (γ v) ∧ 1 ≤ r v ∧ r v ≤ m v ∧ m v + r v = localCharacterConductorExponent v (ω.loc v)) {φ : G K n → ℂ}
    (hc : ∀ z g, φ (scA z * g) = ω₀.χ z * φ g) (hJ : ∀ y, inJ S r y → φ (1, y) = φ 1) :
    ∫ y, w0 ω S m y * φ (1, starGL y) ∂μf = (μf {y | inJ S m y}).toReal * φ 1 * ∏ v ∈ S, (ω₀.loc v (γ v) : ℂ) *
      (ω.loc v (γ v) * gM v (ω.loc v) (γ v) (r v) 1) ^ n * (qv v : ℂ) ^ (-((localCharacterConductorExponent v (ω.loc v) : ℂ) * n * (n - 1) / 2)) := by
  obtain ⟨c, c1, c2, c3⟩ := ex_sc S γ hc
  have hr : ∀ v ∈ S, 1 ≤ r v := fun v e => (h v e).2.1
  have sc : starGL c⁻¹ = c := Loc.gl_ext fun v => by
    rw [cp_starGL, map_inv]
    by_cases e : v ∈ S
    · rw [c1 v e, ← map_inv, star_scalar, inv_inv]
    · rw [c2 v e, inv_one, starGL_one]
  have k := conv μf S (fun v e => ⟨hr v e, (h v e).2.2.1⟩) (fun v => fG (n := n) v (ω.loc v) (γ v) (r v))
    (fun v e x z => by_contra fun p => z (by simp [fG, DetCharCongruenceIndicator, p]))
    fun v e => (M K v n _ _ _ _ (h v e).1 (ω.loc_cont v) (hr v e) (h v e).2.2.1 (h v e).2.2.2).1
  rw [← integral_indicator (isCompact_setOf_inJ hr).measurableSet] at k
  rw [← integral_mul_left_eq_self _ c⁻¹]
  have e : ∀ y, w0 ω S m (c⁻¹ * y) * φ (1, starGL (c⁻¹ * y)) = (φ 1 * ∏ v ∈ S, (ω₀.loc v (γ v) : ℂ) * (ω.loc v (γ v) : ℂ) ^ n) *
      ((∏ v ∈ S, (qv v : ℂ)⁻¹ ^ (m v * n * n)) * {y | inJ S r y}.indicator
        (fun y => ∏ v ∈ S, fG v (ω.loc v) (γ v) (r v) fun a b => (cp v y).val a b) y) := fun y => by
    rw [starGL_mul, sc, c3, GodementJacquetArchimedean.w0, Finset.prod_congr rfl fun v e => by
      rw [map_mul, map_inv, c1 v e, Φv, loc_w H (h v e).1 (hr v e) (h v e).2.2.1 (h v e).2.2.2]]
    have p : (∀ v ∉ S, cp v (c⁻¹ * y) ∈ IntegralGLSubgroup v (Fin n)) ↔ ∀ v ∉ S, cp v y ∈ IntegralGLSubgroup v (Fin n) :=
      forall₂_congr fun v e => by rw [map_mul, map_inv, c2 v e, inv_one, one_mul]
    simp only [p]
    by_cases z : inJ S r y
    · rw [indicator_of_mem (show y ∈ {y | inJ S r y} from z), if_pos z.2, hJ _ (inJ_starGL hr z)]
      simp only [Finset.prod_mul_distrib]; ring
    · rw [indicator_of_notMem (show y ∉ {y | inJ S r y} from z)]
      split_ifs with q
      · obtain ⟨v, e, b⟩ : ∃ v ∈ S, ¬ IsCongruentOneMatrix v (r v) fun a b => (cp v y).val a b := by
          by_contra! u; exact z ⟨u, q⟩
        rw [Finset.prod_eq_zero e (by rw [fG, DetCharCongruenceIndicator, if_neg b, zero_mul, mul_zero])]; simp
      · simp
  simp only [e, integral_const_mul]
  rw [k, Finset.prod_congr (f := fun v => ∫ x, fG (n := n) v (ω.loc v) (γ v) (r v) x ∂localMatrixHaarMeasure v n) rfl fun v e => (M K v n _ _ _ _ (h v e).1 (ω.loc_cont v) (hr v e) (h v e).2.2.1 (h v e).2.2.2).2]
  simp only [Finset.prod_mul_distrib, mul_pow]; ring
end RankinSelbergTheory.GodementJacquetExactConstant
end
end
section
open NumberField Matrix Filter Topology Finset MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetExactConstant
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker RankinSelbergTheory.GodementJacquetGlobal RankinSelbergTheory.E5 RankinSelbergTheory.GodementJacquetArchimedean
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open LocalHarmonicAnalysis.Lr.Z (Mt PP un)
def OneX : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (ω ω₀ : Hecke k)
  (ee : AutomorphicRepresentationsGL.RP k → Fin n → ℕ) (uu : AutomorphicRepresentationsGL.RP k → Fin n → ℂ) (ll : CP k → Fin n → ℤ) (zz : CP k → Fin n → ℂ)
  (S : Finset (Pl k)) (m r : Pl k → ℕ) (γ : ∀ v : Pl k, (Fv k v)ˣ) (φ : G k n → ℂ) (C : ℝ) (α : Pl k → Fin n → ℂ) (Cα : ℝ)
  (P Pd : Pl k → Polynomial ℂ) (ε : Pl k → ℂ → ℂ) (a₀ b₀ : ℂ → ℂ),
  0 < n → S.Nonempty → π.Unitary → π.IsCC ω₀ → (∀ x, ‖(ω.χ x : ℂ)‖ = 1) → Ind (π.tw ω) ee uu ll zz →
  (∀ v ∈ S, IsGaussParameter v (ω.loc v) (γ v) ∧ 1 ≤ r v ∧ r v ≤ m v ∧ m v + r v = localCharacterConductorExponent v (ω.loc v)) →
  (∀ v ∉ S, ∀ u : (Fv k v)ˣ, ‖(u : Fv k v)‖ = 1 → ω.loc v u = 1) → (∀ v ∉ S, SymplecticTransfer.Unram v (psi v)) →
  φ ∈ π.1 → Continuous φ → (∀ g, ‖φ g‖ ≤ C) → φ 1 ≠ 0 → (∀ y, inJ S r y → ∀ g, φ (g * (1, y)) = φ g) →
  (∀ v ∉ S, HeckeM (π.loc v) (α v)) → (∀ v ∉ S, ∀ i, ‖α v i‖ ≤ qv v ^ Cα ∧ ‖(α v i)⁻¹‖ ≤ qv v ^ Cα) →
  RankinSelbergTheory.AreFiniteLocalFactors π ω.cusp P Pd ε →
  (∀ v ∉ S, P v = RankinSelbergTheory.rankinSelbergEulerPolynomial (α v) (fun _ : Fin 1 => (ω.loc v (unif v) : ℂ)) ∧
    Pd v = RankinSelbergTheory.rankinSelbergEulerPolynomial (α v)⁻¹ (fun _ : Fin 1 => (((ω.loc v (unif v))⁻¹ : ℂˣ) : ℂ)) ∧ ε v = 1) →
  (∀ v ∈ S, P v = 1 ∧ Pd v = 1 ∧ ∀ s, ε v s = ω₀.loc v (γ v) * (ω.loc v (γ v) *
    (qv v : ℂ) ^ ((localCharacterConductorExponent v (ω.loc v) : ℂ) + (additiveConductorExponent v : ℂ) / 2) * gM v (ω.loc v) (γ v) (r v) 1) ^ n *
      (qv v : ℂ) ^ (-(((n : ℤ) * (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v) : ℤ) * s))) →
  RankinSelbergTheory.Gam π ω.cusp a₀ b₀ →
  (∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∀ a, HasProd (fun v => ((P v).eval ((qv v : ℂ) ^ (-s)))⁻¹) a → a ≠ 0) →
  ∀ s, a₀ s * ((∏ w, ∏ i, RankinSelbergTheory.iR (ee w i) (1 - s - uu w i)) * ∏ w, ∏ i, RankinSelbergTheory.iC (ll w i) (1 - s - zz w i)) =
    archimedeanRootNumber ee ll * b₀ s * ((∏ w, ∏ i, RankinSelbergTheory.iR (ee w i) (s + uu w i)) * ∏ w, ∏ i, RankinSelbergTheory.iC (ll w i) (s + zz w i))
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6400000 in
theorem oneX (AX : ArchimedeanExactConstant) (PX : GlobalTestFunctionExactConstant) (HX : CongruenceTestFourierTransform) (MX : MatrixGaussSumEvaluation) : OneX := by
  intro k _ n π ω ω₀ ee uu ll zz S m r γ φ C α Cα P Pd ε a₀ b₀ hn hS hu hcc hω1 hI hr hωu hψ hφ hφc hC hφ1 hJr hα hCα hJF hP hPS hGam hNZ
  classical
  let _ : MeasurableSpace (GF k n) := borel _
  have : BorelSpace (GF k n) := ⟨rfl⟩
  set μ : Measure (G k n) := Measure.haar with hμ
  set μf : Measure (GF k n) := Measure.haar with hμf
  obtain ⟨c, c0, hc⟩ := GodementJacquetTestFunction₂.haarDec k n μ μf inferInstance inferInstance
  have hm : ∀ v ∈ S, 1 ≤ m v := fun v hv => (hr v hv).2.1.trans (hr v hv).2.2.1
  set φω : G k n → ℂ := fun g => φ g * ω.χ (adelicDet g) with hφω
  have φωm : φω ∈ (π.tw ω).1 := RankinSelbergTheory.CuspFormTwists.tw_mem π ω hφ
  have φωc : Continuous φω := hφc.mul (Units.continuous_val.comp (ω.cont.comp AutomorphicRepresentationsGL.continuous_adelicDet))
  have φωb : ∀ g, ‖φω g‖ ≤ C := fun g => by rw [hφω, norm_mul, hω1, mul_one]; exact hC g
  have huω : (π.tw ω).Unitary := hu.tw (ω.unitary_of (hω1 _))
  obtain ⟨σA, hA⟩ := AX k n (π.tw ω) ee uu ll zz hn huω hI
  obtain ⟨εA, hεA⟩ : ∃ z, z = archimedeanRootNumber ee ll * (2⁻¹ : ℂ) ^ (n * n * Fintype.card (CP k)) := ⟨_, rfl⟩
  simp only [← hεA] at hA
  obtain ⟨cΦ, hcΦ, hGP⟩ := PX k n
  have hSm : ∀ v ∈ S, 1 ≤ m v ∧ m v < localCharacterConductorExponent v (ω.loc v) ∧ localCharacterConductorExponent v (ω.loc v) ≤ 2 * m v := fun v e => by
    have := (hr v e).2
    omega
  have hJ : ∀ y, inJ S m y → ∀ g, φ (g * (1, y)) = φ g := fun y p =>
    hJr y ⟨fun v e a b => (p.1 v e a b).trans (LocalMatrixFourier.inv_qv_pow_le_inv_qv_pow_of_le v (hr v e).2.2.1), p.2⟩
  have hω1' : ∀ v ∉ S, ‖(ω.loc v (unif v) : ℂ)‖ = 1 := fun v _ => by rw [Hecke.loc_apply]; exact hω1 _
  have hK : ∀ v ∉ S, ∀ x ∈ IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v x) φ = φ := fun v hv x hx => funext fun g => by
    have := hJ (finitePlaceEmbeddingGL v x).2 ⟨fun v' hv' => by
      rw [Loc.localComponent_finiteEmbedding_of_ne₂ (show v' ≠ v from fun e => hv (e ▸ hv'))]; intro a b; have := residueCard_pos₃ v'; simp; positivity,
      fun v' hv' => by
        by_cases e : v' = v
        · subst e; rw [Loc.cp_jF_snd]; exact hx
        · rw [Loc.localComponent_finiteEmbedding_of_ne₂ e]; exact one_mem _⟩ g
    show φ (g * finitePlaceEmbeddingGL v x) = φ g
    rw [show finitePlaceEmbeddingGL v x = ((1 : ArchimedeanGL₃ k n), (finitePlaceEmbeddingGL v x).2) from Prod.ext (Loc.finiteEmbedding_fst v x) rfl]; exact this
  obtain ⟨σP, hσP⟩ := primal_euler integralCosetSumBound_holds hn hφ hφc hC ω S m hm hωu hω1' hK α hα (Cα := Cα) (fun v hv i => (hCα v hv i).1) (μ := μ)
  obtain ⟨σD, hσD⟩ := dual_euler integralCosetSumBound_holds hatSupp hn hφ hφc hC ω S m hm hωu hω1' hK α hα (Cα := Cα) (fun v hv i => (hCα v hv i).2) (μ := μ)
  obtain ⟨da, db, a0ne, obj49, hG⟩ := hGam
  obtain ⟨fL, gL, QL, dfL, dgL, dQL, QL0, ⟨x0f, hLf⟩, ⟨x0g, hLg⟩, hfg⟩ := hG P Pd ε hJF
  have au : Au φω := ⟨φωc, fun γ g => by
    simp only [hφω, π.rat hφ, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.adelicDet_rational, map_mul, ω.triv, one_mul]⟩
  have : SigmaFinite μf := Measure.IsHaarMeasure.sigmaFinite μf
  have : SigmaFinite (E5.μI (K := k) (n := n)) := Measure.IsAddHaarMeasure.sigmaFinite _
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨σ₀, z1, z2, z3⟩ : ∃ σ₀ : ℝ, σP < σ₀ ∧ σD < σ₀ ∧ |σA| + n + 1 < σ₀ := ⟨max (max σP σD) (|σA| + n + 1) + 1,
    by linarith [le_max_left (max σP σD) (|σA| + n + 1), le_max_left σP σD],
    by linarith [le_max_left (max σP σD) (|σA| + n + 1), le_max_right σP σD], by linarith [le_max_right (max σP σD) (|σA| + n + 1)]⟩
  have z4 := le_abs_self σA
  have z5 := abs_nonneg σA
  have key : ∀ (PQ : (AutomorphicRepresentationsGL.RP k → PP Unit n) × (CP k → PP Bool n)), ∃ (E : ℂ → ℂ) (A : ℂ → ArchimedeanMatrixSpace k n → ℂ),
      Differentiable ℂ E ∧ (∀ x, Differentiable ℂ fun s => A s x) ∧ (∀ s, Integrable (A s) E5.μI) ∧
      (∀ s₀ : ℂ, ∃ B : ArchimedeanMatrixSpace k n → ℝ, Integrable B E5.μI ∧ ∀ᶠ s in 𝓝 s₀, ∀ x, ‖A s x‖ ≤ B x) ∧
      (∀ y, ∀ s : ℂ, σA < s.re → ∫ x, ArchimedeanPrimalKernel PQ.1 PQ.2 s x * φω (eI x y) ∂E5.μI = ArchimedeanPrincipalSeriesGammaFactor ee uu ll zz s * ∫ x, A s x * φω (eI x y) ∂E5.μI) ∧
      (∀ s : ℂ, max (σ₀ + 1) x0f < s.re → QL s * E (s + ((n : ℂ) - 1) / 2) =
        fL s * (c * (μf {y | inJ S m y}).toReal * (ArchimedeanPrincipalSeriesGammaFactor ee uu ll zz s * ∫ x, A s x * φω (eI x 1) ∂E5.μI))) ∧
      (∀ s : ℂ, s.re < min (-σ₀) (1 - x0g) → QL s * E (s + ((n : ℂ) - 1) / 2) =
        gL (1 - s) * (cΦ * c * (∏ v ∈ S, (qv v : ℂ) ^ (((n : ℤ) * (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v) : ℤ) * (((n : ℂ) + 1) / 2 - s))) *
          (εA * ArchimedeanPrincipalSeriesGammaFactor ee (fun w i => -uu w i) ll (fun w i => -zz w i) (1 - s) *
            ∫ y, wd ω S m y * ∫ x, A s x * φω (eI x (starGL y)) ∂E5.μI ∂μf))) := by
    rintro ⟨P', Q⟩
    obtain ⟨A, hAd, hAi, hAb, hZP, hZPd, hAid⟩ := hA P' Q
    have hArch := hAid φω φωm C φωb
    set Φ := Φg ω S m P' Q with hΦ
    have loc : ∀ v ∈ S, IsLocallyConstant (Φv ω m v) ∧ HasCompactSupport (Φv ω m v) := fun v hv =>
      _root_.RankinSelbergTheory.GodementJacquetArchimedean.detCharCongruenceIndicator_lc (n := n) (hm v hv) (Hecke.loc_cont ω v)
    obtain ⟨hSB, hFT⟩ := hGP P' Q S (Φv ω m) loc hψ
    obtain ⟨v₀, hv₀⟩ := hS
    have sing1 : Sing Φ := fun x hx => mul_eq_zero_of_right _ (mul_eq_zero_of_left (Finset.prod_eq_zero hv₀
      (if_neg fun z => (det_ne_zero_and_norm_det_eq_one_of_isCongruentOneMatrix (hm v₀ hv₀) z).1 (det_ev v₀ hx))) _)
    have sing2 : Sing (FT Φ) := fun x hx => (hFT x).trans (mul_eq_zero_of_right _ (mul_eq_zero_of_left (Finset.prod_eq_zero hv₀
      (by_contra fun z => (LocalMatrixFourier.deepCharacterFourierSupport_holds k v₀ n _ _ hn (hm v₀ hv₀) (ω.loc_cont v₀) (hSm v₀ hv₀).2.1 (hSm v₀ hv₀).2.2 _ z).1
        (det_ev v₀ hx))) _))
    have pb := fun (t : ℂ) (ht : σ₀ ≤ t.re) => primalBase k n μ μf c inferInstance inferInstance c0 hc ω S m P' Q t φ C hω1 hm hφc
      hC hJ (hZP _ (by simp; linarith))
    have pe := fun (t : ℂ) (ht : σ₀ ≤ t.re) => hσP P' Q t (z1.trans_le ht) (primalKernelsMeasurable_holds k n ω S m P' Q t).1 (primalKernelsMeasurable_holds k n ω S m P' Q t).2
      (pb t ht).1
    have db := fun (s : ℂ) (hs : s.re < -σA) => dualBase k n μ μf c inferInstance inferInstance c0 hc ω S m P' Q s cΦ φ C hn hω1 hSm
      hφc hC (hZPd s hs)
    have de := fun (s : ℂ) (hs : σ₀ ≤ (((n : ℂ) + 1) / 2 - s).re) => hσD P' Q cΦ (FT Φ) hFT _ (z2.trans_le hs)
      (measKd k n ω P' Q cΦ _ _ hSB.2.1).1 (measKd k n ω P' Q cΦ _ _ hSB.2.1).2 (db s (by simp at hs; linarith)).1
    have js := jsub_holds k n μ inferInstance (FT Φ) φ ω hSB.2.1 hφc fun γ g => π.rat hφ γ g
    obtain ⟨E, dE, hE1, hE2⟩ := global_functional_equation (μ := μ) (σ₀ := σ₀) hSB sing1 sing2 au
      (fun σ hσ => ((pe σ hσ).1.mul_bdd hφc.aestronglyMeasurable (.of_forall hC)).congr (.of_forall fun g => by
        simp only [hφω, Φg, Complex.ofReal_cpow (RankinSelbergTheory.ad_pos g).le]; ring))
      fun σ hσ => js.2 σ C hC hω1 (by simpa only [sub_sub_cancel] using (de (((n : ℂ) + 1) / 2 - σ) (by simpa using hσ)).1)
    refine ⟨E, A, dE, hAd, hAi, hAb, fun y s hs => (hArch y).1 s hs, fun s hs => ?_, fun s hs => ?_⟩
    · have ⟨s1, s2⟩ := max_lt_iff.1 hs
      have ht : σ₀ ≤ (s + ((n : ℂ) - 1) / 2).re := by simp; linarith
      obtain ⟨a, p, e⟩ := hLf s s2
      have l := tendsto_nhds_unique (pe _ ht).2 ((tend_part p (fun v hv => by simp [(hPS v hv).1])
        fun v hv => by rw [Lv_eq_inv_eval_eulP, (hP v hv).1]).mul_const _)
      rw [(pb _ ht).2, add_sub_cancel_right, (hArch 1).1 s (by linarith)] at l
      rw [← hE1 _ ht, e, mul_assoc, ← l]
      exact congrArg _ (integral_congr_ae (.of_forall fun g => by simp only [hφω, Φg]; ring))
    · have ⟨s1, s2⟩ := lt_min_iff.1 hs
      have ht : σ₀ ≤ (((n : ℂ) + 1) / 2 - s).re := by simp; linarith
      obtain ⟨a, p, e⟩ := hLg (1 - s) (by simp; linarith)
      have l := tendsto_nhds_unique (de _ ht).2 ((tend_part p (fun v hv => by simp [(hPS v hv).2.1])
        fun v hv => by rw [(hP v hv).2.1, Units.val_inv_eq_inv_val, Lv_inv_rev_eq_inv_eval_eulP_inv]).mul_const _)
      have r := fun y => (hArch y).2 s (by linarith)
      simp only [hφω] at r
      rw [(db s (by linarith)).2, ← js.1] at l
      simp only [r, mul_left_comm (wd ω S m _), integral_const_mul] at l
      rw [show s + ((n : ℂ) - 1) / 2 = n - (((n : ℂ) + 1) / 2 - s) by ring, ← hE2 _ ht, e]
      simp only [sub_sub_cancel, mul_assoc (QL s)]
      exact congrArg _ l
  choose E A dE dA iA bA aP k1 k2 using key
  obtain ⟨cε, hcε⟩ : ∃ c : Pl k → ℂ, ∀ v, c v = ω₀.loc v (γ v) * (ω.loc v (γ v) *
    (qv v : ℂ) ^ ((localCharacterConductorExponent v (ω.loc v) : ℂ) + (additiveConductorExponent v : ℂ) / 2) * gM v (ω.loc v) (γ v) (r v) 1) ^ n := ⟨_, fun _ => rfl⟩
  have hε := fun v hv => (hPS v hv).2.2
  simp only [← hcε] at hε
  obtain ⟨N, hN⟩ : ∃ N : Pl k → ℂ, ∀ v, ((((n : ℤ) * (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v) : ℤ)) : ℂ) = N v := ⟨_, fun _ => rfl⟩
  simp only [hN] at hε k2
  let R : ℂ → ℂ := fun s => ∏ v ∈ S, (qv v : ℂ) ^ (-(N v * s))
  have q0 : ∀ v : Pl k, (qv v : ℂ) ≠ 0 := fun v => LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0
  have dR : Differentiable ℂ R := Differentiable.fun_finsetProd fun v _ => Differentiable.const_cpow (by fun_prop) (.inl (q0 v))
  have R0 : ∀ s, R s ≠ 0 := fun s => Finset.prod_ne_zero_iff.2 fun v _ => by simp [q0]
  have eε : ∀ s, ∏ᶠ v, ε v s = (∏ v ∈ S, cε v) * R s := fun s => by
    rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by_contra fun z => hv (by simp [(hP v z).2.2]),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v hv => hε v hv s
  have eM : ∀ s, ∏ v ∈ S, (qv v : ℂ) ^ (N v * (((n : ℂ) + 1) / 2 - s)) = (∏ v ∈ S, (qv v : ℂ) ^ (N v * (((n : ℂ) + 1) / 2))) * R s :=
    fun s => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => by rw [← Complex.cpow_add _ _ (q0 v)]; congr 1; ring
  have f0 : fL ≠ 0 := by
    obtain ⟨x, hx⟩ := hNZ
    exact C4.ne_of_fr (((C4.fr_ne dQL QL0).and_eventually (ev_lR.2 ⟨max x x0f, fun s hs => max_lt_iff.1 hs⟩)).mono fun s z => by
      obtain ⟨a, p, e⟩ := hLf s z.2.2
      rw [e]; exact mul_ne_zero z.1 (hx s z.2.1 a p))
  have ε0 : ∏ v ∈ S, cε v ≠ 0 := fun z => C4.mul_ne dfL db f0 obj49 (funext fun s => by simpa [eε, z] using hfg s)
  obtain ⟨B, b0, b1, b2⟩ : ∃ B : ℝ, 0 ≤ B ∧ (∀ w i, |(uu w i).re| ≤ B) ∧ ∀ w i, |(zz w i).re| ≤ B := by
    obtain ⟨B1, h1⟩ := (Set.finite_range fun p : AutomorphicRepresentationsGL.RP k × Fin n => |(uu p.1 p.2).re|).bddAbove
    obtain ⟨B2, h2⟩ := (Set.finite_range fun p : CP k × Fin n => |(zz p.1 p.2).re|).bddAbove
    exact ⟨max 0 (max B1 B2), le_max_left _ _, fun w i => le_max_of_le_right (le_max_of_le_left (h1 ⟨(w, i), rfl⟩)),
      fun w i => le_max_of_le_right (le_max_of_le_right (h2 ⟨(w, i), rfl⟩))⟩
  have g1 : ∀ s : ℂ, B < s.re → ArchimedeanPrincipalSeriesGammaFactor ee uu ll zz s * iGam ee uu ll zz s = 1 := fun s hs => GamI_iGam _ _ _ _ s
    (fun w i => by have := abs_le.1 (b1 w i); simp; linarith) fun w i => by have := abs_le.1 (b2 w i); simp; linarith
  have g2 : ∀ s : ℂ, B < s.re → ArchimedeanPrincipalSeriesGammaFactor ee (fun w i => -uu w i) ll (fun w i => -zz w i) s *
      iGam ee (fun w i => -uu w i) ll (fun w i => -zz w i) s = 1 := fun s hs => GamI_iGam _ _ _ _ s
    (fun w i => by have := abs_le.1 (b1 w i); simp; linarith) fun w i => by have := abs_le.1 (b2 w i); simp; linarith
  have cs : Continuous fun y : GF k n => ((1, starGL y) : G k n) := continuous_const.prodMk starGL_cont
  have iw : Integrable (wd (n := n) ω S m) μf := (w0_int μf hn hSm).mul_bdd (c := 1) (Units.continuous_coe_inv.comp (ω.cont.comp
    (continuous_const.prodMk (SymplecticTransfer.continuous_generalLinearGroup_det.comp starGL_cont)))).aestronglyMeasurable (.of_forall fun y => by simp [hω1])
  have ey : ∀ (x : ArchimedeanMatrixSpace k n) (y : GF k n), eI x y = eI x 1 * (1, y) := fun x y => by simp [eI]
  have mψ : Measurable fun p : ArchimedeanMatrixSpace k n × GF k n => φω (eI p.1 (starGL p.2)) := by
    simp only [ey _ (starGL _)]
    exact φωc.measurable.comp (((measurable_eI_left 1).comp measurable_fst).mul (cs.measurable.comp measurable_snd))
  have dG := diff_iGam ee uu ll zz
  have dG' := C4.refl_d (diff_iGam ee (fun w i => -uu w i) ll fun w i => -zz w i)
  obtain ⟨V, hV⟩ : ∃ V : ℂ, V = c * (μf {y | inJ S m y}).toReal := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℂ, M = cΦ * c * (∏ v ∈ S, (qv v : ℂ) ^ (N v * (((n : ℂ) + 1) / 2))) * εA := ⟨_, rfl⟩
  have V0 : V ≠ 0 := hV ▸ mul_ne_zero (by exact_mod_cast c0.ne') (by
    exact_mod_cast (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μf (setOf_inJ_mem_nhds_one hm)).ne' (isCompact_setOf_inJ hm).measure_lt_top.ne).ne')
  have En := concluding_statement a₀ b₀ fL gL QL _ _ (fun s => (∏ v ∈ S, cε v) * R s) (fun s => M * R s) _
    (fun i s => E i (s + ((n : ℂ) - 1) / 2)) (fun i s => V * ∫ x, A i s x * φω (eI x 1) ∂E5.μI)
    (fun i s => ∫ y, wd ω S m y * ∫ x, A i s x * φω (eI x (starGL y)) ∂E5.μI ∂μf) (max B (max (σ₀ + 1) x0f))
    (min (1 - B) (min (-σ₀) (1 - x0g))) da db dfL dgL dQL dG dG' (dR.const_mul _) (dR.const_mul _)
    (fun i => (dE i).comp (differentiable_id.add_const _))
    (fun i => Differentiable.const_mul (by
      simpa using holo _ Unit E5.μI (Measure.dirac ()) (A i) (dA i) (fun s => (iA i s).1) (bA i) (fun _ => 1) (fun x _ => φω (eI x 1))
        C (integrable_const _) (φωc.measurable.comp ((measurable_eI_left 1).comp measurable_fst)) fun _ _ => φωb _) _)
    (fun i => holo _ _ E5.μI μf (A i) (dA i) (fun s => (iA i s).1) (bA i) _ (fun x y => φω (eI x (starGL y))) C iw mψ
      fun _ _ => φωb _) f0
    (fun i s hs => by
      have ⟨s1, s2⟩ := max_lt_iff.1 hs
      rw [mul_assoc, k1 i s s2, ← hV]
      linear_combination (fL s * V * ∫ x, A i s x * φω (eI x 1) ∂E5.μI) * g1 s s1)
    (fun i s hs => by
      have ⟨s1, s2⟩ := lt_min_iff.1 hs
      rw [mul_assoc, k2 i s s2, eM, hM]
      linear_combination (gL (1 - s) * (cΦ * c * (∏ v ∈ S, (qv v : ℂ) ^ (N v * (((n : ℂ) + 1) / 2))) * εA * R s) *
        ∫ y, wd ω S m y * ∫ x, A i s x * φω (eI x (starGL y)) ∂E5.μI ∂μf) * g2 (1 - s) (by simp; linarith))
    (fun s => by rw [hfg, eε])
  let ψ : G k n → ℂ := fun g => ∫ y, wd ω S m y * φω (g * (1, starGL y)) ∂μf
  have ψb : ∀ g, ‖ψ g‖ ≤ ∫ y, ‖wd ω S m y‖ * C ∂μf := fun g => norm_integral_le_of_norm_le (iw.norm.mul_const C)
    (.of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (φωb _) (norm_nonneg _))
  have ψc : Continuous ψ := continuous_of_dominated (bound := fun y => ‖wd ω S m y‖ * C)
    (fun g => iw.1.mul (φωc.comp (continuous_const.mul cs)).aestronglyMeasurable)
    (fun g => .of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (φωb _) (norm_nonneg _)) (iw.norm.mul_const C)
    (.of_forall fun y => continuous_const.mul (φωc.comp (continuous_id.mul continuous_const)))
  have fin : ∀ s : ℂ, σ₀ < s.re → iGam ee (fun w i => -uu w i) ll (fun w i => -zz w i) (1 - s) * a₀ s * ((∏ v ∈ S, cε v) * V * φω 1) =
      iGam ee uu ll zz s * b₀ s * (M * ψ 1) := fun s hs => by
    generalize ha : iGam ee (fun w i => -uu w i) ll (fun w i => -zz w i) (1 - s) * a₀ s * ((∏ v ∈ S, cε v) * V) = p
    generalize hb : iGam ee uu ll zz s * b₀ s * M = q
    have := sep_one (measurable_eI_left 1) (s := s) (by linarith) (ψ := fun g => p * φω g - q * ψ g) (by fun_prop)
      (C := ‖p‖ * C + ‖q‖ * ∫ y, ‖wd ω S m y‖ * C ∂μf) (fun g => (norm_sub_le _ _).trans (by
        rw [norm_mul p, norm_mul q]; gcongr; exacts [φωb g, ψb g])) fun P' Q => by
      obtain ⟨-, -, -, -, iZ, -⟩ := hA P' Q
      have iZ := iZ s (by linarith)
      have j1 : Integrable (fun x => ArchimedeanPrimalKernel P' Q s x * φω (eI x 1)) E5.μI := iZ.mul_bdd (φωc.measurable.comp (measurable_eI_left 1)).aestronglyMeasurable (.of_forall fun x => φωb _)
      have j2 : Integrable (fun x => ArchimedeanPrimalKernel P' Q s x * ψ (eI x 1)) E5.μI := iZ.mul_bdd (ψc.measurable.comp (measurable_eI_left 1)).aestronglyMeasurable (.of_forall fun x => ψb _)
      have fu : ∫ x, ArchimedeanPrimalKernel P' Q s x * ψ (eI x 1) ∂E5.μI = ∫ y, wd ω S m y * ∫ x, ArchimedeanPrimalKernel P' Q s x * φω (eI x (starGL y)) ∂E5.μI ∂μf := by
        simp only [ψ, ← integral_const_mul, ← ey]
        rw [integral_integral_swap (((iZ.mul_prod iw).mul_bdd mψ.aestronglyMeasurable (.of_forall fun p => φωb _)).congr
          (.of_forall fun p => mul_assoc _ _ _))]
        simp only [mul_left_comm (ArchimedeanPrimalKernel P' Q s _)]
      simp only [mul_sub, mul_left_comm (ArchimedeanPrimalKernel P' Q s _)]
      rw [integral_sub (j1.const_mul p) (j2.const_mul q), integral_const_mul, integral_const_mul, fu]
      simp only [aP (P', Q) _ s (by linarith), mul_left_comm (wd ω S m _), integral_const_mul]
      refine mul_left_cancel₀ (R0 s) ?_
      rw [← ha, ← hb]
      linear_combination ArchimedeanPrincipalSeriesGammaFactor ee uu ll zz s * En (P', Q) s
    rw [← ha, ← hb] at this
    linear_combination this
  have all := congrFun (C4.ext_lR ((dG'.mul da).mul_const _) ((dG.mul db).mul_const _) (ev_lR.2 ⟨σ₀, fin⟩))
  have u0 : (∏ v ∈ S, cε v) * V * φω 1 ≠ 0 := mul_ne_zero (mul_ne_zero ε0 V0) (mul_ne_zero hφ1 (Units.ne_zero _))
  have p1 : φω 1 = φ 1 := by
    have : adelicDet (1 : G k n) = 1 := by simpa using AutomorphicRepresentationsGL.adelicDet_mul (1 : G k n) 1
    simp only [hφω, this, map_one, Units.val_one, mul_one]
  have p2 : ψ 1 = ∫ y, GodementJacquetArchimedean.w0 ω S m y * φ (1, starGL y) ∂μf := integral_congr_ae (.of_forall fun y => by
    simp only [hφω, one_mul]
    rw [show wd ω S m y = GodementJacquetArchimedean.w0 ω S m y * (((ω.χ (1, GeneralLinearGroup.det (starGL y)))⁻¹ : ℂˣ) : ℂ) from rfl,
      show adelicDet ((1, starGL y) : G k n) = (1, GeneralLinearGroup.det (starGL y)) by simp [adelicDet]; exact ⟨rfl, rfl⟩,
      Units.val_inv_eq_inv_val]
    field_simp)
  rw [dual HX MX μf S ω ω₀ γ hr (hcc φ hφ) fun y p => by simpa using hJr y p 1] at p2
  have p3 : (∏ v ∈ S, (qv v : ℂ) ^ (N v * (((n : ℂ) + 1) / 2))) * ∏ v ∈ S, (ω₀.loc v (γ v) : ℂ) *
      (ω.loc v (γ v) * gM v (ω.loc v) (γ v) (r v) 1) ^ n * (qv v : ℂ) ^ (-((localCharacterConductorExponent v (ω.loc v) : ℂ) * n * (n - 1) / 2)) =
      (∏ v ∈ S, (qv v : ℂ) ^ ((additiveConductorExponent v : ℂ) * n * n / 2)) * ∏ v ∈ S, cε v := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have : (qv v : ℂ) ^ (N v * (((n : ℂ) + 1) / 2)) * (qv v : ℂ) ^ (-((localCharacterConductorExponent v (ω.loc v) : ℂ) * n * (n - 1) / 2)) =
        (qv v : ℂ) ^ ((additiveConductorExponent v : ℂ) * n * n / 2) * ((qv v : ℂ) ^ ((localCharacterConductorExponent v (ω.loc v) : ℂ) + (additiveConductorExponent v : ℂ) / 2)) ^ n := by
      rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ (q0 v), ← Complex.cpow_add _ _ (q0 v), ← hN]
      congr 1; push_cast; ring
    rw [hcε]
    simp only [mul_pow]
    linear_combination (ω₀.loc v (γ v) : ℂ) * (ω.loc v (γ v) : ℂ) ^ n * gM v (ω.loc v) (γ v) (r v) 1 ^ n * this
  have p4 : (2 : ℂ) ^ (n * n * Fintype.card (CP k)) * (2⁻¹ : ℂ) ^ (n * n * Fintype.card (CP k)) = 1 := by
    rw [← mul_pow]; simp
  have p5 : M * ψ 1 = archimedeanRootNumber ee ll * ((∏ v ∈ S, cε v) * V * φω 1) := by
    rw [p2, p1, hM, hV, hεA]
    generalize (μf {y | inJ S m y}).toReal = a at *
    linear_combination (c * a * φ 1 * archimedeanRootNumber ee ll) * (cΦ * (2⁻¹ : ℂ) ^ (n * n * Fintype.card (CP k)) * p3 +
      (∏ v ∈ S, cε v) * ((2⁻¹ : ℂ) ^ (n * n * Fintype.card (CP k)) * hcΦ S hψ + p4))
  intro s
  have := all s
  simp only [Pi.mul_apply, iGam, ← sub_eq_add_neg, p5] at this
  refine mul_right_cancel₀ u0 ?_
  linear_combination this
end RankinSelbergTheory.GodementJacquetExactConstant
end
end
section
open NumberField Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetExactConstant
open SymplecticTransfer AutomorphicRepresentationsGL RankinSelbergTheory.E5 RankinSelbergTheory.GodementJacquetArchimedean C4
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
theorem godementJacquet_constant_identity (H : OneX) (DX : StabilityExactConstant) (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (χ : Cusp k (Fin 1)) (e u l z e' u' l' z' a b)
    (hn : 0 < n) (hu : π.Unitary) (hχ : χ.Unitary) (I : Ind π e u l z) (I' : Ind χ e' u' l' z') (G : Gam π χ a b) : ∀ s,
    a s * ((∏ w, ∏ i, iR (e w i + e' w 0) (1 - s - (u w i + u' w 0))) * ∏ w, ∏ i, iC (l w i + l' w 0) (1 - s - (z w i + z' w 0))) =
      archimedeanRootNumber (fun w i => e w i + e' w 0) (fun w i => l w i + l' w 0) * b s *
      ((∏ w, ∏ i, iR (e w i + e' w 0) (s + (u w i + u' w 0))) * ∏ w, ∏ i, iC (l w i + l' w 0) (s + (z w i + z' w 0))) := by
  have F := Main.facEx
  obtain ⟨c, rfl⟩ := exists_hecke χ
  obtain ⟨D⟩ := exDat F HeckeEigenvalueBound.crude_holds₂ hn one_pos hu hχ
  obtain ⟨φ, m1, sc, φ1⟩ := CuspFormTwists.ex_sc F HeckeEigenvalueBound.crude_holds₂ hn hu
  obtain ⟨U, Uo, Uf⟩ := sc.lev
  obtain ⟨C, hC⟩ := sc.bd 0
  obtain ⟨S₁, M, hM⟩ := LevelSatakeConductor.level k n U Uo
  obtain ⟨ω₀, cc⟩ := π.exists_cc
  choose N₁ hN₁ using fun v => LocalMatrixFourier.gammaFactorStability_holds k v n (π.loc v) hn (D.g v).good (D.g v).gen
  choose N₂ hN₂ using fun v => DX k v n (π.loc v) _ hn (D.g v).good (D.g v).gen ((LocalCoefficients.locF_holds k n π v).2.2.2.2.2.1 ω₀ cc)
  obtain ⟨N₀, n1, n2⟩ : ∃ N₀ : Pl k → ℕ, (∀ v, N₁ v ≤ N₀ v) ∧ ∀ v, N₂ v ≤ N₀ v :=
    ⟨fun v => max (N₁ v) (N₂ v), fun v => le_max_left _ _, fun v => le_max_right _ _⟩
  obtain ⟨v₀⟩ : Nonempty (Pl k) := inferInstance
  obtain ⟨S, η, hS, -, t, ηu, ηc⟩ := LocalMatrixFourier.exEta k (insert v₀ (D.S ∪ S₁)) fun v => max (N₀ v) (max (2 * M + 2) (localCharacterConductorExponent v (c.loc v) + 1))
  have s1 : ∀ v ∉ S, v ∉ D.S := fun v h z => h (hS (by simp [z]))
  have lc : ∀ v, (c.hmul η).loc v = c.loc v * η.loc v := fun v => MonoidHom.ext fun x => by
    simp [Hecke.loc_apply, Hecke.hmul]
  have cd : ∀ v ∈ S, localCharacterConductorExponent v ((c.hmul η).loc v) = localCharacterConductorExponent v (η.loc v) := fun v hv => by
    rw [lc, LevelSatakeConductor.condMul k v _ _ (c.loc_cont v) (by have := ηc v hv; omega)]
  have ur : ∀ v ∉ S, ∀ x : (Fv k v)ˣ, ‖(x : Fv k v)‖ = 1 → (c.hmul η).loc v x = 1 := fun v hv x hx => by
    rw [lc, MonoidHom.mul_apply, ηu v hv x hx, (((LocalCoefficients.BaseChangeRankOne.one_loc c v).hecke (c.loc_cont v) _).1 (D.h' v (s1 v hv))).1 x hx, one_mul]
  have un : ∀ x, ‖((c.hmul η).χ x : ℂ)‖ = 1 := fun x => by
    simp [Hecke.hmul, c.unitary_iff.1 hχ x, η.unitary_iff.1 (CuspFormTwists.unit_triv t) x]
  obtain ⟨P, Pd, ε, J, j1, j2⟩ := twistedJPSSLocalFactorData_of_factors_exist F k n π (c.hmul η) S D.α hn hu (fun v hv => ⟨D.h v (s1 v hv), ur v hv, D.u v (s1 v hv)⟩)
    fun v hv ρ P Pd ε => hN₁ v _ ρ P Pd ε (Hecke.loc_cont _ v)
      (by rw [cd v hv]; exact (n1 v).trans ((le_max_left _ _).trans (ηc v hv)))
  choose! γ g1 g2 using fun v (hv : v ∈ S) => hN₂ v ((c.hmul η).loc v) (Hecke.loc_cont _ v)
    (by rw [cd v hv]; exact (n2 v).trans ((le_max_left _ _).trans (ηc v hv)))
  obtain ⟨a₀, b₀, fe⟩ := Main.fe k n 1 π c.cusp hn one_pos hu hχ
  have G₀ := fe π c.cusp hu hχ (WhittakerModels.same_self _) (WhittakerModels.same_self _)
  have G₁ := fe π (c.hmul η).cusp hu ((Hecke.unitary_iff _).2 un) (WhittakerModels.same_self _)
    (Hecke.cusp_tw c η ▸ CuspFormTwists.same_tw (WhittakerModels.same_self _) t)
  obtain ⟨Cα, hα⟩ := HeckeEigenvalueBound.crude_holds₂ k n π hu
  have q1 : ∀ v : Pl k, 1 ≤ qv v ^ |Cα| := fun v => Real.one_le_rpow (one_lt_residueCard₇ v).le (abs_nonneg _)
  have q2 : ∀ v : Pl k, qv v ^ Cα ≤ qv v ^ |Cα| := fun v => Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le (le_abs_self _)
  have lv : ∀ y : GF k n, inJ S (fun v => localCharacterConductorExponent v (η.loc v) / 2) y → ∀ v, Loc.cp v y ∈ IntegralGLSubgroup v (Fin n) :=
    fun y hy v => by
      by_cases p : v ∈ S
      · have := ηc v p
        exact principalCongruenceSubgroupGL_le₄ _ ((mem_principalCongruenceSubgroupGL_pos (show 0 < localCharacterConductorExponent v (η.loc v) / 2 by omega)).2 fun a b => by
          simpa [Matrix.sub_apply] using hy.1 v p a b)
      · exact hy.2 v p
  have h := H k n π (c.hmul η) ω₀ _ _ _ _ S (fun v => (localCharacterConductorExponent v (η.loc v) + 1) / 2) (fun v => localCharacterConductorExponent v (η.loc v) / 2) γ φ C D.α Cα P Pd ε a₀ b₀ hn
    ⟨v₀, hS (by simp)⟩ hu cc un (CuspFormTwists.ind_tw I (indTw k c η _ _ _ _ t I')) (fun v hv => ⟨g1 v hv, by
      have := ηc v hv
      rw [cd v hv]; omega⟩) ur (fun v hv => D.u v (s1 v hv)) m1 sc.cont (A1.RightDerivativesBounded.norm hC) φ1
    (fun y hy g => Uf y (hM y (fun v hv i j => (hy.1 v (hS (by simp [hv])) i j).trans (LocalMatrixFourier.inv_qv_pow_le_inv_qv_pow_of_le v (by
      have := ηc v (hS (by simp [hv])); beta_reduce; omega))) fun v _ => lv y hy v) g) (fun v hv => D.h v (s1 v hv))
    (fun v hv i => hα v _ (D.h v (s1 v hv)) i) J j1 (fun v hv => g2 v hv _ _ _ _ _ (by have := ηc v hv; omega)
      (by rw [cd v hv]; omega) ((LocalCoefficients.BaseChangeRankOne.one_loc (c.hmul η) v).iso (LocalCoefficients.BaseChangeRankOne.one_chr _)) (areFiniteLocalFactors_iff_isLocalFactorData.1 J v)) G₁
    (eulerProductNonvanishing_holds k P S |Cα| n 1 D.α _ (fun v hv => (j2 v hv).1) fun v hv => ⟨(j1 v hv).1,
      fun i => (hα v _ (D.h v (s1 v hv)) i).1.trans (q2 v), fun _ => by rw [Hecke.loc_apply, un]; exact q1 v⟩)
  have := differentiable_iR₂
  have := differentiable_iC_int
  exact entire_cancel_of_proportional G₀.1 G.1 G.2.1 (by fun_prop) (by fun_prop) G₀.2.2.1 h (gam_uniq D hn one_pos (gam_iff.1 G) (gam_iff.1 G₀))
theorem cod_ne {f : ℂ → ℂ} (d : Differentiable ℂ f) (h : f ≠ 0) : ∀ᶠ s in codiscrete ℂ, f s ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  exact AnalyticOnNhd.preimage_zero_mem_codiscrete (fun z _ => d.analyticAt z) hx
theorem godementJacquet_exact_of_pieces (H : OneX) (DX : StabilityExactConstant) : ArchimedeanWhittakerTheory.ExactGodementJacquetGamma := by
  rintro k _ n m π χ e u l z e' u' l' z' a b hn - rfl hu hχ I I' G
  have h := godementJacquet_constant_identity H DX k n π χ e u l z e' u' l' z' a b hn hu hχ I I' G
  have d1 := differentiable_iR₂
  have d2 := differentiable_iC_int
  have r : ∀ e (c : ℂ), ∀ᶠ s in codiscrete ℂ, iR e (1 - s - c) ≠ 0 := fun e c => cod_ne (by have := d1 e; fun_prop) fun p =>
    inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (s := 1 + (e % 2 : ℕ)) (by simp; positivity)) (by simpa [iR] using congrFun p (-c))
  have t : ∀ l (c : ℂ), ∀ᶠ s in codiscrete ℂ, iC l (1 - s - c) ≠ 0 := fun l c => cod_ne (by have := d2 l; fun_prop) fun p => by
    have := congrFun p (-c)
    simp only [sub_neg_eq_add, add_sub_cancel_right, iC, Pi.zero_apply, inv_eq_zero, ← Complex.Gammaℝ_mul_Gammaℝ_add_one] at this
    exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; positivity))
      (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; positivity)) this
  filter_upwards [cod_ne G.2.1 G.2.2.2.1, eventually_all.2 fun w => eventually_all.2 fun i => r (e w i + e' w 0) (u w i + u' w 0),
    eventually_all.2 fun w => eventually_all.2 fun i => t (l w i + l' w 0) (z w i + z' w 0)] with s p1 p2 p3
  have q2 := Finset.prod_ne_zero_iff.2 fun w (_ : w ∈ Finset.univ) => Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => p2 w i
  have q3 := Finset.prod_ne_zero_iff.2 fun w (_ : w ∈ Finset.univ) => Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => p3 w i
  simp only [Pi.div_apply, ArchimedeanWhittakerTheory.TateGammaProduct, Fin.prod_univ_one, BaseChangeAndInduction.gR, BaseChangeAndInduction.gC, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [div_mul_div_comm, div_eq_div_iff p1 (mul_ne_zero q2 q3), h s, archimedeanRootNumber]
  ring
theorem exactGodementJacquetGamma_holds : ArchimedeanWhittakerTheory.ExactGodementJacquetGamma := godementJacquet_exact_of_pieces (oneX RankinSelbergTheory.gj1.archimedeanExactConstant_holds RankinSelbergTheory.gj2.globalTestFunctionExactConstant_holds RankinSelbergTheory.gj1.congruenceTestFourierTransform_holds RankinSelbergTheory.GodementJacquetMatrixShift.matrixGaussSumEvaluation_holds) RankinSelbergTheory.gj3.stabilityExactConstant_holds
end RankinSelbergTheory.GodementJacquetExactConstant
end
end
