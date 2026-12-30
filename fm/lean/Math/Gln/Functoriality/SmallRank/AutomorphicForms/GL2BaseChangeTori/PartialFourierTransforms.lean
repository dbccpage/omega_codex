import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.SchwartzBruhatPureTensors
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.SchwartzBruhatCalculus
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.PartialFourierSchwartz
import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.LatticeSumBounds
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.OrbitalIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.GlobalStatement
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.SectionFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.SplittingStatement
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzBruhatSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar trI)
open RankinSelbergTheory (G ArchimedeanGL₃ AdelicRowVector ArchimedeanRowVector μV μI μf IsRationalFundamentalDomain inf ad adI lr iT Lev wt FT ArchimedeanFourierTransform₂ Ff RapidDecayWithFourier pureTensor₃ rv)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem schwartz_pullback_jn (T : ArchimedeanRowVector K κ →L[ℝ] ArchimedeanRowVector K ι) (c : ArchimedeanRowVector K ι) (U : (κ → FiniteAdeles₄ K) → ι → FiniteAdeles₄ K) (hT : ∀ x, ‖x‖ ≤ ‖T x + c‖)
    (hl : ∀ (L : ℕ) z, (∀ i, (L : FiniteAdeles₄ K) * U z i ∈ IntegralFiniteAdeles₃ K) → ∀ i, (L : FiniteAdeles₄ K) * z i ∈ IntegralFiniteAdeles₃ K)
    (hu : ∀ (L : ℕ) z (u : κ → FiniteAdeles₄ K), (∀ i, u i ∈ IntegralFiniteAdeles₃ K) → ∃ u' : ι → FiniteAdeles₄ K, (∀ i, u' i ∈ IntegralFiniteAdeles₃ K) ∧
      U (fun i => z i + L * u i) = fun i => U z i + L * u' i) {Φ : AdelicRowVector K ι → ℂ} (h : IsAdelicSchwartzBruhat Φ) :
    IsAdelicSchwartzBruhat fun p : AdelicRowVector K κ => Φ (jn (T (inf p) + c) (U (RankinSelbergTheory.fin p))) := by
  obtain ⟨L, L0, a, b, c', d⟩ := h
  have hs : ∀ z, ContDiff ℝ ∞ (fun w => (fun a => Φ (jn a z)) (w + c)) := fun z => (c' z).comp (contDiff_id.add contDiff_const)
  have sm : ∀ z, (fun x : ArchimedeanRowVector K κ => Φ (jn (T x + c) z)) = (fun w => (fun a => Φ (jn a z)) (w + c)) ∘ T := fun z => rfl
  refine ⟨L, L0, fun p e => hl L _ fun i => a _ e i, fun x z u hu' => ?_, fun z => ?_, fun m N => ?_⟩
  · obtain ⟨u', h1, h2⟩ := hu L z u hu'
    show Φ (jn (T x + c) (U fun i => z i + L * u i)) = Φ (jn (T x + c) (U z))
    rw [h2]; exact b _ _ _ h1
  · show ContDiff ℝ ∞ fun x : ArchimedeanRowVector K κ => Φ (jn (T x + c) (U z))
    rw [sm]
    exact (hs _).comp T.contDiff
  · obtain ⟨C, hC⟩ := d m N
    have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0 0)) (by positivity)
    refine ⟨C * ‖T‖ ^ m, fun x z => ?_⟩
    show ‖iteratedFDeriv ℝ m (fun x : ArchimedeanRowVector K κ => Φ (jn (T x + c) (U z))) x‖ ≤ _
    rw [sm, T.iteratedFDeriv_comp_right (hs _) x (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show iteratedFDeriv ℝ m (fun w => (fun a => Φ (jn a (U z))) (w + c)) (T x) = iteratedFDeriv ℝ m (fun a => Φ (jn a (U z))) (T x + c) from
      iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun a => Φ (jn a (U z))) m c (T x)]
    have n2 : (1 + ‖T x + c‖) ^ (-(N : ℝ)) ≤ (1 + ‖x‖) ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith [hT x]) N)
    calc _ ≤ C * (1 + ‖T x + c‖) ^ (-(N : ℝ)) * ‖T‖ ^ m := by gcongr; exact hC _ _
      _ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) * ‖T‖ ^ m := by gcongr
      _ = _ := by ring
def inC (K : Type) [Field K] (ι κ : Type) : ArchimedeanRowVector K ι →L[ℝ] ArchimedeanRowVector K (ι ⊕ κ) := by
  classical
  exact ContinuousLinearMap.pi fun s => Sum.rec (fun i => ContinuousLinearMap.proj i) (fun _ => 0) s
theorem isAdelicSchwartzBruhat_slice {Φ : AdelicRowVector K (ι ⊕ κ) → ℂ} (h : IsAdelicSchwartzBruhat Φ) (y : AdelicRowVector K κ) : IsAdelicSchwartzBruhat fun x : AdelicRowVector K ι => Φ (Sum.elim x y) := by
  have := schwartz_pullback_jn (inC K ι κ) (Sum.elim 0 (inf y)) (fun z => Sum.elim z (RankinSelbergTheory.fin y)) (fun x => ?_) (fun L z h i => h (.inl i))
    (fun L z u hu => ⟨Sum.elim u 0, ?_, ?_⟩) h
  · convert this using 3 with p
    funext s; rcases s with i | i
    · exact Prod.ext (by simp [inC, inf, jn]) rfl
    · exact Prod.ext (by simp [inC, inf, jn]) rfl
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ (Sum.inl i : ι ⊕ κ))
    show _ = ‖x i + 0‖
    rw [add_zero]
  · rintro (i | i)
    · exact hu i
    · exact zero_mem _
  · funext s; rcases s with i | i
    · rfl
    · simp
theorem schwartz_reindex (e : κ ≃ ι) {Φ : AdelicRowVector K ι → ℂ} (h : IsAdelicSchwartzBruhat Φ) : IsAdelicSchwartzBruhat fun x : AdelicRowVector K κ => Φ (x ∘ e.symm) := by
  have := schwartz_pullback_jn (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e.symm i)) (0 : ArchimedeanRowVector K ι) (fun z => z ∘ e.symm)
    (fun x => ?_) (fun L z h i => by simpa using h (e i)) (fun L z u hu => ⟨u ∘ e.symm, fun i => hu _, rfl⟩) h
  · convert this using 3 with p
    funext s; simp [jn, inf, RankinSelbergTheory.fin]
  · rw [add_zero]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ (e i))
    simp
def PartialFourierTransform₃ (Φ : AdelicRowVector K (ι ⊕ κ) → ℂ) (p : AdelicRowVector K (ι ⊕ κ)) : ℂ := FT (fun x => Φ (Sum.elim x (p ∘ .inr))) (p ∘ .inl)
def ArchimedeanPartialFourier (a : ArchimedeanRowVector K (ι ⊕ κ) → ℂ) (z : ArchimedeanRowVector K (ι ⊕ κ)) : ℂ := ArchimedeanFourierTransform₂ (fun x => a (Sum.elim x (z ∘ .inr))) (z ∘ .inl)
def FinitePartialFourier (b : (ι ⊕ κ → FiniteAdeles₄ K) → ℂ) (y : ι ⊕ κ → FiniteAdeles₄ K) : ℂ := Ff (fun x => b (Sum.elim x (y ∘ .inr))) (y ∘ .inl)
theorem inf_elim (x : AdelicRowVector K ι) (y : AdelicRowVector K κ) : inf (Sum.elim x y) = Sum.elim (inf x) (inf y) := by
  funext s; rcases s with i | i <;> rfl
theorem fin_elim (x : AdelicRowVector K ι) (y : AdelicRowVector K κ) : RankinSelbergTheory.fin (Sum.elim x y) = Sum.elim (RankinSelbergTheory.fin x) (RankinSelbergTheory.fin y) := by
  funext s; rcases s with i | i <;> rfl
theorem partialFourier_ten (a : ArchimedeanRowVector K (ι ⊕ κ) → ℂ) (b : (ι ⊕ κ → FiniteAdeles₄ K) → ℂ) : PartialFourierTransform₃ (pureTensor₃ a b) = pureTensor₃ (ArchimedeanPartialFourier a) (FinitePartialFourier b) := funext fun p => by
  have : (fun x : AdelicRowVector K ι => pureTensor₃ a b (Sum.elim x (p ∘ .inr))) =
      pureTensor₃ (fun x => a (Sum.elim x (inf p ∘ .inr))) (fun x => b (Sum.elim x (RankinSelbergTheory.fin p ∘ .inr))) := funext fun x => by
    rw [pureTensor₃, inf_elim, fin_elim]; rfl
  rw [PartialFourierTransform₃, this, RankinSelbergTheory.D.fourier_pure_tensor]; rfl
def eC (K : Type) [Field K] (ι κ : Type) : ArchimedeanRowVector K (ι ⊕ κ) ≃L[ℝ] ArchimedeanRowVector K κ × ArchimedeanRowVector K ι := ContinuousLinearEquiv.equivOfInverse
  ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inr i)).prod (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)))
  ((inC K ι κ).comp (ContinuousLinearMap.snd ℝ _ _) + (by
    classical
    exact ContinuousLinearMap.pi fun s => Sum.rec (fun _ => 0) (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)) s))
  (fun z => by funext s; rcases s with i | i <;> simp [inC])
  (fun z => by ext i <;> simp [inC])
theorem eC_apply_eq_pair (z : ArchimedeanRowVector K (ι ⊕ κ)) : eC K ι κ z = (z ∘ .inr, z ∘ .inl) := rfl
theorem eC_symm_apply (z : ArchimedeanRowVector K κ) (x : ArchimedeanRowVector K ι) : (eC K ι κ).symm (z, x) = Sum.elim x z := by
  exact (eC K ι κ).symm_apply_eq.2 (by simp [eC_apply_eq_pair])
theorem eC_apply₂ (z : ArchimedeanRowVector K (ι ⊕ κ)) : eC K ι κ z = (z ∘ .inr, z ∘ .inl) := rfl
def TraceBilinearForm (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] : ArchimedeanRowVector K ι →L[ℝ] ArchimedeanRowVector K ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ((2 * Real.pi) • RankinSelbergTheory.D.TraceDotBilinForm (K := K) (ι := ι)))
theorem traceBilinearForm_apply₂ (x y : ArchimedeanRowVector K ι) : TraceBilinearForm K ι x y = 2 * Real.pi * trI (x ⬝ᵥ y) := by
  show (2 * Real.pi) * trI (y ⬝ᵥ x) = _
  rw [dotProduct_comm]
theorem exists_schwartzMap_eq_Ai (a : SchwartzMap (ArchimedeanRowVector K (ι ⊕ κ)) ℂ) : ∃ A : SchwartzMap (ArchimedeanRowVector K (ι ⊕ κ)) ℂ, ⇑A = ArchimedeanPartialFourier a := by
  obtain ⟨Q, hQ⟩ := CyclicBaseChange.E.PartialFourierSchwartz.pft (TraceBilinearForm K ι) (μI K ι) (fun y h => RankinSelbergTheory.D.eq_zero_of_trI_dotProduct fun x => by
    have := h x
    rw [traceBilinearForm_apply₂] at this
    simpa [Real.pi_ne_zero] using this) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (eC K ι κ).symm a)
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (eC K ι κ) Q, funext fun z => ?_⟩
  show Q (eC K ι κ z) = _
  rw [hQ, ArchimedeanPartialFourier, RankinSelbergTheory.ArchimedeanFourierTransform₂]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [CyclicBaseChange.E.PartialFourierSchwartz.ph, traceBilinearForm_apply₂, eC_apply₂, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, eC_symm_apply]
  rw [mul_comm, Circle.coe_exp, dotProduct_comm]

theorem mul_mem_integral_of_fourier_ne_zero {b : (ι → FiniteAdeles₄ K) → ℂ} {M P : ℕ} (hP : ∀ y : FiniteAdeles₄ K, (∀ u ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (u * y) = 1) → (P : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K)
    (hM : ∀ u : ι → FiniteAdeles₄ K, (∀ i, u i ∈ IntegralFiniteAdeles₃ K) → ∀ x, b (x + (M : FiniteAdeles₄ K) • u) = b x) {y : ι → FiniteAdeles₄ K} (c : Ff b y ≠ 0) (i : ι) :
    ((P * M : ℕ) : FiniteAdeles₄ K) * y i ∈ IntegralFiniteAdeles₃ K := by
  rw [Nat.cast_mul, mul_assoc]
  refine hP _ fun u hu => Circle.ext (mul_left_cancel₀ c ?_)
  have := integral_add_right_eq_self (μ := μf K ι) (fun x => b x * finiteAdeleAddChar (x ⬝ᵥ y)) ((M : FiniteAdeles₄ K) • Pi.single i u)
  simp only [hM (Pi.single i u) fun j => by
    by_cases e : j = i <;> simp [e, hu, zero_mem], add_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul, ← mul_assoc,
    integral_mul_const, smul_dotProduct, single_dotProduct, smul_eq_mul] at this
  rw [← mul_assoc, mul_comm u, Circle.coe_one, mul_one]; exact this
theorem finiteSchwartzBruhat_Bi {b : (ι ⊕ κ → FiniteAdeles₄ K) → ℂ} (h : FiniteSchwartzBruhat b) : FiniteSchwartzBruhat (FinitePartialFourier b) := by
  obtain ⟨N, β, hN, -, hb⟩ := h.lev
  obtain ⟨M, M0, hM⟩ := h.inv
  obtain ⟨P, P0, hP⟩ := RankinSelbergTheory.D.exists_level_annihilator_integers (K := K)
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, HasCompactSupport.intro (RankinSelbergTheory.D.isCompact_hasFiniteAdelicLevel (Nat.mul_pos hN (Nat.mul_pos P0 M0))) fun y hy => ?_⟩
  · have D0 : ((N * M : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.mul_pos hN M0).ne'
    have e : algebraMap K (FiniteAdeles₄ K) ((N * M : ℕ) : K)⁻¹ * ((N * M : ℕ) : FiniteAdeles₄ K) = 1 := by
      rw [← map_natCast (algebraMap K (FiniteAdeles₄ K)), ← map_mul, inv_mul_cancel₀ D0, map_one]
    have : ∀ᶠ z in 𝓝 y, ∀ s, algebraMap K (FiniteAdeles₄ K) ((N * M : ℕ) : K)⁻¹ * (z s - y s) ∈ IntegralFiniteAdeles₃ K := eventually_all.2 fun s =>
      (isOpen_integralFiniteAdeles₄.preimage (f := fun z : ι ⊕ κ → FiniteAdeles₄ K => algebraMap K (FiniteAdeles₄ K) ((N * M : ℕ) : K)⁻¹ * (z s - y s)) (by fun_prop)).mem_nhds
        (by simp [zero_mem])
    refine this.mono fun z hz => integral_congr_ae (.of_forall fun x => ?_)
    set w : ι ⊕ κ → FiniteAdeles₄ K := fun s => algebraMap K (FiniteAdeles₄ K) ((N * M : ℕ) : K)⁻¹ * (z s - y s) with hw
    have hzy : ∀ s, z s - y s = ((N * M : ℕ) : FiniteAdeles₄ K) * w s := fun s => by
      rw [hw]; simp only; rw [← mul_assoc, mul_comm ((N * M : ℕ) : FiniteAdeles₄ K), e, one_mul]
    have e1 : b (Sum.elim x (z ∘ .inr)) = b (Sum.elim x (y ∘ .inr)) := by
      have := hM (Sum.elim 0 fun k => (N : FiniteAdeles₄ K) * w (.inr k)) (by
        rintro (i | k)
        · exact zero_mem _
        · exact mul_mem (natCast_mem _ _) (hz _)) (Sum.elim x (y ∘ .inr))
      rw [← this]
      congr 1
      funext s; rcases s with i | k
      · simp
      · have := hzy (.inr k)
        simp only [Function.comp, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast at this
        rw [← mul_assoc, mul_comm (M : FiniteAdeles₄ K), ← this]; ring
    beta_reduce
    rw [e1]
    by_cases c : b (Sum.elim x (y ∘ .inr)) = 0
    · simp [c]
    rw [← add_sub_cancel (y ∘ .inl) (z ∘ .inl), dotProduct_add, AddChar.map_add_eq_mul,
      RankinSelbergTheory.D.finiteAddChar_eq_one_of_integral (x := x ⬝ᵥ (z ∘ .inl - y ∘ .inl)) (sum_mem fun i _ => ?_)]
    · simp
    · have l := (hb _).2 c (.inl i)
      have := mul_mem l (mul_mem (natCast_mem (IntegralFiniteAdeles₃ K) M) (hz (.inl i)))
      have k := hzy (.inl i)
      push_cast at k
      simp only [Sum.elim_inl] at this
      simp only [Pi.sub_apply, Function.comp, k]
      rw [show x i * ((N : FiniteAdeles₄ K) * M * w (.inl i)) = (N : FiniteAdeles₄ K) * x i * ((M : FiniteAdeles₄ K) * w (.inl i)) by ring]
      exact this
  · by_contra c
    refine hy fun s => ?_
    rcases s with i | k
    · have := mul_mem_integral_of_fourier_ne_zero hP (b := fun x => b (Sum.elim x (y ∘ .inr))) (M := M) (fun u hu x => by
        have := hM (Sum.elim u 0) (by
          rintro (i | k)
          · exact hu i
          · exact zero_mem _) (Sum.elim x (y ∘ .inr))
        rw [← this]
        congr 1
        funext s; rcases s with i | k <;> simp) c i
      have := mul_mem (natCast_mem (IntegralFiniteAdeles₃ K) N) this
      simpa [mul_assoc] using this
    · obtain ⟨x, hx⟩ : ∃ x, b (Sum.elim x (y ∘ .inr)) ≠ 0 := by
        by_contra d
        push Not at d
        exact c (by simp [FinitePartialFourier, RankinSelbergTheory.Ff, d])
      have := mul_mem (natCast_mem (IntegralFiniteAdeles₃ K) (P * M)) ((hb _).2 hx (.inr k))
      simp only [Sum.elim_inr, Function.comp] at this
      rw [← mul_assoc, ← Nat.cast_mul, mul_comm (P * M)] at this
      exact this
end SchwartzBruhatSlices
end E
end CyclicBaseChange
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzBruhatSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar trI)
open RankinSelbergTheory (G ArchimedeanGL₃ AdelicRowVector ArchimedeanRowVector μV μI μf IsRationalFundamentalDomain inf ad adI lr iT Lev wt FT ArchimedeanFourierTransform₂ Ff RapidDecayWithFourier pureTensor₃ rv)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)

open CyclicBaseChange.E.TateIntegralConvergence (IsFiniteSumOfPureTensors)
variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem integrable_of_isAdelicSchwartzBruhat {Φ : AdelicRowVector K ι → ℂ} (h : IsAdelicSchwartzBruhat Φ) : Integrable Φ (μV K ι) := (TateIntegralConvergence.Sch.fs h).sb.1.int
theorem isAdelicSchwartzBruhat_partialFourier {Φ : AdelicRowVector K (ι ⊕ κ) → ℂ} (h : IsAdelicSchwartzBruhat Φ) : IsAdelicSchwartzBruhat (PartialFourierTransform₃ Φ) := by
  refine ((TateIntegralConvergence.Sch.fs h) (fun Ψ => IsAdelicSchwartzBruhat Ψ ∧ IsAdelicSchwartzBruhat (PartialFourierTransform₃ Ψ)) ⟨TateIntegralConvergence.isAdelicSchwartzBruhat_zero, ?_⟩ fun a b Ψ hb ih => ⟨TateIntegralConvergence.isAdelicSchwartzBruhat_add (TateIntegralConvergence.isAdelicSchwartzBruhat_tensor₂ a hb) ih.1, ?_⟩).2
  · have : PartialFourierTransform₃ (0 : AdelicRowVector K (ι ⊕ κ) → ℂ) = 0 := funext fun p => by simp [PartialFourierTransform₃, FT]
    rw [this]; exact TateIntegralConvergence.isAdelicSchwartzBruhat_zero
  · obtain ⟨A, hA⟩ := exists_schwartzMap_eq_Ai a
    have e : PartialFourierTransform₃ (pureTensor₃ a b + Ψ) = pureTensor₃ A (FinitePartialFourier b) + PartialFourierTransform₃ Ψ := funext fun p => by
      have : (fun x : AdelicRowVector K ι => (pureTensor₃ a b + Ψ) (Sum.elim x (p ∘ .inr))) = (fun x => pureTensor₃ a b (Sum.elim x (p ∘ .inr))) + fun x => Ψ (Sum.elim x (p ∘ .inr)) := rfl
      rw [PartialFourierTransform₃, this, RankinSelbergTheory.adelicFourierTransform_add (integrable_of_isAdelicSchwartzBruhat (isAdelicSchwartzBruhat_slice (TateIntegralConvergence.isAdelicSchwartzBruhat_tensor₂ a hb) _)) (integrable_of_isAdelicSchwartzBruhat (isAdelicSchwartzBruhat_slice ih.1 _)), hA, ← partialFourier_ten]
      rfl
    rw [e]
    exact TateIntegralConvergence.isAdelicSchwartzBruhat_add (TateIntegralConvergence.isAdelicSchwartzBruhat_tensor₂ A (finiteSchwartzBruhat_Bi hb)) ih.2
end CyclicBaseChange.E.SchwartzBruhatSlices
namespace CyclicBaseChange.E
open Matrix
open RankinSelbergTheory (AdelicRowVector)
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂)
theorem schwartzClosure_holds : SchwartzClosure := fun K _ _ ι κ _ _ _ _ => by
  refine ⟨fun Φ g h => ?_, fun Φ e h => SchwartzBruhatSlices.schwartz_reindex e h, fun Φ h => ⟨fun y => SchwartzBruhatSlices.isAdelicSchwartzBruhat_slice h y, SchwartzBruhatSlices.isAdelicSchwartzBruhat_partialFourier h⟩,
    fun Φ h => ?_, fun S g Φ hg h => PartialFourierSchwartz.isAdelicSchwartzBruhat_tensor_of_away hg h⟩
  · have e1 : (adelicMatrixHom₂ g)ᵀ * (adelicMatrixHom₂ g⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]
    have e2 : (adelicMatrixHom₂ g⁻¹)ᵀ * (adelicMatrixHom₂ g)ᵀ = 1 := by rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
    have := PartialFourierSchwartz.sch_comp_mulVec e1 e2 h
    simpa only [Matrix.mulVec_transpose] using this
  · obtain ⟨L, L0, hL⟩ := (PartialFourierSchwartz.sch_iff_isSchwartzBruhatWithBounds Φ).1 h
    obtain ⟨M, hM⟩ := hL 0 0
    exact ⟨PartialFourierSchwartz.isSchwartzBruhatWithBounds_cont L0 hM, (TateIntegralConvergence.Sch.fs h).sb⟩
end CyclicBaseChange.E
end
end
section
open MeasureTheory Filter Topology
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzBruhatSlices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem ex_major (C : ℕ → ℝ) (C0 : ∀ N, 0 ≤ C N) : ∃ A : SchwartzMap E ℂ, ∀ (z : E) (y : ℝ), (∀ N : ℕ, y ≤ C N * (1 + ‖z‖) ^ (-(N : ℝ))) → y ≤ ‖A z‖ := by
  let ρ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, by norm_num⟩
  let g : E → ℂ := fun z => (ρ z : ℂ)
  have gs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp ρ.contDiff
  have gc : HasCompactSupport g := ρ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have gt : ∀ w, 2 < ‖w‖ → ∀ q, iteratedFDeriv ℝ q g w = 0 := fun w hw q => by
    by_contra c
    have h1 := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := g) q c
    have h2 : tsupport g ⊆ tsupport ρ := closure_mono fun x hx h => hx (by simp [g, h])
    have h3 := h2 h1
    rw [ρ.tsupport_eq] at h3
    simp only [Metric.mem_closedBall, dist_zero_right] at h3
    exact absurd h3 (not_le.2 hw)
  have Rb : ∀ q : ℕ, ∃ R, 0 ≤ R ∧ ∀ z, ‖iteratedFDeriv ℝ q g z‖ ≤ R := fun q => by
    obtain ⟨R, hR⟩ := (gs.continuous_iteratedFDeriv (m := q) (by exact_mod_cast le_top)).bounded_above_of_compact_support (gc.iteratedFDeriv q)
    exact ⟨R, (norm_nonneg _).trans (hR 0), hR⟩
  choose R R0 hR using Rb
  let s : ℕ → ℝ := fun k => (2⁻¹ : ℝ) ^ k
  have s0 : ∀ k, 0 < s k := fun k => by positivity
  have s1 : ∀ k, s k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have s2 : ∀ k, s k * 2 ^ k = 1 := fun k => by simp only [s]; rw [← mul_pow]; norm_num
  let L : ℕ → E →L[ℝ] E := fun k => s k • ContinuousLinearMap.id ℝ E
  have Ln : ∀ k, ‖L k‖ ≤ 1 := fun k => by
    refine (norm_smul_le (s k) (ContinuousLinearMap.id ℝ E)).trans ?_
    rw [Real.norm_of_nonneg (s0 k).le]
    exact mul_le_one₀ (s1 k) (norm_nonneg _) ContinuousLinearMap.norm_id_le
  let e : ℕ → ℝ := fun k => if k = 0 then 0 else 2 ^ (k - 1)
  have e0 : ∀ k, 0 ≤ e k := fun k => by simp only [e]; split_ifs <;> positivity
  have e2 : ∀ k, (2 : ℝ) ^ k ≤ 2 * (1 + e k) := fun k => by
    rcases k with _ | k
    · simp [e]
    · simp only [e, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
      rw [pow_succ]; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k]
  let c : ℕ → ℝ := fun k => ⨅ N : ℕ, C N * (1 + e k) ^ (-(N : ℝ))
  have tm0 : ∀ k (N : ℕ), 0 ≤ C N * (1 + e k) ^ (-(N : ℝ)) := fun k N =>
    mul_nonneg (C0 N) (Real.rpow_nonneg (by linarith [e0 k]) _)
  have bb : ∀ k, BddBelow (Set.range fun N : ℕ => C N * (1 + e k) ^ (-(N : ℝ))) := fun k => ⟨0, by rintro _ ⟨N, rfl⟩; exact tm0 k N⟩
  have c0 : ∀ k, 0 ≤ c k := fun k => le_ciInf (tm0 k)
  have cle : ∀ k N, c k ≤ C N * (1 + e k) ^ (-(N : ℝ)) := fun k N => ciInf_le (bb k) N
  have cw : ∀ p k : ℕ, c k * (2 ^ (k + 1)) ^ p ≤ C (p + 1) * 2 ^ (2 * p + 1) * (2⁻¹ : ℝ) ^ k := fun p k => by
    have h1 := cle k (p + 1)
    have b0 : 0 < 1 + e k := by linarith [e0 k]
    have h0 := e2 k
    rw [Real.rpow_neg b0.le, Real.rpow_natCast] at h1
    rw [inv_pow, pow_succ' 2 k]
    set X : ℝ := (2 : ℝ) ^ k with hX
    have X0 : 0 < X := by positivity
    have h3 : X ^ (p + 1) ≤ 2 ^ (p + 1) * (1 + e k) ^ (p + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ X0.le h0 _
    have h2 : ((1 + e k) ^ (p + 1))⁻¹ ≤ 2 ^ (p + 1) * (X ^ (p + 1))⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc c k * (2 * X) ^ p ≤ (C (p + 1) * (2 ^ (p + 1) * (X ^ (p + 1))⁻¹)) * (2 * X) ^ p := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (C0 _))
      _ = _ := by
          rw [mul_pow]
          field_simp
          ring
  have sw : ∀ p q : ℕ, Summable fun k => c k * R q * (2 ^ (k + 1)) ^ p := fun p q => by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (c0 k) (R0 q)) (by positivity)) (fun k => ?_)
      ((summable_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).mul_left (R q * (C (p + 1) * 2 ^ (2 * p + 1))))
    have := mul_le_mul_of_nonneg_left (cw p k) (R0 q)
    calc _ = R q * (c k * (2 ^ (k + 1)) ^ p) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have sv : ∀ q : ℕ, Summable fun k => c k * R q := fun q => by simpa using sw 0 q
  let f : ℕ → E → ℂ := fun k => c k • (g ∘ L k)
  have fs : ∀ k, ContDiff ℝ ∞ (f k) := fun k => (gs.comp (L k).contDiff).const_smul (c k)
  have Db : ∀ k (q : ℕ) z, ‖iteratedFDeriv ℝ q (f k) z‖ ≤ c k * ‖iteratedFDeriv ℝ q g (L k z)‖ := fun k q z => by
    have hq : ((q : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rw [iteratedFDeriv_const_smul_apply (((gs.comp (L k).contDiff).of_le hq).contDiffAt), norm_smul, Real.norm_of_nonneg (c0 k),
      (L k).iteratedFDeriv_comp_right gs z hq]
    refine mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_) (c0 k)
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => Ln k
  have Dv : ∀ k (q : ℕ) z, ‖iteratedFDeriv ℝ q (f k) z‖ ≤ c k * R q := fun k q z =>
    (Db k q z).trans (mul_le_mul_of_nonneg_left (hR q _) (c0 k))
  have Dw : ∀ k (p q : ℕ) z, ‖z‖ ^ p * ‖iteratedFDeriv ℝ q (f k) z‖ ≤ c k * R q * (2 ^ (k + 1)) ^ p := fun k p q z => by
    have r0 : 0 ≤ c k * R q * (2 ^ (k + 1)) ^ p := mul_nonneg (mul_nonneg (c0 k) (R0 q)) (by positivity)
    have nL : ‖L k z‖ = s k * ‖z‖ := by
      show ‖s k • z‖ = _
      rw [norm_smul, Real.norm_of_nonneg (s0 k).le]
    by_cases h : 2 < ‖L k z‖
    · have := Db k q z
      rw [gt _ h q, norm_zero, mul_zero] at this
      have z0 : ‖iteratedFDeriv ℝ q (f k) z‖ = 0 := le_antisymm this (norm_nonneg _)
      rw [z0, mul_zero]; exact r0
    · have hz : ‖z‖ ≤ 2 ^ (k + 1) := by
        have h2 : s k * ‖z‖ ≤ 2 := by rw [← nL]; exact not_lt.1 h
        have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ k by positivity)
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ k), s2, one_mul] at this
        rw [pow_succ]; exact this
      calc _ ≤ (2 ^ (k + 1)) ^ p * (c k * R q) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz p) (Dv k q z) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hsm : ContDiff ℝ ∞ fun z => ∑' k, f k z :=
    contDiff_tsum (N := ⊤) fs (v := fun q k => c k * R q) (fun q _ => sv q) (fun q k z _ => Dv k q z)
  let A : SchwartzMap E ℂ := ⟨fun z => ∑' k, f k z, hsm, fun p q => ⟨∑' k, c k * R q * (2 ^ (k + 1)) ^ p, fun z => by
    rw [iteratedFDeriv_tsum_apply (N := ⊤) fs (v := fun q k => c k * R q) (fun q _ => sv q) (fun q k z _ => Dv k q z) le_top z]
    have sn : Summable fun k => ‖iteratedFDeriv ℝ q (f k) z‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => Dv k q z) (sv q)
    calc _ ≤ ‖z‖ ^ p * ∑' k, ‖iteratedFDeriv ℝ q (f k) z‖ := by gcongr; exact norm_tsum_le_tsum_norm sn
      _ = ∑' k, ‖z‖ ^ p * ‖iteratedFDeriv ℝ q (f k) z‖ := tsum_mul_left.symm
      _ ≤ _ := (sn.mul_left _).tsum_le_tsum (fun k => Dw k p q z) (sw p q)⟩⟩
  refine ⟨A, fun z y hy => ?_⟩
  let a : ℕ → ℝ := fun k => c k * ρ (L k z)
  have a0 : ∀ k, 0 ≤ a k := fun k => mul_nonneg (c0 k) ρ.nonneg
  have fa : ∀ k, f k z = (a k : ℂ) := fun k => by
    show c k • ((ρ (L k z) : ℝ) : ℂ) = _
    rw [Complex.real_smul]
    exact (Complex.ofReal_mul _ _).symm
  have sa : Summable a := by
    refine Summable.of_nonneg_of_le a0 (fun k => ?_) (sv 0)
    have := Dv k 0 z
    rw [norm_iteratedFDeriv_zero, fa, Complex.norm_real, Real.norm_of_nonneg (a0 k)] at this
    exact this
  have hA : ‖A z‖ = ∑' k, a k := by
    show ‖∑' k, f k z‖ = _
    simp only [fa]
    rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg a0)]
  have ex : ∃ k : ℕ, ‖z‖ ≤ 2 ^ k := (pow_unbounded_of_one_lt _ (by norm_num : (1 : ℝ) < 2)).imp fun k h => h.le
  classical
  set k₀ := Nat.find ex with hk
  have h1 : ‖z‖ ≤ 2 ^ k₀ := Nat.find_spec ex
  have h2 : e k₀ ≤ ‖z‖ := by
    rcases hk0 : k₀ with _ | m
    · simp [e]
    · have : ¬ ‖z‖ ≤ 2 ^ m := Nat.find_min ex (by omega)
      simp only [e, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
      exact (not_le.1 this).le
  have h3 : ρ (L k₀ z) = 1 := ρ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]
    show ‖s k₀ • z‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (s0 k₀).le, ← s2 k₀]
    exact mul_le_mul_of_nonneg_left h1 (s0 k₀).le)
  have h4 : y ≤ c k₀ := le_ciInf fun N => (hy N).trans (mul_le_mul_of_nonneg_left (by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by linarith [e0 k₀]), Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos (by linarith [e0 k₀]) _) (pow_le_pow_left₀ (by linarith [e0 k₀]) (by linarith) N)) (C0 N))
  rw [hA]
  refine h4.trans (le_trans (le_of_eq ?_) (sa.le_tsum k₀ fun j _ => a0 j))
  simp only [a, h3, mul_one]
end CyclicBaseChange.E.SchwartzBruhatSlices
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzBruhatSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar trI)
open RankinSelbergTheory (G ArchimedeanGL₃ AdelicRowVector ArchimedeanRowVector μV μI μf IsRationalFundamentalDomain inf ad adI lr iT Lev wt FT ArchimedeanFourierTransform₂ Ff RapidDecayWithFourier pureTensor₃ rv)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)

open RankinSelbergTheory.MirabolicNormOneGroup (cv cv_eq_act_iT_inv columnAction_mul columnAction_one)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
theorem isAdelicSchwartzBruhat_rowColumn_slice {Ψ : X (AdeleRingProduct K) j → ℂ} (h : IsAdelicSchwartzBruhat Ψ) (g : Matrix (Fin j) (Fin j) (AdeleRingProduct K)) :
    IsAdelicSchwartzBruhat fun p : AdelicRowColumn K j => Ψ (mk g (p ∘ .inl) (p ∘ .inr)) := by
  have h1 := schwartz_reindex (Equiv.sumComm (Fin j ⊕ Fin j) (Fin j × Fin j)) h
  have h2 := isAdelicSchwartzBruhat_slice h1 (fun ab => g ab.1 ab.2)
  convert h2 using 2 with p
  congr 1
  funext s; rcases s with ab | i | i <;> rfl
theorem schwartz_slice {Φ : X (AdeleRingProduct K) j → ℂ} (h : IsAdelicSchwartzBruhat Φ) (γ : SquareMatrix₅ K j) (x : G K j) : IsAdelicSchwartzBruhat (slc Φ γ x) :=
  isAdelicSchwartzBruhat_rowColumn_slice (Ψ := fun p => Φ (act (jG x) p)) (PartialFourierSchwartz.isAdelicSchwartzBruhat_comp_act x h) _
def e2 (j : ℕ) : MatrixRowColumnIndex j ≃ (Fin j ⊕ Fin j) ⊕ (Fin j × Fin j) :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _))
def dS (a : AdeleRingProduct K) : MatrixRowColumnIndex j → AdeleRingProduct K := Sum.elim (fun _ => 1) (fun _ => a)
theorem dot_elim {A : Type} [CommRing A] (x : Fin j ⊕ Fin j → A) (a b : Fin j → A) :
    x ⬝ᵥ Sum.elim a b = x ∘ .inl ⬝ᵥ a + x ∘ .inr ⬝ᵥ b := by
  simp [dotProduct, Fintype.sum_sum_type]
theorem fourierTransform_eq_partialFourier (c : K) (Φ : X (AdeleRingProduct K) j → ℂ) : RowColumnFourierTransform c Φ = fun p =>
    PartialFourierTransform₃ (fun x => Φ (x ∘ (Equiv.sumComm (Fin j ⊕ Fin j) (Fin j × Fin j)).symm))
      ((diagonal (dS (φK K c)) *ᵥ p) ∘ (e2 j).symm) := funext fun p => by
  rw [RowColumnFourierTransform, PartialFourierTransform₃, FT]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have a1 : ((diagonal (dS (φK K c)) *ᵥ p) ∘ (e2 j).symm) ∘ Sum.inl = Sum.elim (φK K c • cl p) (φK K c • rw p) := by
    funext s; rcases s with i | i <;> simp [e2, mulVec_diagonal, dS, cl, rw]
  have a2 : ((diagonal (dS (φK K c)) *ᵥ p) ∘ (e2 j).symm) ∘ Sum.inr = fun ab => mt p ab.1 ab.2 := by
    funext s; simp [e2, mulVec_diagonal, dS, mt]
  beta_reduce
  rw [a1, a2, dot_elim]
  congr 2
  · funext s; rcases s with ab | i | i <;> rfl
  · simp only [dotProduct_smul, smul_eq_mul, mul_add, dotProduct_comm (rw p), add_comm]
theorem schwartz_FC {Φ : X (AdeleRingProduct K) j → ℂ} (h : IsAdelicSchwartzBruhat Φ) {c : K} (hc : c ≠ 0) : IsAdelicSchwartzBruhat (RowColumnFourierTransform c Φ) := by
  have e1 : ∀ a b : AdeleRingProduct K, a * b = 1 → (diagonal (dS a) : Matrix (MatrixRowColumnIndex j) (MatrixRowColumnIndex j) (AdeleRingProduct K)) * diagonal (dS b) = 1 := fun a b e => by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext s; rcases s with i | i <;> simp [dS, e]
  have m1 : φK K c * φK K c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have := PartialFourierSchwartz.sch_comp_mulVec (e1 _ _ m1) (e1 _ _ (by rwa [mul_comm])) (schwartz_reindex (e2 j) (isAdelicSchwartzBruhat_partialFourier (schwartz_reindex (Equiv.sumComm (Fin j ⊕ Fin j) (Fin j × Fin j)) h)))
  rw [fourierTransform_eq_partialFourier]
  exact this
theorem cont_elim {A : Type} [TopologicalSpace A] {f g : A → AdelicRowVector K (Fin j)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => (Sum.elim (f a) (g a) : AdelicRowColumn K j) := continuous_pi fun s => by
  rcases s with i | i
  · exact (continuous_apply i).comp hf
  · exact (continuous_apply i).comp hg
def rowColumnActionMeasurableEquiv (x : G K j) : AdelicRowColumn K j ≃ᵐ AdelicRowColumn K j where
  toFun q := Sum.elim (q ∘ .inl ᵥ* adelicMatrixHom₂ x) (adelicMatrixHom₂ x⁻¹ *ᵥ q ∘ .inr)
  invFun q := Sum.elim (q ∘ .inl ᵥ* adelicMatrixHom₂ x⁻¹) (adelicMatrixHom₂ x *ᵥ q ∘ .inr)
  left_inv q := by
    have e1 : adelicMatrixHom₂ x * adelicMatrixHom₂ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have e2 : adelicMatrixHom₂ x⁻¹ * adelicMatrixHom₂ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    funext s; rcases s with i | i <;> simp [Function.comp_def, e1, vecMul_vecMul, mulVec_mulVec, e2]
  right_inv q := by
    have e1 : adelicMatrixHom₂ x * adelicMatrixHom₂ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have e2 : adelicMatrixHom₂ x⁻¹ * adelicMatrixHom₂ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    funext s; rcases s with i | i <;> simp [Function.comp_def, e1, e2, vecMul_vecMul, mulVec_mulVec]
  measurable_toFun := (cont_elim ((continuous_pi fun i => continuous_apply _ : Continuous fun a : AdelicRowColumn K j => a ∘ Sum.inl).matrix_vecMul continuous_const)
    (continuous_const.matrix_mulVec (continuous_pi fun i => continuous_apply _ : Continuous fun a : AdelicRowColumn K j => a ∘ Sum.inr))).measurable
  measurable_invFun := (cont_elim ((continuous_pi fun i => continuous_apply _ : Continuous fun a : AdelicRowColumn K j => a ∘ Sum.inl).matrix_vecMul continuous_const)
    (continuous_const.matrix_mulVec (continuous_pi fun i => continuous_apply _ : Continuous fun a : AdelicRowColumn K j => a ∘ Sum.inr))).measurable
theorem tau_mp (x : G K j) : MeasurePreserving (rowColumnActionMeasurableEquiv x) (μV K _) (μV K _) := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin j => AdeleRingProduct K)
  have mE : MeasurePreserving E (μV K (Fin j ⊕ Fin j)) ((μV K (Fin j)).prod (μV K (Fin j))) :=
    measurePreserving_sumPiEquivProdPi (X := fun _ : Fin j ⊕ Fin j => AdeleRingProduct K) fun _ => (RankinSelbergTheory.μR K).prod (RankinSelbergTheory.μF K)
  have h1 := addEquivAddHaarChar_smul_map (μV K (Fin j)) (_root_.RankinSelbergTheory.actContinuousAddEquiv x)
  have h2 := addEquivAddHaarChar_smul_map (μV K (Fin j)) (_root_.RankinSelbergTheory.actContinuousAddEquiv (iT x))
  have cc : addEquivAddHaarChar (_root_.RankinSelbergTheory.actContinuousAddEquiv x) * addEquivAddHaarChar (_root_.RankinSelbergTheory.actContinuousAddEquiv (iT x)) = 1 := NNReal.coe_injective (by
    show _root_.RankinSelbergTheory.Δ x * _root_.RankinSelbergTheory.Δ (iT x) = 1
    rw [_root_.RankinSelbergTheory.Δ_eq, _root_.RankinSelbergTheory.Δ_eq, RankinSelbergTheory.absDet_adelicInvTranspose, mul_inv_cancel₀ (RankinSelbergTheory.ad_pos x).ne'])
  have c1 : Continuous (_root_.RankinSelbergTheory.actContinuousAddEquiv x : AdelicRowVector K (Fin j) → AdelicRowVector K (Fin j)) := (_root_.RankinSelbergTheory.actContinuousAddEquiv x).continuous
  have c2 : Continuous (_root_.RankinSelbergTheory.actContinuousAddEquiv (iT x) : AdelicRowVector K (Fin j) → AdelicRowVector K (Fin j)) := (_root_.RankinSelbergTheory.actContinuousAddEquiv (iT x)).continuous
  have hP : MeasurePreserving (Prod.map (_root_.RankinSelbergTheory.actContinuousAddEquiv x) (_root_.RankinSelbergTheory.actContinuousAddEquiv (iT x))) ((μV K (Fin j)).prod (μV K (Fin j))) ((μV K (Fin j)).prod (μV K (Fin j))) := by
    refine ⟨c1.measurable.prodMap c2.measurable, ?_⟩
    rw [← Measure.map_prod_map _ _ c1.measurable c2.measurable]
    have e : (μV K (Fin j)).prod (μV K (Fin j)) = (addEquivAddHaarChar (_root_.RankinSelbergTheory.actContinuousAddEquiv x) • Measure.map (_root_.RankinSelbergTheory.actContinuousAddEquiv x) (μV K (Fin j))).prod
        (addEquivAddHaarChar (_root_.RankinSelbergTheory.actContinuousAddEquiv (iT x)) • Measure.map (_root_.RankinSelbergTheory.actContinuousAddEquiv (iT x)) (μV K (Fin j))) := by rw [h1, h2]
    have cc' : (addEquivAddHaarChar (_root_.RankinSelbergTheory.actContinuousAddEquiv x) : ℝ≥0∞) * addEquivAddHaarChar (_root_.RankinSelbergTheory.actContinuousAddEquiv (iT x)) = 1 := by
      rw [← ENNReal.coe_mul, cc]; rfl
    rw [ENNReal.smul_def, ENNReal.smul_def, Measure.prod_smul_left, Measure.prod_smul_right] at e
    rw [smul_smul, cc', one_smul] at e
    exact e.symm
  have := (mE.symm E).comp (hP.comp mE)
  convert this using 1
  funext q s
  rcases s with i | i
  · rfl
  · show (adelicMatrixHom₂ x⁻¹ *ᵥ q ∘ .inr) i = RankinSelbergTheory.act (q ∘ .inr) (iT x) i
    rw [← inv_inv x, ← RankinSelbergTheory.MirabolicNormOneGroup.cv_eq_act_iT_inv, inv_inv]; rfl
theorem slc_FC_eq_FW_slc (c : K) (Φ : X (AdeleRingProduct K) j → ℂ) (γ : SquareMatrix₅ K j) (x : G K j) : slc (RowColumnFourierTransform c Φ) γ x = RowColumnPairFourier c (slc Φ γ x) := funext fun p => by
  have e1 : adelicMatrixHom₂ x * adelicMatrixHom₂ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have e2 : adelicMatrixHom₂ x⁻¹ * adelicMatrixHom₂ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hi : ((jG x)⁻¹).val = adelicMatrixHom₂ x⁻¹ := by rw [← map_inv]; rfl
  rw [slc, RowColumnFourierTransform, RowColumnPairFourier, ← (tau_mp x).integral_comp']
  refine integral_congr_ae (.of_forall fun q => ?_)
  have a1 : (rowColumnActionMeasurableEquiv x q) ∘ Sum.inl = q ∘ .inl ᵥ* adelicMatrixHom₂ x := by funext i; rfl
  have a2 : (rowColumnActionMeasurableEquiv x q) ∘ Sum.inr = adelicMatrixHom₂ x⁻¹ *ᵥ q ∘ .inr := by funext i; rfl
  simp only [a1, a2, slc, act, hi]
  have b1 : ∀ (u w : AdelicRowVector K (Fin j)), (u ᵥ* adelicMatrixHom₂ x) ⬝ᵥ (adelicMatrixHom₂ x⁻¹ *ᵥ w) = u ⬝ᵥ w := fun u w => by
    rw [dotProduct_mulVec, vecMul_vecMul, e1, vecMul_one]
  congr 2
  show φK K c * ((p ∘ .inl ᵥ* adelicMatrixHom₂ x) ⬝ᵥ (adelicMatrixHom₂ x⁻¹ *ᵥ q ∘ .inr) + (q ∘ .inl ᵥ* adelicMatrixHom₂ x) ⬝ᵥ (adelicMatrixHom₂ x⁻¹ *ᵥ p ∘ .inr)) = _
  rw [b1, b1]
end CyclicBaseChange.E.SchwartzBruhatSlices
namespace CyclicBaseChange.E
theorem SchwartzBruhatSlices.schwartzSliceFourier_of_schwartzClosure₂ (sg : SchwartzClosure) : SchwartzSliceFourier := fun K _ _ n Φ γ c h hc => ⟨SchwartzBruhatSlices.schwartz_FC h hc, fun x => ⟨SchwartzBruhatSlices.schwartz_slice h γ x,
  SchwartzBruhatSlices.slc_FC_eq_FW_slc c Φ γ x ▸ SchwartzBruhatSlices.schwartz_slice (SchwartzBruhatSlices.schwartz_FC h hc) γ x, SchwartzBruhatSlices.slc_FC_eq_FW_slc c Φ γ x⟩⟩
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzBruhatSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar trI)
open RankinSelbergTheory (G ArchimedeanGL₃ AdelicRowVector ArchimedeanRowVector μV μI μf IsRationalFundamentalDomain inf ad adI lr iT Lev FT ArchimedeanFourierTransform₂ Ff RapidDecayWithFourier pureTensor₃ rv)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)

variable {K : Type} [Field K] [NumberField K] {k : ℕ}
open CyclicBaseChange.E.MatrixLatticeSumBound (dv adelicDetValue_mul adelicDetValue_inv_mul dv_ratG_eq_det ite_unitCondition_eq_indicator_mul jGi)
open CyclicBaseChange.E.RegularOrbitalIntegrals (act_cont toA_act out_rel)
theorem reducedSum_eq_geometricSum {C : UnitaryIdeleCharacterPair K} {μ : Measure (G K k)} {S' : Finset (Pl K)} {R : G K k → AdelicRowVector K (Fin k) → AdelicRowVector K (Fin k) → ℂ} {Φ : X (AdeleRingProduct K) k → ℂ}
    (hR : ∀ g v w, R g v w = if UnS S' g then Φ (mk (adelicMatrixHom₂ g) v w) else 0) : SR C μ R = OrbitDeterminantSum C μ (thS S') Φ := by
  refine tsum_congr fun o => ?_
  by_cases h : (mt o.out.1).det ≠ 0
  · rw [dif_pos h]
    have pt : ∀ x : G K k, R (x⁻¹ * rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) * x) (RankinSelbergTheory.rv (rw o.out.1) ᵥ* adelicMatrixHom₂ x)
        (adelicMatrixHom₂ x⁻¹ *ᵥ RankinSelbergTheory.rv (cl o.out.1)) * C.mu x = thS S' (mt o.out.1).det * (Φ (act (jG x) (toA o.out.1)) * C.mu x) := fun x => by
      have d : dv (x⁻¹ * rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) * x) = φK K (mt o.out.1).det := by
        have := adelicDetValue_inv_mul x
        rw [adelicDetValue_mul, adelicDetValue_mul, dv_ratG_eq_det]
        calc _ = (dv x⁻¹ * dv x) * φK K (mt o.out.1).det := by
              show dv x⁻¹ * φK K (mt o.out.1).det * dv x = _
              ring
          _ = _ := by rw [this, one_mul]
      have e : (mk (adelicMatrixHom₂ (x⁻¹ * rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) * x)) (RankinSelbergTheory.rv (rw o.out.1) ᵥ* adelicMatrixHom₂ x)
          (adelicMatrixHom₂ x⁻¹ *ᵥ RankinSelbergTheory.rv (cl o.out.1)) : X (AdeleRingProduct K) k) = act (jG x) (toA o.out.1) := by
        have e1 : adelicMatrixHom₂ (x⁻¹ * rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) * x) = adelicMatrixHom₂ x⁻¹ * (mt o.out.1).map (φK K) * adelicMatrixHom₂ x := by
          rw [_root_.map_mul, _root_.map_mul, RankinSelbergTheory.adelicMatrix_rationalGL]; rfl
        rw [e1]
        show _ = mk (((jG x)⁻¹).val * (mt o.out.1).map (φK K) * adelicMatrixHom₂ x) (RankinSelbergTheory.rv (rw o.out.1) ᵥ* adelicMatrixHom₂ x) (((jG x)⁻¹).val *ᵥ RankinSelbergTheory.rv (cl o.out.1))
        rw [jGi]
      rw [hR, ite_unitCondition_eq_indicator_mul d h, e, mul_assoc]
    simp only [pt, Psi]
    rw [integral_const_mul]
    ring
  · rw [dif_neg h]
    have : (mt o.out.1).det = 0 := not_not.1 h
    simp [this, thS]
theorem integral_rowColumn_eq_integral_integral {f : AdelicRowColumn K k → ℂ} (hf : Integrable f (μV K _)) : ∫ q, f q ∂μV K _ = ∫ a, ∫ b, f (Sum.elim a b) ∂μV K (Fin k) ∂μV K (Fin k) := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => AdeleRingProduct K)
  have mE : MeasurePreserving E (μV K (Fin k ⊕ Fin k)) ((μV K (Fin k)).prod (μV K (Fin k))) :=
    measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin k => AdeleRingProduct K) fun _ => (RankinSelbergTheory.μR K).prod (RankinSelbergTheory.μF K)
  have es : ∀ a b, E.symm (a, b) = Sum.elim a b := fun a b => by
    funext s; rcases s with i | i <;> rfl
  have e := (mE.symm E).integral_comp' f
  have e2 := integral_prod (fun x => f (E.symm x)) ((mE.symm E).integrable_comp_of_integrable hf)
  rw [← e, e2]
  simp only [es]
theorem fr_red {S' : Finset (Pl K)} {R : G K k → AdelicRowVector K (Fin k) → AdelicRowVector K (Fin k) → ℂ} {Φ : X (AdeleRingProduct K) k → ℂ}
    (hR : ∀ g v w, R g v w = if UnS S' g then Φ (mk (adelicMatrixHom₂ g) v w) else 0) (hΦ : IsAdelicSchwartzBruhat Φ) (g : G K k) (v' w' : AdelicRowVector K (Fin k)) :
    VectorPairFourier R g v' w' = if UnS S' g then RowColumnFourierTransform 1 Φ (mk (adelicMatrixHom₂ g) v' w') else 0 := by
  by_cases u : UnS S' g
  · simp only [VectorPairFourier, hR, if_pos u, RowColumnFourierTransform]
    have hi : Integrable (fun q : AdelicRowColumn K k => Φ (mk (adelicMatrixHom₂ g) (q ∘ .inl) (q ∘ .inr)) * LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K (φK K 1 * (v' ⬝ᵥ q ∘ .inr + q ∘ .inl ⬝ᵥ w'))) (μV K _) := by
      have sc : Continuous fun q : AdelicRowColumn K k => Φ (mk (adelicMatrixHom₂ g) (q ∘ .inl) (q ∘ .inr)) := ((schwartzClosure_holds K (Fin k ⊕ Fin k) Empty).2.2.2.1 _ (isAdelicSchwartzBruhat_rowColumn_slice hΦ (adelicMatrixHom₂ g))).1
      have h1 : Continuous fun q : AdelicRowColumn K k => q ∘ Sum.inl := continuous_pi fun i => continuous_apply _
      have h2 : Continuous fun q : AdelicRowColumn K k => q ∘ Sum.inr := continuous_pi fun i => continuous_apply _
      refine (integrable_of_isAdelicSchwartzBruhat (isAdelicSchwartzBruhat_rowColumn_slice hΦ (adelicMatrixHom₂ g))).mono (sc.mul (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_cont.comp (continuous_const.mul
        ((continuous_const.dotProduct h2).add (h1.dotProduct continuous_const))))).aestronglyMeasurable (.of_forall fun q => ?_)
      simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm]
    show _ = ∫ q : AdelicRowColumn K k, Φ (mk (adelicMatrixHom₂ g) (q ∘ .inl) (q ∘ .inr)) * LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K (φK K 1 * (v' ⬝ᵥ q ∘ .inr + q ∘ .inl ⬝ᵥ w')) ∂μV K _
    rw [integral_rowColumn_eq_integral_integral hi]
    refine integral_congr_ae (.of_forall fun a => integral_congr_ae (.of_forall fun b => ?_))
    simp
  · simp [VectorPairFourier, hR, if_neg u]
theorem sum_aux (μ : Measure (G K k)) [μ.IsHaarMeasure] (f : X (AdeleRingProduct K) k → ℝ≥0∞) (x : GL (Fin k) K) (p : X K k) :
    ∫⁻ y, f (act (jG y) (toA (act x p))) ∂μ = ∫⁻ y, f (act (jG y) (toA p)) ∂μ := by
  rw [← lintegral_mul_left_eq_self (μ := μ) (fun y => f (act (jG y) (toA p))) (rationalToAdelicGL₄ K _ x)]
  refine lintegral_congr fun y => ?_
  rw [toA_act, CyclicBaseChange.E.PartialFourierSchwartz.act_act, map_mul]
end CyclicBaseChange.E.SchwartzBruhatSlices
namespace CyclicBaseChange.E
open RankinSelbergTheory (AdelicRowVector G)
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂ jG)
theorem SchwartzBruhatSlices.geometricSum_absolutelyConvergent_of_orbitSum (h : GeometricOrbitSumConvergence) (sg : SchwartzClosure) : GeometricSumAbsolutelyConvergent := by
  intro K _ _ n μ Φ hμ hΦ
  obtain ⟨L, L0, hL⟩ := (PartialFourierSchwartz.sch_iff_isSchwartzBruhatWithBounds Φ).1 hΦ
  obtain ⟨N, hN⟩ := h K n μ L hμ L0
  obtain ⟨M, hM⟩ := hL 0 N
  have cΦ := PartialFourierSchwartz.isSchwartzBruhatWithBounds_cont L0 hM
  have bd : ∀ p, ‖Φ p‖ₑ ≤ ENNReal.ofReal |M| * ENNReal.ofReal (_root_.RankinSelbergTheory.wt L N p) := fun p => by
    have w0 : 0 ≤ _root_.RankinSelbergTheory.wt (K := K) L (N : ℝ) p := by
      rw [_root_.RankinSelbergTheory.wt]; split_ifs
      · positivity
      · exact le_rfl
    rw [← ENNReal.ofReal_mul (abs_nonneg M), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((PartialFourierSchwartz.isSchwartzBruhatWithBounds_bd hM p).trans (mul_le_mul_of_nonneg_right (le_abs_self M) w0))
  let W : X K n → ENNReal := fun p => ∫⁻ x, ENNReal.ofReal (_root_.RankinSelbergTheory.wt L N (act (jG x) (toA p))) ∂μ
  have hle : ∀ p, ∫⁻ x, ‖Φ (act (jG x) (toA p))‖ₑ ∂μ ≤ ENNReal.ofReal |M| * W p := fun p => by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => bd _
  have fin1 : ∀ p, Reg p → W p < ⊤ := fun p hp => by
    obtain ⟨x, hx⟩ := RegularOrbitalIntegrals.out_rel ⟨p, hp⟩
    refine lt_of_le_of_lt ?_ hN
    show W p ≤ _
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (Quotient.mk (orb K n) ⟨p, hp⟩))
    have e := SchwartzBruhatSlices.sum_aux μ (fun q => ENNReal.ofReal (_root_.RankinSelbergTheory.wt L N q)) x (Quotient.out (Quotient.mk (orb K n) ⟨p, hp⟩)).1
    have hx' : act x (Quotient.out (Quotient.mk (orb K n) ⟨p, hp⟩)).1 = p := hx
    rw [hx'] at e
    exact e
  refine ⟨fun p hp => ⟨(cΦ.comp (RegularOrbitalIntegrals.act_cont _)).aestronglyMeasurable, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (hle p) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (fin1 p hp))
  · have : ∑' o : Orb K n, ∫⁻ x, ‖Φ (act (jG x) (toA o.out.1))‖ₑ ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := |M|)) hN.ne) ?_
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun o => hle _
    refine (ENNReal.summable_toReal this).congr fun o => ?_
    have am : AEStronglyMeasurable (fun x => Φ (act (jG x) (toA o.out.1))) μ := (cΦ.comp (RegularOrbitalIntegrals.act_cont _)).aestronglyMeasurable
    exact (integral_norm_eq_lintegral_enorm am).symm
theorem SchwartzBruhatSlices.geometric_reduction_extension_of_exists (h : GeometricExtensionExists) : GeometricReductionExtension := fun K _ _ n C T μ n0 hμ => by
  obtain ⟨Φ, hS, hR⟩ := h K n C T μ hμ
  exact ⟨Φ, hS, hR, SchwartzBruhatSlices.reducedSum_eq_geometricSum hR, SchwartzBruhatSlices.reducedSum_eq_geometricSum (SchwartzBruhatSlices.fr_red hR hS)⟩
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzBruhatSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar trI)
open RankinSelbergTheory (G ArchimedeanGL₃ AdelicRowVector ArchimedeanRowVector μV μI μf IsRationalFundamentalDomain inf ad adI lr iT Lev wt FT ArchimedeanFourierTransform₂ Ff RapidDecayWithFourier pureTensor₃ rv)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)

section alg
variable {A : Type} [CommRing A] {j : ℕ}
def cB (g : Matrix (Fin j) (Fin j) A) (w : Fin j → A) : Matrix (Fin j) (Fin j) A := of fun i : Fin j => g ^ i.val *ᵥ w
theorem zero_of_kill {B d : Matrix (Fin j) (Fin j) A} (hB : IsUnit B.det) (h : ∀ i, d *ᵥ B i = 0) : d = 0 := by
  have e : B * dᵀ = 0 := by
    ext i k
    have := congrFun (h i) k
    simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using this
  have u := (Matrix.isUnit_iff_isUnit_det B).2 hB
  exact transpose_eq_zero.1 (u.mul_right_eq_zero.1 e)
theorem ext_col {g t t' : Matrix (Fin j) (Fin j) A} {w : Fin j → A} (hB : IsUnit (cB g w).det) (ht : Commute t g) (ht' : Commute t' g)
    (e : t *ᵥ w = t' *ᵥ w) : t = t' := by
  refine sub_eq_zero.1 (zero_of_kill hB fun i => ?_)
  show (t - t') *ᵥ (g ^ i.val *ᵥ w) = 0
  rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec, (ht.pow_right i.val).eq, (ht'.pow_right i.val).eq, ← mulVec_mulVec, ← mulVec_mulVec, e, sub_self]
theorem ex_col {g : Matrix (Fin j) (Fin j) A} {w : Fin j → A} (hB : IsUnit (cB g w).det) (u : Fin j → A) :
    ∃ c : Matrix (Fin j) (Fin j) A, Commute c g ∧ (∀ t, Commute t g → Commute t c) ∧ c *ᵥ w = u := by
  set co := u ᵥ* (cB g w)⁻¹ with hco
  refine ⟨∑ i, co i • g ^ i.val, ?_, fun t ht => ?_, ?_⟩
  · exact Commute.sum_left _ _ _ fun i _ => ((Commute.refl g).pow_left i.val).smul_left _
  · exact Commute.sum_right _ _ _ fun i _ => (ht.pow_right i.val).smul_right _
  · have : co ᵥ* cB g w = u := by
      rw [hco, vecMul_vecMul, nonsing_inv_mul _ hB, vecMul_one]
    rw [← this, sum_mulVec]
    funext k
    simp [vecMul, dotProduct, smul_mulVec, cB, Finset.sum_apply]
theorem comm_of {g t t' : Matrix (Fin j) (Fin j) A} {w : Fin j → A} (hB : IsUnit (cB g w).det) (ht : Commute t g) (ht' : Commute t' g) :
    Commute t t' := by
  obtain ⟨c, hc, hcc, e⟩ := ex_col hB (t *ᵥ w)
  obtain rfl : t = c := ext_col hB ht hc e.symm
  exact (hcc t' ht').symm
theorem of_vecMul_pow_eq_cyclicColumn_transpose (g : Matrix (Fin j) (Fin j) A) (v : Fin j → A) : (of fun i : Fin j => v ᵥ* g ^ i.val) = cB gᵀ v := by
  ext i k
  simp only [cB, of_apply]
  rw [← transpose_pow, mulVec_transpose]
theorem commute_transpose_of_commute {t g : Matrix (Fin j) (Fin j) A} (h : Commute t g) : Commute tᵀ gᵀ := by
  show tᵀ * gᵀ = gᵀ * tᵀ
  rw [← transpose_mul, ← transpose_mul, h.eq]
theorem ext_row {g t t' : Matrix (Fin j) (Fin j) A} {v : Fin j → A} (hB : IsUnit (cB gᵀ v).det) (ht : Commute t g) (ht' : Commute t' g)
    (e : v ᵥ* t = v ᵥ* t') : t = t' := by
  have := ext_col hB (commute_transpose_of_commute ht) (commute_transpose_of_commute ht') (by rw [mulVec_transpose, mulVec_transpose, e])
  exact transpose_injective this
theorem ex_row {g : Matrix (Fin j) (Fin j) A} {v : Fin j → A} (hB : IsUnit (cB gᵀ v).det) (u : Fin j → A) :
    ∃ a : Matrix (Fin j) (Fin j) A, Commute a g ∧ v ᵥ* a = u := by
  obtain ⟨c, hc, -, e⟩ := ex_col hB u
  refine ⟨cᵀ, ?_, by rw [vecMul_transpose, e]⟩
  have := commute_transpose_of_commute hc
  rwa [transpose_transpose] at this
theorem pow_eq_neg_sum_charpoly_coeff_smul [Nontrivial A] (g : Matrix (Fin j) (Fin j) A) : g ^ j = -∑ i : Fin j, g.charpoly.coeff i.val • g ^ i.val := by
  have h := Matrix.aeval_self_charpoly g
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range] at h
  have m : g.charpoly.coeff j = 1 := by
    have := g.charpoly_monic.coeff_natDegree
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  rw [m, one_smul] at h
  exact eq_neg_of_add_eq_zero_right h
end alg
section fld
variable {F : Type} [Field F] {j : ℕ}
theorem conj_ex {γ m : Matrix (Fin j) (Fin j) F} {w₀ w : Fin j → F} (h1 : IsUnit (cB γ w₀).det) (h2 : IsUnit (cB m w).det)
    (hp : m.charpoly = γ.charpoly) : ∃ y : GL (Fin j) F, m * y.val = y.val * γ ∧ y.val *ᵥ w₀ = w := by
  set P0 := (cB γ w₀)ᵀ with hP0
  set Q := (cB m w)ᵀ with hQ
  have dP : IsUnit P0.det := by rwa [hP0, det_transpose]
  have dQ : IsUnit Q.det := by rwa [hQ, det_transpose]
  set Y := Q * P0⁻¹ with hY
  have e : Y * P0 = Q := by rw [hY, Matrix.mul_assoc, nonsing_inv_mul _ dP, Matrix.mul_one]
  have dY : Y.det ≠ 0 := fun h => by
    have := congrArg det e
    rw [det_mul, h, zero_mul] at this
    exact dQ.ne_zero this.symm
  have col : ∀ i : Fin j, Y *ᵥ (γ ^ i.val *ᵥ w₀) = m ^ i.val *ᵥ w := fun i => by
    funext k
    have := congrFun (congrFun e k) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, hP0, hQ, cB] using this
  have top : Y *ᵥ (γ ^ j *ᵥ w₀) = m ^ j *ᵥ w := by
    rw [pow_eq_neg_sum_charpoly_coeff_smul γ, pow_eq_neg_sum_charpoly_coeff_smul m, hp, neg_mulVec, neg_mulVec, mulVec_neg, sum_mulVec, sum_mulVec, mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mulVec, smul_mulVec, mulVec_smul, col]
  clear_value Y
  have d0 : m * Y - Y * γ = 0 := zero_of_kill h1 fun i => by
    show (m * Y - Y * γ) *ᵥ (γ ^ i.val *ᵥ w₀) = 0
    rw [sub_mulVec, ← mulVec_mulVec _ m Y, ← mulVec_mulVec _ Y γ, col, mulVec_mulVec _ γ, mulVec_mulVec _ m, ← pow_succ', ← pow_succ']
    by_cases c : i.val + 1 < j
    · rw [show Y *ᵥ (γ ^ (i.val + 1) *ᵥ w₀) = m ^ (i.val + 1) *ᵥ w from col ⟨i.val + 1, c⟩, sub_self]
    · have : i.val + 1 = j := by omega
      rw [this, top, sub_self]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero Y dY, sub_eq_zero.1 d0, ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Subsingleton.elim _ _
  · simpa using col ⟨0, hj⟩
end fld

section orb
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open CyclicBaseChange.E.RegularOrbitalIntegrals (D1_act D2_act reg_act out_rel)
def pa (γ : SquareMatrix₅ K n) (v₀ w₀ : Fin n → K) (a : RationalCentraliser γ) : X K n := mk γ (v₀ ᵥ* a.1.val) w₀
theorem columnDeterminant_eq_det_cyclicMatrix (p : X K n) : D2 p = (cB (mt p) (cl p)).det := rfl
theorem rowDeterminant_eq_det_cyclicMatrix_transpose (p : X K n) : D1 p = (cB (mt p)ᵀ (rw p)).det := by rw [D1, of_vecMul_pow_eq_cyclicColumn_transpose]
theorem rowDeterminant_centraliser_translate (γ : SquareMatrix₅ K n) (v₀ w₀) (a : RationalCentraliser γ) : D1 (pa γ v₀ w₀ a) = D1 (mk γ v₀ w₀) * a.1.val.det := by
  have : (of fun i : Fin n => rw (pa γ v₀ w₀ a) ᵥ* mt (pa γ v₀ w₀ a) ^ i.val) = (of fun i : Fin n => v₀ ᵥ* γ ^ i.val) * a.1.val := by
    ext i k
    show ((v₀ ᵥ* a.1.val) ᵥ* γ ^ i.val) k = ((v₀ ᵥ* γ ^ i.val) ᵥ* a.1.val) k
    rw [vecMul_vecMul, vecMul_vecMul, (a.2.pow_right i.val).eq]
  rw [D1, this, det_mul]; rfl
theorem columnDeterminant_centraliser_translate (γ : SquareMatrix₅ K n) (v₀ w₀) (a : RationalCentraliser γ) : D2 (pa γ v₀ w₀ a) = D2 (mk γ v₀ w₀) := rfl
theorem regular_centraliser_translate {γ : SquareMatrix₅ K n} {v₀ w₀} (h : Reg (mk γ v₀ w₀)) (a : RationalCentraliser γ) : Reg (pa γ v₀ w₀ a) :=
  ⟨by rw [rowDeterminant_centraliser_translate]; exact h.1.mul (by simpa using (GeneralLinearGroup.det a.1).isUnit), h.2⟩
theorem charpoly_matrixPart_act (x : GL (Fin n) K) (p : X K n) : (mt (act x p)).charpoly = (mt p).charpoly := by
  have : mt (act x p) = (x⁻¹).val * mt p * ((x⁻¹)⁻¹).val := by simp [act]; rfl
  have e := Matrix.charpoly_units_conj x⁻¹ (mt p)
  rw [← Matrix.coe_units_inv] at e
  rw [this, e]
theorem charpoly_mt_out_mk (p : {p : X K n // Reg p}) : (mt (Quotient.out (Quotient.mk (orb K n) p)).1).charpoly = (mt p.1).charpoly := by
  obtain ⟨x, hx⟩ := out_rel p
  rw [← hx, charpoly_matrixPart_act]
def centraliserOrbitMap {γ : SquareMatrix₅ K n} {v₀ w₀} (h : Reg (mk γ v₀ w₀)) (a : RationalCentraliser γ) : {o : Orb K n // (mt o.out.1).charpoly = γ.charpoly} :=
  ⟨Quotient.mk (orb K n) ⟨pa γ v₀ w₀ a, regular_centraliser_translate h a⟩, charpoly_mt_out_mk _⟩
theorem oA_injective {γ : SquareMatrix₅ K n} {v₀ w₀} (h : Reg (mk γ v₀ w₀)) : Function.Injective (centraliserOrbitMap h) := fun a b e => by
  obtain ⟨y, hy⟩ : ∃ y, act y (pa γ v₀ w₀ a) = pa γ v₀ w₀ b := Quotient.exact (congrArg Subtype.val e)
  have h1 : (y⁻¹).val * γ * y.val = γ := congrArg mt hy
  have h2 : v₀ ᵥ* a.1.val ᵥ* y.val = v₀ ᵥ* b.1.val := congrArg rw hy
  have h3 : (y⁻¹).val *ᵥ w₀ = w₀ := congrArg cl hy
  have yi : y.val * (y⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have cy : Commute y.val γ := by
    show y.val * γ = γ * y.val
    calc y.val * γ = y.val * ((y⁻¹).val * γ * y.val) := by rw [h1]
      _ = (y.val * (y⁻¹).val) * γ * y.val := by simp only [Matrix.mul_assoc]
      _ = γ * y.val := by rw [yi, Matrix.one_mul]
  have yw : y.val *ᵥ w₀ = w₀ := by
    have := congrArg (y.val *ᵥ ·) h3
    simp only [mulVec_mulVec, yi, one_mulVec] at this
    exact this.symm
  have y1 : y.val = 1 := ext_col h.2 cy (Commute.one_left _) (by show y.val *ᵥ w₀ = (1 : Matrix _ _ K) *ᵥ w₀; rw [yw, one_mulVec])
  rw [y1, vecMul_one] at h2
  have u1 : IsUnit (cB γᵀ v₀).det := by
    have := h.1
    rw [rowDeterminant_eq_det_cyclicMatrix_transpose] at this
    exact this
  exact Subtype.ext (Units.ext (ext_row u1 a.2 b.2 h2))
theorem oA_surjective {γ : SquareMatrix₅ K n} {v₀ w₀} (h : Reg (mk γ v₀ w₀)) : Function.Surjective (centraliserOrbitMap h) := by
  rintro ⟨o, ho⟩
  have hr := o.out.2
  obtain ⟨y, e1, e2⟩ := conj_ex (γ := γ) (m := mt o.out.1) (w₀ := w₀) (w := cl o.out.1) h.2 hr.2 ho
  have yi : (y⁻¹).val * y.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  set p' := act y o.out.1 with hp'
  have r' : Reg p' := (reg_act y _).2 hr
  have m' : mt p' = γ := by
    show (y⁻¹).val * mt o.out.1 * y.val = γ
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, yi, Matrix.one_mul]
  have c' : cl p' = w₀ := by
    show (y⁻¹).val *ᵥ cl o.out.1 = w₀
    rw [← e2, mulVec_mulVec, yi, one_mulVec]
  have u1 : IsUnit (cB γᵀ v₀).det := by
    have := h.1
    rw [rowDeterminant_eq_det_cyclicMatrix_transpose] at this
    exact this
  have u2 := r'.1
  rw [rowDeterminant_eq_det_cyclicMatrix_transpose, m'] at u2
  obtain ⟨a, ca, ea⟩ := ex_row u1 (rw p')
  obtain ⟨b, cb, eb⟩ := ex_row u2 v₀
  have ab : a * b = 1 := ext_row u1 (ca.mul_left cb) (Commute.one_left _) (by
    simp [← vecMul_vecMul, ea, eb])
  have ba : b * a = 1 := ext_row u2 (cb.mul_left ca) (Commute.one_left _) (by
    simp [← vecMul_vecMul, ea, eb])
  let A : RationalCentraliser γ := ⟨⟨a, b, ab, ba⟩, ca⟩
  have : pa γ v₀ w₀ A = p' := by
    rw [pa, show v₀ ᵥ* A.1.val = rw p' from ea, ← m', ← c']
    funext s; rcases s with ⟨a, b⟩ | i | i <;> rfl
  have e : act y⁻¹ (pa γ v₀ w₀ A) = o.out.1 := by
    rw [this, hp', CyclicBaseChange.E.PartialFourierSchwartz.act_act, mul_inv_cancel, CyclicBaseChange.E.PartialFourierSchwartz.act_one]
  refine ⟨A, Subtype.ext ?_⟩
  have e' : Quotient.mk (orb K n) ⟨pa γ v₀ w₀ A, regular_centraliser_translate h A⟩ = Quotient.mk (orb K n) o.out :=
    Quotient.sound (CyclicBaseChange.E.RegularOrbitalIntegrals.orb_rel.2 ⟨y⁻¹, e⟩)
  rw [Quotient.out_eq] at e'
  exact e'
def oE {γ : SquareMatrix₅ K n} {v₀ w₀} (h : Reg (mk γ v₀ w₀)) : RationalCentraliser γ ≃ {o : Orb K n // (mt o.out.1).charpoly = γ.charpoly} :=
  Equiv.ofBijective (centraliserOrbitMap h) ⟨oA_injective h, oA_surjective h⟩
end orb
end SchwartzBruhatSlices
end E
end CyclicBaseChange
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzBruhatSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar trI)
open RankinSelbergTheory (G ArchimedeanGL₃ AdelicRowVector ArchimedeanRowVector μV μI μf IsRationalFundamentalDomain inf ad adI lr iT Lev wt FT ArchimedeanFourierTransform₂ Ff RapidDecayWithFourier pureTensor₃ rv)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open CyclicBaseChange.E.RegularOrbitalIntegrals (Fn Fn_cont act_cont mu_norm mu_mul mu_cont toA_act out_rel Psi_act rationalCharValue_mul₂ rationalCharValue_norm_le_one Psi_eq)
open CyclicBaseChange.E.OrbitalIntegralDescent (lgG)
open CyclicBaseChange.E.MatrixLatticeSumBound (jGi)
theorem int_tsum {α ι : Type} [MeasurableSpace α] [Countable ι] {μ : Measure α} {F : ι → α → ℂ} (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (h : ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ ≠ ⊤) : Integrable (fun a => ∑' i, F i a) μ := by
  have m1 : AEMeasurable (fun a => ∑' i, ‖F i a‖ₑ) μ := AEMeasurable.tsum fun i => (hF i).enorm
  have lt : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum fun i => (hF i).enorm]; exact lt_top_iff_ne_top.2 h
  have ae : ∀ᵐ a ∂μ, ∑' i, ‖F i a‖ₑ < ⊤ := ae_lt_top' m1 lt.ne
  have sm : ∀ᵐ a ∂μ, Summable fun i => F i a := ae.mono fun a ha => Summable.of_enorm ha.ne
  refine ⟨aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι)) (f := fun s a => ∑ i ∈ s, F i a)
    (fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ => hF i) (sm.mono fun a h => h.hasSum),
    (lintegral_mono fun a => enorm_tsum_le_tsum_enorm).trans_lt lt⟩
theorem isClosed_adelicCentraliser₂ (γ : SquareMatrix₅ K n) : IsClosed (AdelicCentraliser γ : Set (G K n)) := by
  have : (AdelicCentraliser γ : Set (G K n)) = {x | adelicMatrixHom₂ x * γ.map (φK K) = γ.map (φK K) * adelicMatrixHom₂ x} := rfl
  rw [this]
  exact isClosed_eq (LocalHarmonicAnalysis.FlathNumberField.continuous_vG.matrix_mul continuous_const) (continuous_const.matrix_mul LocalHarmonicAnalysis.FlathNumberField.continuous_vG)
theorem isUnit_det_cB_map {γ : SquareMatrix₅ K n} {w₀ : Fin n → K} (h : IsUnit (cB γ w₀).det) : IsUnit (cB (γ.map (φK K)) (rv w₀)).det := by
  have e : cB (γ.map (φK K)) (rv w₀) = (φK K).mapMatrix (cB γ w₀) := by
    refine Matrix.ext fun i k => ?_
    simp only [cB, of_apply, RingHom.mapMatrix_apply, map_apply]
    have : γ.map (φK K) ^ i.val = (φK K).mapMatrix (γ ^ i.val) := by rw [map_pow]; rfl
    rw [this]
    exact (RingHom.map_mulVec (φK K) (γ ^ i.val) w₀ k).symm
  rw [e, ← RingHom.map_det]
  exact h.map _
theorem adelicCentraliser_mul_comm_of_regular {γ : SquareMatrix₅ K n} {v₀ w₀ : Fin n → K} (h : Reg (mk γ v₀ w₀)) (a b : AdelicCentraliser γ) : a * b = b * a :=
  Subtype.ext (RankinSelbergTheory.vG_injective (by
    show adelicMatrixHom₂ (a.1 * b.1) = adelicMatrixHom₂ (b.1 * a.1)
    rw [map_mul, map_mul]
    exact comm_of (isUnit_det_cB_map h.2) a.2 b.2))
theorem toA_mk (g : SquareMatrix₅ K n) (v w : Fin n → K) : toA (mk g v w) = mk (g.map (φK K)) (rv v) (rv w) := by
  funext s; rcases s with ⟨a, b⟩ | i | i <;> rfl
theorem act_t {γ : SquareMatrix₅ K n} (t : AdelicCentraliser γ) (u y : AdelicRowVector K (Fin n)) :
    act (jG t.1) (mk (γ.map (φK K)) u y) = mk (γ.map (φK K)) (u ᵥ* adelicMatrixHom₂ t.1) (adelicMatrixHom₂ t.1⁻¹ *ᵥ y) := by
  have c : adelicMatrixHom₂ t.1 * γ.map (φK K) = γ.map (φK K) * adelicMatrixHom₂ t.1 := t.2
  have e : adelicMatrixHom₂ t.1⁻¹ * γ.map (φK K) * adelicMatrixHom₂ t.1 = γ.map (φK K) := by
    rw [Matrix.mul_assoc, ← c, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  show mk (((jG t.1)⁻¹).val * γ.map (φK K) * adelicMatrixHom₂ t.1) (u ᵥ* adelicMatrixHom₂ t.1) (((jG t.1)⁻¹).val *ᵥ y) = _
  rw [jGi, e]
theorem f_t (C : UnitaryIdeleCharacterPair K) (Φ : X (AdeleRingProduct K) n → ℂ) {γ : SquareMatrix₅ K n} (v₀ w₀ : Fin n → K) (a : RationalCentraliser γ) (t : AdelicCentraliser γ) (x : G K n) :
    Fn C Φ (toA (pa γ v₀ w₀ a)) ((AdelicCentraliser γ).subtype t * x) =
      slc Φ γ x (Sum.elim (rv (v₀ ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ t.1) (adelicMatrixHom₂ t.1⁻¹ *ᵥ rv w₀)) * C.mu t.1 * C.mu x := by
  have e : act (jG ((AdelicCentraliser γ).subtype t * x)) (toA (pa γ v₀ w₀ a)) = act (jG x) (act (jG t.1) (toA (pa γ v₀ w₀ a))) := by
    rw [CyclicBaseChange.E.PartialFourierSchwartz.act_act, map_mul]; rfl
  rw [Fn, e, pa, toA_mk, act_t, slc, Sum.elim_comp_inl, Sum.elim_comp_inr, mu_mul]
  simp only [Subgroup.subtype_apply, mul_assoc]

theorem norm_shift (Φ : X (AdeleRingProduct K) n → ℂ) (μ : Measure (G K n)) [μ.IsHaarMeasure] (x : GL (Fin n) K) (p : X K n) :
    ∫ y, ‖Φ (act (jG y) (toA (act x p)))‖ ∂μ = ∫ y, ‖Φ (act (jG y) (toA p))‖ ∂μ := by
  rw [← integral_mul_left_eq_self (μ := μ) (fun y => ‖Φ (act (jG y) (toA p))‖) (rationalToAdelicGL₄ K _ x)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  rw [toA_act, CyclicBaseChange.E.PartialFourierSchwartz.act_act, map_mul]
instance cqC : Countable (GL (Fin n) K) := Units.val_injective.countable
theorem orbit_unfolding_eq_mul_integral (sa : GeometricSumAbsolutelyConvergent) (C : UnitaryIdeleCharacterPair K) {γ : SquareMatrix₅ K n} {v₀ w₀ : Fin n → K} {μ : Measure (G K n)} {ν : Measure (AdelicCentraliser γ)} {Φ : X (AdeleRingProduct K) n → ℂ}
    (hr : Reg (mk γ v₀ w₀)) (hμ : μ.IsHaarMeasure) (hν : ν.IsHaarMeasure) (hΦ : IsAdelicSchwartzBruhat Φ) :
    Integrable (fun x => C.mu x * TorusSum C γ ν v₀ w₀ (slc Φ γ x)) (SimpleTraceFormula.qm (AdelicCentraliser γ).subtype ν μ) ∧
    ∑' o : {o : Orb K n // (mt o.out.1).charpoly = γ.charpoly}, Psi C μ Φ o.1.out.1 =
      rv1 C.χ₁ (D1 (mk γ v₀ w₀)) * rv1 C.χ₂ (D2 (mk γ v₀ w₀)) * ∫ x, C.mu x * TorusSum C γ ν v₀ w₀ (slc Φ γ x) ∂SimpleTraceFormula.qm (AdelicCentraliser γ).subtype ν μ := by
  haveI lgT : SimpleTraceFormula.LG (AdelicCentraliser γ) := SimpleTraceFormula.LG.sub _ (isClosed_adelicCentraliser₂ γ)
  haveI : SimpleTraceFormula.IsTwoSidedHaarMeasure ν := SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' ν (adelicCentraliser_mul_comm_of_regular hr)
  haveI : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := (SimpleTraceFormula.soft K n).uhA μ hμ
  have hi : IsClosedEmbedding (AdelicCentraliser γ).subtype := (isClosed_adelicCentraliser₂ γ).isClosedEmbedding_subtypeVal
  have Q5 := (SimpleTraceFormula.qm' (AdelicCentraliser γ) (G K n) ν μ (AdelicCentraliser γ).subtype hi).2.2.2.2.1
  have cΦ : Continuous Φ := ((schwartzClosure_holds K (MatrixRowColumnIndex n) Empty).2.2.2.1 Φ hΦ).1
  let f : RationalCentraliser γ → G K n → ℂ := fun a => Fn C Φ (toA (pa γ v₀ w₀ a))
  have fc : ∀ a, Continuous (f a) := fun a => Fn_cont C cΦ _
  have hsa := sa K n μ Φ hμ hΦ
  have nf1 : ∀ a x, ‖f a x‖ = ‖Φ (act (jG x) (toA (pa γ v₀ w₀ a)))‖ := fun a x => by
    simp only [f, Fn, norm_mul, mu_norm, mul_one]
  have fi : ∀ a, Integrable (f a) μ := fun a => (hsa.1 _ (regular_centraliser_translate hr a)).mono (fc a).aestronglyMeasurable (.of_forall fun x => (nf1 a x).le)
  have q1 := fun a => Q5 (f a) (fc a).measurable (fi a)
  have q2 := fun a => Q5 (fun x => ((‖f a x‖ : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (fc a).norm).measurable (fi a).norm.ofReal
  let G' : RationalCentraliser γ → G K n → ℂ := fun a x => rv1 C.χ₁ a.1.val.det * ∫ t, f a ((AdelicCentraliser γ).subtype t * x) ∂ν
  have mu_wt : ∀ x, C.mu x * TorusSum C γ ν v₀ w₀ (slc Φ γ x) = ∑' a, G' a x := fun x => by
    rw [TorusSum, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    simp only [G', f, f_t]
    rw [integral_mul_const]
    ring
  let Hr : RationalCentraliser γ → G K n → ℝ := fun a x => ∫ t, ‖f a ((AdelicCentraliser γ).subtype t * x)‖ ∂ν
  have hH : ∀ a x, ∫ t, ((‖f a ((AdelicCentraliser γ).subtype t * x)‖ : ℝ) : ℂ) ∂ν = (Hr a x : ℂ) := fun a x => integral_ofReal
  have Hri : ∀ a, Integrable (Hr a) (SimpleTraceFormula.qm (AdelicCentraliser γ).subtype ν μ) := fun a => by
    have := (q2 a).1.re
    refine this.congr (.of_forall fun x => ?_)
    simp only [hH]; simp
  have Hre : ∀ a, ∫ x, Hr a x ∂SimpleTraceFormula.qm (AdelicCentraliser γ).subtype ν μ = ∫ x, ‖f a x‖ ∂μ := fun a => by
    have := (q2 a).2
    simp only [hH, integral_ofReal] at this
    exact_mod_cast this
  have Gle : ∀ a x, ‖G' a x‖ ≤ Hr a x := fun a x => by
    simp only [G', norm_mul]
    refine (mul_le_mul (rationalCharValue_norm_le_one C.u₁ _) (norm_integral_le_integral_norm _) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
  have Hn : ∀ a x, 0 ≤ Hr a x := fun a x => integral_nonneg fun t => norm_nonneg _
  have bound : ∀ a, ∫⁻ x, ‖G' a x‖ₑ ∂SimpleTraceFormula.qm (AdelicCentraliser γ).subtype ν μ ≤ ENNReal.ofReal (∫ x, ‖f a x‖ ∂μ) := fun a => by
    rw [← Hre, ofReal_integral_eq_lintegral_ofReal (Hri a) (.of_forall (Hn a))]
    exact lintegral_mono fun x => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (Gle a x)
  have sB : Summable fun a => ∫ x, ‖f a x‖ ∂μ := by
    refine (hsa.2.comp_injective (Subtype.val_injective.comp (oA_injective hr))).congr fun a => ?_
    obtain ⟨x, hx⟩ := out_rel ⟨pa γ v₀ w₀ a, regular_centraliser_translate hr a⟩
    have hx' : act x (Quotient.out (Quotient.mk (orb K n) ⟨pa γ v₀ w₀ a, regular_centraliser_translate hr a⟩)).1 = pa γ v₀ w₀ a := hx
    simp only [nf1]
    rw [← hx', norm_shift]
    rfl
  have hf' : ∑' a, ∫⁻ x, ‖G' a x‖ₑ ∂SimpleTraceFormula.qm (AdelicCentraliser γ).subtype ν μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' a, ∫ x, ‖f a x‖ ∂μ)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun a => integral_nonneg fun x => norm_nonneg _) sB]
    exact ENNReal.tsum_le_tsum bound
  have Gm : ∀ a, AEStronglyMeasurable (G' a) (SimpleTraceFormula.qm (AdelicCentraliser γ).subtype ν μ) := fun a => ((q1 a).1.const_mul _).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · simp only [mu_wt]
    exact int_tsum Gm hf'
  · have ps : ∀ a, Psi C μ Φ (oE hr a).1.out.1 = rv1 C.χ₁ (D1 (mk γ v₀ w₀)) * rv1 C.χ₂ (D2 (mk γ v₀ w₀)) * ∫ x, G' a x ∂SimpleTraceFormula.qm (AdelicCentraliser γ).subtype ν μ := fun a => by
      obtain ⟨x, hx⟩ := out_rel ⟨pa γ v₀ w₀ a, regular_centraliser_translate hr a⟩
      have hx' : act x (Quotient.out (Quotient.mk (orb K n) ⟨pa γ v₀ w₀ a, regular_centraliser_translate hr a⟩)).1 = pa γ v₀ w₀ a := hx
      have e : Psi C μ Φ (oE hr a).1.out.1 = Psi C μ Φ (pa γ v₀ w₀ a) := by
        rw [← hx', Psi_act]; rfl
      rw [e, Psi_eq, rowDeterminant_centraliser_translate, columnDeterminant_centraliser_translate, rationalCharValue_mul₂]
      simp only [G']
      rw [integral_const_mul, (q1 a).2]
      ring
    rw [← (oE hr).tsum_eq fun o => Psi C μ Φ o.1.out.1]
    simp only [ps, mu_wt]
    rw [tsum_mul_left, integral_tsum Gm hf']
end CyclicBaseChange.E.SchwartzBruhatSlices
namespace CyclicBaseChange.E
theorem SchwartzBruhatSlices.orbitUnfolding_of_absolutelyConvergent (sa : GeometricSumAbsolutelyConvergent) (sg : SchwartzClosure) : OrbitUnfolding := fun K _ _ n C γ v₀ w₀ μ ν Φ hs hr hμ hν hΦ => SchwartzBruhatSlices.orbit_unfolding_eq_mul_integral sa C hr hμ hν hΦ
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzBruhatSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar trI)
open RankinSelbergTheory (G ArchimedeanGL₃ AdelicRowVector ArchimedeanRowVector μV μI μf IsRationalFundamentalDomain inf ad adI lr iT Lev wt FT ArchimedeanFourierTransform₂ Ff RapidDecayWithFourier pureTensor₃ rv)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open CyclicBaseChange.E.RegularOrbitalIntegrals (fX fX_act_eq_act_map)
open LocalHarmonicAnalysis.FlathNumberField (eV)
theorem SplSep_of_charpoly_eq {v : Pl K} {a b : Matrix (Fin n) (Fin n) (Fv K v)} (h : a.charpoly = b.charpoly) (s : SplSep a) : SplSep b := by
  obtain ⟨l, l1, l2⟩ := s
  exact ⟨l, l1, h ▸ l2⟩
theorem cv_act_jG (u : Pl K) (x : G K n) (P : X (AdeleRingProduct K) n) : (cv u (act (jG x) P) : X (Fv K u) n) = act (cp u x.2) (cv u P) := by
  have := fX_act_eq_act_map (eV u) (jG x) P
  exact this
theorem component_mk (u : Pl K) (g : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) (a b : AdelicRowVector K (Fin n)) :
    (cv u (mk g a b) : X (Fv K u) n) = mk (g.map (eV u)) (cv u a) (cv u b) := by
  funext s; rcases s with ⟨i, k⟩ | i | i <;> rfl
theorem gL_eq (u : Pl K) (γ : SquareMatrix₅ K n) : (γ.map (φK K)).map (eV u) = gL u γ := by
  ext i k; rfl
theorem cv_vecMul_vG_eq_vecMul_cp (u : Pl K) (x : AdelicRowVector K (Fin n)) (g : G K n) : cv u (x ᵥ* adelicMatrixHom₂ g) = cv u x ᵥ* (cp u g.2).val := by
  funext i
  exact RingHom.map_vecMul (eV u) (adelicMatrixHom₂ g) x i
theorem component_matrix_mulVec (u : Pl K) (x : AdelicRowVector K (Fin n)) (g : G K n) : cv u (adelicMatrixHom₂ g *ᵥ x) = (cp u g.2).val *ᵥ cv u x := by
  funext i
  exact RingHom.map_mulVec (eV u) (adelicMatrixHom₂ g) x i
theorem fst_vecMul_apply (a : AdelicRowVector K (Fin n)) (M : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) (i) : ((a ᵥ* M) i).1 = ∑ k, (a k).1 * (M k i).1 := by
  simp [vecMul, dotProduct, Prod.fst_sum]
theorem mv_fst (b : AdelicRowVector K (Fin n)) (M : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) (i) : ((M *ᵥ b) i).1 = ∑ k, (M i k).1 * (b k).1 := by
  simp [mulVec, dotProduct, Prod.fst_sum]
theorem fst_localInclusion_apply_eq_fst_one {v : Pl K} (t : GLv (Fin n) v) (k i) : (adelicMatrixHom₂ (finitePlaceEmbeddingGL v t) k i).1 = (adelicMatrixHom₂ (1 : G K n) k i).1 := rfl
theorem infinitePart_vecMul_localInclusion {v : Pl K} (t : GLv (Fin n) v) (a : AdelicRowVector K (Fin n)) : inf (a ᵥ* adelicMatrixHom₂ (finitePlaceEmbeddingGL v t)) = inf a := by
  funext i
  have : (a ᵥ* adelicMatrixHom₂ (finitePlaceEmbeddingGL v t)) i = _ := rfl
  show ((a ᵥ* adelicMatrixHom₂ (finitePlaceEmbeddingGL v t)) i).1 = (a i).1
  rw [fst_vecMul_apply]
  simp only [fst_localInclusion_apply_eq_fst_one]
  rw [← fst_vecMul_apply, map_one, vecMul_one]
theorem inf_mv {v : Pl K} (t : GLv (Fin n) v) (a : AdelicRowVector K (Fin n)) : inf (adelicMatrixHom₂ (finitePlaceEmbeddingGL v t) *ᵥ a) = inf a := by
  funext i
  show ((adelicMatrixHom₂ (finitePlaceEmbeddingGL v t) *ᵥ a) i).1 = (a i).1
  rw [mv_fst]
  simp only [fst_localInclusion_apply_eq_fst_one]
  rw [← mv_fst, map_one, one_mulVec]
theorem inf_act {a a' b b' : AdelicRowVector K (Fin n)} (x : G K n) (g : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) (h1 : inf a = inf a') (h2 : inf b = inf b') :
    inf (act (jG x) (mk g a b)) = inf (act (jG x) (mk g a' b')) := by
  funext s; rcases s with ⟨i, k⟩ | i | i
  · rfl
  · show ((a ᵥ* (jG x).val) i).1 = ((a' ᵥ* (jG x).val) i).1
    rw [fst_vecMul_apply, fst_vecMul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [show (a k).1 = (a' k).1 from congrFun h1 k]
  · show ((((jG x)⁻¹).val *ᵥ b) i).1 = ((((jG x)⁻¹).val *ᵥ b') i).1
    rw [mv_fst, mv_fst]
    exact Finset.sum_congr rfl fun k _ => by rw [show (b k).1 = (b' k).1 from congrFun h2 k]
theorem loc_row {v : Pl K} {η : (Fv K v)ˣ →* ℂˣ} {g : X (Fv K v) n → ℂ} (hg : IsRegularSplitEquivariant η g) (z t : GLv (Fin n) v) (a b : Fin n → Fv K v)
    (G₀ : Matrix (Fin n) (Fin n) (Fv K v)) (ht : Commute t.val G₀) (hr : ∀ y ∈ t.val.charpoly.roots, ‖y‖ = 1) (hs : SplSep G₀) :
    g (act z (mk G₀ (a ᵥ* t.val) b)) = η (GeneralLinearGroup.det t) * g (act z (mk G₀ a b)) ∧
    g (act z (mk G₀ a (t.val *ᵥ b))) = η (GeneralLinearGroup.det t) * g (act z (mk G₀ a b)) := by
  set q : X (Fv K v) n := act z (mk G₀ a b) with hq
  set t' : GLv (Fin n) v := z⁻¹ * t * z with ht'
  have zi : z.val * (z⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have iz : (z⁻¹).val * z.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have tv : t'.val = (z⁻¹).val * t.val * z.val := rfl
  have mq : mt q = (z⁻¹).val * G₀ * z.val := rfl
  have rq : rw q = a ᵥ* z.val := rfl
  have cq : cl q = (z⁻¹).val *ᵥ b := rfl
  have cp1 : (mt q).charpoly = G₀.charpoly := by
    have e := Matrix.charpoly_units_conj z⁻¹ G₀
    rw [← Matrix.coe_units_inv, inv_inv] at e
    rw [mq, e]
  have cp2 : t'.val.charpoly = t.val.charpoly := by
    have e := Matrix.charpoly_units_conj z⁻¹ t.val
    rw [← Matrix.coe_units_inv, inv_inv] at e
    rw [tv, e]
  have dt : GeneralLinearGroup.det t' = GeneralLinearGroup.det t := by
    simp only [ht', map_mul, map_inv]
    rw [mul_comm _ (GeneralLinearGroup.det t), mul_assoc, inv_mul_cancel, mul_one]
  have cm : t'.val * mt q = mt q * t'.val := by
    rw [tv, mq]
    calc _ = (z⁻¹).val * t.val * (z.val * (z⁻¹).val) * G₀ * z.val := by simp only [Matrix.mul_assoc]
      _ = (z⁻¹).val * (t.val * G₀) * z.val := by rw [zi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (z⁻¹).val * (G₀ * t.val) * z.val := by rw [ht.eq]
      _ = (z⁻¹).val * G₀ * (z.val * (z⁻¹).val) * t.val * z.val := by rw [zi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have S := hg.2.2 q t' cm (by rw [cp2]; exact hr) (SplSep_of_charpoly_eq cp1.symm hs)
  rw [dt] at S
  constructor
  · rw [← S.1]
    congr 1
    have : rw q ᵥ* t'.val = a ᵥ* t.val ᵥ* z.val := by
      rw [rq, tv, vecMul_vecMul, vecMul_vecMul]
      congr 1
      calc _ = (z.val * (z⁻¹).val) * t.val * z.val := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [zi, Matrix.one_mul]
    rw [this]
    rfl
  · rw [← S.2]
    congr 1
    have : t'.val *ᵥ cl q = (z⁻¹).val *ᵥ t.val *ᵥ b := by
      rw [cq, tv, mulVec_mulVec, mulVec_mulVec]
      congr 1
      calc _ = (z⁻¹).val * t.val * (z.val * (z⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [zi, Matrix.mul_one]
    rw [this]
    rfl
end SchwartzBruhatSlices
end E
end CyclicBaseChange
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzBruhatSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar trI)
open RankinSelbergTheory (G ArchimedeanGL₃ AdelicRowVector ArchimedeanRowVector μV μI μf IsRationalFundamentalDomain inf ad adI lr iT Lev wt FT ArchimedeanFourierTransform₂ Ff RapidDecayWithFourier pureTensor₃ rv)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open LocalHarmonicAnalysis.FlathNumberField (eV)
open AutomorphicRepresentationsGL.Loc (cp_jF_snd localComponent_finiteEmbedding_of_ne₂)
open CyclicBaseChange.E.RegularOrbitalIntegrals (rationalCharValue_norm_le_one Psi_eq)
theorem tn_act_mk_eq_mul {S : Finset (Pl K)} {g : ∀ v : Pl K, X (Fv K v) n → ℂ} {Φ : X (AdeleRingProduct K) n → ℂ} (hA : Away S Φ) (γ : SquareMatrix₅ K n) (x₀ : G K n) {v : Pl K} (hv : v ∈ S)
    {a a' b b' : AdelicRowVector K (Fin n)} (c : ℂ) (h1 : inf a' = inf a) (h2 : inf b' = inf b) (hu : ∀ u, u ≠ v → cv u a' = cv u a ∧ cv u b' = cv u b)
    (hl : g v (act (cp v x₀.2) (mk (gL v γ) (cv v a') (cv v b'))) = c * g v (act (cp v x₀.2) (mk (gL v γ) (cv v a) (cv v b)))) :
    tn S g Φ (act (jG x₀) (mk (γ.map (φK K)) a' b')) = c * tn S g Φ (act (jG x₀) (mk (γ.map (φK K)) a b)) := by
  have cvP : ∀ u (a b : AdelicRowVector K (Fin n)), (cv u (act (jG x₀) (mk (γ.map (φK K)) a b)) : X (Fv K u) n) = act (cp u x₀.2) (mk (gL u γ) (cv u a) (cv u b)) := fun u a b => by
    rw [cv_act_jG, component_mk, gL_eq]
  have eq2 : ∀ u, u ≠ v → (cv u (act (jG x₀) (mk (γ.map (φK K)) a' b')) : X (Fv K u) n) = cv u (act (jG x₀) (mk (γ.map (φK K)) a b)) := fun u h => by
    rw [cvP, cvP, (hu u h).1, (hu u h).2]
  have eΦ : Φ (act (jG x₀) (mk (γ.map (φK K)) a' b')) = Φ (act (jG x₀) (mk (γ.map (φK K)) a b)) :=
    hA.1 _ _ (inf_act x₀ _ h1 h2) fun u hu' => eq2 u fun e => hu' (e ▸ hv)
  simp only [tn]
  rw [eΦ, ← Finset.mul_prod_erase S _ hv, ← Finset.mul_prod_erase S _ hv, cvP v a' b', cvP v a b, hl]
  rw [Finset.prod_congr rfl fun u hu' => congrArg (g u) (eq2 u (Finset.ne_of_mem_erase hu'))]
  ring
theorem IsoT_slc_tn {S : Finset (Pl K)} {η : ∀ v : Pl K, (Fv K v)ˣ →* ℂˣ} {g : ∀ v : Pl K, X (Fv K v) n → ℂ} {Φ : X (AdeleRingProduct K) n → ℂ}
    (hA : Away S Φ) (hg : ∀ v ∈ S, Ram (η v) ∧ IsRegularSplitEquivariant (η v) (g v)) {γ : SquareMatrix₅ K n} (hs : ∀ v ∈ S, SplSep (gL v γ)) (x₀ : G K n) {v : Pl K} (hv : v ∈ S) :
    IsTorusUnitEquivariant v (η v) γ (slc (tn S g Φ) γ x₀) := fun t ct hr x y => by
  have hc := loc_row (hg v hv).2 (cp v x₀.2) t (cv v x) (cv v y) (gL v γ) ct hr (hs v hv)
  simp only [slc, Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨tn_act_mk_eq_mul hA γ x₀ hv _ (infinitePart_vecMul_localInclusion t x) rfl (fun u h => ⟨?_, rfl⟩) ?_, tn_act_mk_eq_mul hA γ x₀ hv _ rfl (inf_mv t y) (fun u h => ⟨rfl, ?_⟩) ?_⟩
  · rw [cv_vecMul_vG_eq_vecMul_cp, localComponent_finiteEmbedding_of_ne₂ h]; simp
  · rw [cv_vecMul_vG_eq_vecMul_cp, cp_jF_snd]; exact hc.1
  · rw [component_matrix_mulVec, localComponent_finiteEmbedding_of_ne₂ h]; simp
  · rw [component_matrix_mulVec, cp_jF_snd]; exact hc.2
theorem tensor_eq_zero_of_not_split_separable {S : Finset (Pl K)} {v : Pl K} {η : (Fv K v)ˣ →* ℂˣ} {g : ∀ v : Pl K, X (Fv K v) n → ℂ} {Φ : X (AdeleRingProduct K) n → ℂ} (hv : v ∈ S)
    (hg : IsRegularSplitEquivariant η (g v)) {M : Matrix (Fin n) (Fin n) (AdeleRingProduct K)} (hn : ¬ SplSep (M.map (eV v))) (a b : AdelicRowVector K (Fin n)) : tn S g Φ (mk M a b) = 0 := by
  rw [tn, Finset.prod_eq_zero hv, zero_mul]
  by_contra c
  exact hn (hg.2.1 _ c).2
theorem mk_eta {A : Type} [CommRing A] (p : X A n) : mk (mt p) (rw p) (cl p) = p := by
  funext s; rcases s with ⟨i, k⟩ | i | i <;> rfl
theorem cpF {F : Type} [Field F] (x : GL (Fin n) F) (p : X F n) : (mt (act x p)).charpoly = (mt p).charpoly := by
  have : mt (act x p) = (x⁻¹).val * mt p * ((x⁻¹)⁻¹).val := by simp [act]; rfl
  have e := Matrix.charpoly_units_conj x⁻¹ (mt p)
  rw [← Matrix.coe_units_inv] at e
  rw [this, e]
theorem not_spl {v : Pl K} {γ : SquareMatrix₅ K n} {p : X K n} (hp : (mt p).charpoly = γ.charpoly) (hn : ¬ SplSep (gL v γ)) (x : G K n) :
    ¬ SplSep ((mt (act (jG x) (toA p))).map (eV v)) := fun h => hn (SplSep_of_charpoly_eq (by
  have e : (mt (act (jG x) (toA p))).map (eV v) = mt (cv v (act (jG x) (toA p)) : X (Fv K v) n) := rfl
  rw [e, cv_act_jG, cpF]
  show (gL v (mt p)).charpoly = _
  rw [gL, gL, Matrix.charpoly_map, Matrix.charpoly_map, hp]) h)
theorem psi_sum (sa : GeometricSumAbsolutelyConvergent) {C : UnitaryIdeleCharacterPair K} {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {θ : K → ℂ} (hθ : ∀ t, ‖θ t‖ ≤ 1) {F : X (AdeleRingProduct K) n → ℂ} (hF : IsAdelicSchwartzBruhat F) :
    Summable fun o : Orb K n => θ (mt o.out.1).det * Psi C μ F o.out.1 := by
  refine Summable.of_norm_bounded (sa K n μ F hμ hF).2 fun o => ?_
  rw [norm_mul, Psi, norm_mul, norm_mul]
  have h1 := hθ (mt o.out.1).det
  have h2 := rationalCharValue_norm_le_one C.u₁ (D1 o.out.1)
  have h3 := rationalCharValue_norm_le_one C.u₂ (D2 o.out.1)
  have h4 : ‖∫ x, F (act (jG x) (toA o.out.1)) * C.mu x ∂μ‖ ≤ ∫ x, ‖F (act (jG x) (toA o.out.1))‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul, CyclicBaseChange.E.RegularOrbitalIntegrals.mu_norm, mul_one]
  have h5 := norm_nonneg (∫ x, F (act (jG x) (toA o.out.1)) * C.mu x ∂μ)
  calc _ ≤ 1 * (1 * 1 * ‖∫ x, F (act (jG x) (toA o.out.1)) * C.mu x ∂μ‖) := by gcongr
    _ ≤ _ := by rw [one_mul, one_mul, one_mul]; exact h4
theorem grp {T : Orb K n → ℂ} (hT : Summable T) : ∑' o, T o = ∑' Q : Polynomial K, ∑' o : {o : Orb K n // (mt o.out.1).charpoly = Q}, T o.1 := by
  rw [← (Equiv.sigmaFiberEquiv fun o : Orb K n => (mt o.out.1).charpoly).tsum_eq T]
  exact Summable.tsum_sigma ((Equiv.sigmaFiberEquiv fun o : Orb K n => (mt o.out.1).charpoly).summable_iff.2 hT)
end CyclicBaseChange.E.SchwartzBruhatSlices
namespace CyclicBaseChange.E
open SchwartzBruhatSlices
open LocalHarmonicAnalysis.FlathNumberField (φK jG adelicMatrixHom₂ AdeleRingProduct)
open AdelicSymplecticBasics (Fv)
open RankinSelbergTheory (G)
theorem SchwartzBruhatSlices.hVa' (sa : GeometricSumAbsolutelyConvergent) (sg : SchwartzClosure) (ss : SchwartzSliceFourier) (un : OrbitUnfolding) : HVa := by
  intro K _ _ n C S hS hv μ η g Φ θ c hμ hg hA hθ hc
  have sG : IsAdelicSchwartzBruhat (tn S g Φ) := PartialFourierSchwartz.isAdelicSchwartzBruhat_tensor_of_away (fun v h => (hg v h).2.1) hA
  have sF := schwartz_FC sG hc
  rw [OrbitDeterminantSum, OrbitDeterminantSum, grp (psi_sum sa hμ hθ sG), grp (psi_sum sa hμ hθ sF)]
  refine tsum_congr fun Q => ?_
  by_cases hemp : Nonempty {o : Orb K n // (mt o.out.1).charpoly = Q}
  swap
  · haveI : IsEmpty {o : Orb K n // (mt o.out.1).charpoly = Q} := not_nonempty_iff.1 hemp
    simp
  obtain ⟨⟨o₀, rfl⟩⟩ := hemp
  set p₀ := o₀.out.1 with hp₀
  set γ := mt p₀ with hγ
  have hr : Reg (mk γ (rw p₀) (cl p₀)) := by rw [hγ, mk_eta]; exact o₀.out.2
  have dt : ∀ o : {o : Orb K n // (mt o.out.1).charpoly = γ.charpoly}, (mt o.1.out.1).det = γ.det := fun o => by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, o.2]
  simp only [dt]
  rw [tsum_mul_left, tsum_mul_left]
  congr 1
  by_cases hs : ∀ v ∈ S, SplSep (gL v γ)
  · obtain ⟨v, hvS⟩ := hS
    have sep : γ.charpoly.Separable := by
      obtain ⟨l, l1, l2⟩ := hs v hvS
      rw [← Polynomial.separable_map (algebraMap K (Fv K v)), ← Matrix.charpoly_map]
      show (gL v γ).charpoly.Separable
      rw [l2]
      exact (Polynomial.separable_prod_X_sub_C_iff).2 l1
    haveI lgT : SimpleTraceFormula.LG (AdelicCentraliser γ) := SimpleTraceFormula.LG.sub _ (isClosed_adelicCentraliser₂ γ)
    have hν : (Measure.haar : Measure (AdelicCentraliser γ)).IsHaarMeasure := inferInstance
    obtain ⟨-, e0⟩ := un K n C γ _ _ μ Measure.haar _ sep hr hμ hν sG
    obtain ⟨-, e1⟩ := un K n C γ _ _ μ Measure.haar _ sep hr hμ hν sF
    rw [e0, e1]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    rw [slc_FC_eq_FW_slc]
    congr 1
    exact hv γ sep hs η _ _ _ _ c hr hν (schwartz_slice sG γ x) (fun v h => ⟨(hg v h).1, IsoT_slc_tn hA hg hs x h⟩) hc
  · push Not at hs
    obtain ⟨v, hvS, hn⟩ := hs
    have z0 : ∀ (F : X (AdeleRingProduct K) n → ℂ), (∀ p : X K n, (mt p).charpoly = γ.charpoly → ∀ x, F (act (jG x) (toA p)) = 0) →
        ∑' o : {o : Orb K n // (mt o.out.1).charpoly = γ.charpoly}, Psi C μ F o.1.out.1 = 0 := fun F h => by
      refine (tsum_congr fun o => ?_).trans tsum_zero
      rw [Psi]
      simp [h _ o.2]
    rw [z0 _ fun p hp x => ?_, z0 _ fun p hp x => ?_]
    · rw [RowColumnFourierTransform]
      refine (integral_congr_ae (.of_forall fun q => ?_)).trans (integral_zero _ _)
      beta_reduce
      rw [tensor_eq_zero_of_not_split_separable hvS (hg v hvS).2 (not_spl hp hn x), zero_mul]
    · rw [← mk_eta (act (jG x) (toA p))]
      exact tensor_eq_zero_of_not_split_separable hvS (hg v hvS).2 (not_spl hp hn x) _ _
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzBruhatSlices
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar trI)
open RankinSelbergTheory (G ArchimedeanGL₃ AdelicRowVector ArchimedeanRowVector μV μI μf IsRationalFundamentalDomain inf ad adI lr iT Lev wt FT ArchimedeanFourierTransform₂ Ff RapidDecayWithFourier pureTensor₃ rv)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)

open CyclicBaseChange.E.RegularOrbitalIntegrals (act_cont out_rel)
open CyclicBaseChange.E.MatrixLatticeSumBound (jGi)
open PartialFourierSchwartz (lev_mat)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem finiteSchwartzBruhat_indicator_LevF {L : ℕ} (L0 : 0 < L) : FiniteSchwartzBruhat (fun y : ι → FiniteAdeles₄ K => if HasFiniteAdelicLevel L y then (1 : ℂ) else 0) := by
  have o : IsClopen {y : ι → FiniteAdeles₄ K | HasFiniteAdelicLevel L y} := ⟨(RankinSelbergTheory.D.isCompact_hasFiniteAdelicLevel L0).isClosed, by
    simp only [HasFiniteAdelicLevel, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_integralFiniteAdeles₄.preimage (by fun_prop)⟩
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, .intro (RankinSelbergTheory.D.isCompact_hasFiniteAdelicLevel L0) fun y hy => if_neg hy⟩
  by_cases c : HasFiniteAdelicLevel L y
  · filter_upwards [o.isOpen.mem_nhds c] with z hz; rw [if_pos hz, if_pos c]
  · filter_upwards [o.compl.isOpen.mem_nhds c] with z hz; rw [if_neg (show ¬HasFiniteAdelicLevel L z from hz), if_neg c]
theorem exists_schwartz_majorant {L : ℕ} (L0 : 0 < L) (C : ℕ → ℝ) (C0 : ∀ N, 0 ≤ C N) : ∃ Φ : AdelicRowVector K ι → ℂ, IsAdelicSchwartzBruhat Φ ∧
    ∀ p (y : ℝ), Lev L p → (∀ N : ℕ, y ≤ C N * (1 + ‖inf p‖) ^ (-(N : ℝ))) → y ≤ ‖Φ p‖ := by
  obtain ⟨A, hA⟩ := ex_major (E := ArchimedeanRowVector K ι) C C0
  refine ⟨pureTensor₃ A fun y => if HasFiniteAdelicLevel L y then (1 : ℂ) else 0, TateIntegralConvergence.isAdelicSchwartzBruhat_tensor₂ A (finiteSchwartzBruhat_indicator_LevF L0), fun p y hl h => ?_⟩
  have : pureTensor₃ A (fun y => if HasFiniteAdelicLevel L y then (1 : ℂ) else 0) p = A (inf p) := by
    rw [pureTensor₃, if_pos (show HasFiniteAdelicLevel L (RankinSelbergTheory.fin p) from hl), mul_one]
  rw [this]
  exact hA _ _ h
theorem exists_schwartzBruhat_majorant_slice (γ : SquareMatrix₅ K n) {Ψ : AdelicRowColumn K n → ℂ} (hΨ : IsAdelicSchwartzBruhat Ψ) {Uc : Set (G K n)} (hU : IsCompact Uc) : ∃ Φ : X (AdeleRingProduct K) n → ℂ, IsAdelicSchwartzBruhat Φ ∧
    ∀ x ∈ Uc, ∀ v w : AdelicRowVector K (Fin n), ‖Ψ (Sum.elim v w)‖ ≤ ‖Φ (act (jG x) (mk (γ.map (φK K)) v w))‖ := by
  obtain ⟨L, L0, hL⟩ := (PartialFourierSchwartz.sch_iff_isSchwartzBruhatWithBounds Ψ).1 hΨ
  choose M hM using fun N => hL 0 N
  let e : Fin 3 × Fin n × Fin n → G K n → AdeleRingProduct K := fun i x =>
    (![adelicMatrixHom₂ x, adelicMatrixHom₂ x⁻¹, adelicMatrixHom₂ x⁻¹ * γ.map (φK K) * adelicMatrixHom₂ x] i.1) i.2.1 i.2.2
  have c0 : Continuous fun x : G K n => adelicMatrixHom₂ x := LocalHarmonicAnalysis.FlathNumberField.continuous_vG
  have c1 : Continuous fun x : G K n => adelicMatrixHom₂ x⁻¹ := LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp continuous_inv
  have ec : ∀ i, Continuous (e i) := fun i => by
    rcases i with ⟨j, a, b⟩
    fin_cases j
    · exact c0.matrix_elem a b
    · exact c1.matrix_elem a b
    · exact ((c1.matrix_mul continuous_const).matrix_mul c0).matrix_elem a b
  have Kc : IsCompact (⋃ i, e i '' Uc) := isCompact_iUnion fun i => hU.image (ec i)
  obtain ⟨R, hR⟩ := Kc.exists_bound_of_continuousOn (f := fun a : AdeleRingProduct K => a.1) continuous_fst.continuousOn
  obtain ⟨D, D0, hD⟩ := _root_.RankinSelbergTheory.den_cpt (C := Prod.snd '' (⋃ i, e i '' Uc)) (Kc.image continuous_snd)
  have eR : ∀ i, ∀ x ∈ Uc, ‖(e i x).1‖ ≤ |R| := fun i x hx => (hR _ (Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩)).trans (le_abs_self R)
  have eD : ∀ i, ∀ x ∈ Uc, (D : FiniteAdeles₄ K) * (e i x).2 ∈ IntegralFiniteAdeles₃ K := fun i x hx => hD _ ⟨_, Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩, rfl⟩
  set B : ℝ := 1 + |R| + n * |R| with hB
  have B1 : 1 ≤ B := by
    have h1 := abs_nonneg R
    have h2 : (0 : ℝ) ≤ n * |R| := by positivity
    linarith
  have B0 : 0 < B := by linarith
  obtain ⟨Φ, hΦ, hm⟩ := exists_schwartz_majorant (K := K) (ι := MatrixRowColumnIndex n) (Nat.mul_pos L0 D0) (fun N => |M N| * B ^ N) (fun N => by positivity)
  refine ⟨Φ, hΦ, fun x hx v w => ?_⟩
  by_cases z0 : Ψ (Sum.elim v w) = 0
  · rw [z0, norm_zero]; exact norm_nonneg _
  have lq : Lev L (Sum.elim v w) := (hM 0).1 _ z0
  have lv : Lev L v := fun i => lq (.inl i)
  have lw : Lev L w := fun i => lq (.inr i)
  have m1 : ∀ a b, adelicMatrixHom₂ x a b = e (0, a, b) x := fun a b => rfl
  have m2 : ∀ a b, adelicMatrixHom₂ x⁻¹ a b = e (1, a, b) x := fun a b => rfl
  have m3 : ∀ a b, (adelicMatrixHom₂ x⁻¹ * γ.map (φK K) * adelicMatrixHom₂ x) a b = e (2, a, b) x := fun a b => rfl
  have hP : act (jG x) (mk (γ.map (φK K)) v w) = mk (adelicMatrixHom₂ x⁻¹ * γ.map (φK K) * adelicMatrixHom₂ x) (v ᵥ* adelicMatrixHom₂ x) (adelicMatrixHom₂ x⁻¹ *ᵥ w) := by
    show mk (((jG x)⁻¹).val * _ * _) _ (((jG x)⁻¹).val *ᵥ _) = _
    rw [jGi]; rfl
  rw [hP]
  refine hm _ _ ?_ fun N => ?_
  · rintro (⟨i, k⟩ | i | i)
    · have := mul_mem (natCast_mem (IntegralFiniteAdeles₃ K) L) (eD (2, i, k) x hx)
      rw [← mul_assoc, ← Nat.cast_mul] at this
      exact this
    · have := lev_mat (B := (adelicMatrixHom₂ x)ᵀ) (D := D) (L := L) (fun a b => eD (0, b, a) x hx) lv i
      rwa [mulVec_transpose] at this
    · exact lev_mat (B := adelicMatrixHom₂ x⁻¹) (D := D) (L := L) (fun a b => eD (1, a, b) x hx) lw i
  · set q : AdelicRowColumn K n := Sum.elim v w with hq
    set P : X (AdeleRingProduct K) n := mk (adelicMatrixHom₂ x⁻¹ * γ.map (φK K) * adelicMatrixHom₂ x) (v ᵥ* adelicMatrixHom₂ x) (adelicMatrixHom₂ x⁻¹ *ᵥ w) with hPd
    have h1 : ‖Ψ q‖ ≤ |M N| * (1 + ‖inf q‖) ^ (-(N : ℝ)) := by
      have := PartialFourierSchwartz.isSchwartzBruhatWithBounds_bd (hM N) q
      rw [_root_.RankinSelbergTheory.wt, if_pos lq] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have vq : ∀ k, ‖(v k).1‖ ≤ ‖inf q‖ := fun k => norm_le_pi_norm (inf q) (Sum.inl k)
    have wq : ∀ k, ‖(w k).1‖ ≤ ‖inf q‖ := fun k => norm_le_pi_norm (inf q) (Sum.inr k)
    have q0 := norm_nonneg (inf q)
    have r0 := abs_nonneg R
    have sb : ∀ (u : Fin n → ArchimedeanCompletionProduct K), (∀ k, ‖u k‖ ≤ |R| * ‖inf q‖) → ‖∑ k, u k‖ ≤ n * |R| * ‖inf q‖ := fun u hu => by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hu k).trans ?_)
      simp [mul_assoc]
    have nb : ‖inf P‖ ≤ |R| + n * |R| * ‖inf q‖ := by
      have nn : (0 : ℝ) ≤ n * |R| * ‖inf q‖ := by positivity
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
      rintro (⟨i, k⟩ | i | i)
      · refine (eR (2, i, k) x hx).trans (by linarith)
      · show ‖((v ᵥ* adelicMatrixHom₂ x) i).1‖ ≤ _
        rw [fst_vecMul_apply]
        refine (sb _ fun k => ?_).trans (by linarith)
        calc _ ≤ ‖(v k).1‖ * ‖(adelicMatrixHom₂ x k i).1‖ := norm_mul_le _ _
          _ ≤ ‖inf q‖ * |R| := mul_le_mul (vq k) (eR (0, k, i) x hx) (norm_nonneg _) q0
          _ = _ := mul_comm _ _
      · show ‖((adelicMatrixHom₂ x⁻¹ *ᵥ w) i).1‖ ≤ _
        rw [mv_fst]
        refine (sb _ fun k => ?_).trans (by linarith)
        calc _ ≤ ‖(adelicMatrixHom₂ x⁻¹ i k).1‖ * ‖(w k).1‖ := norm_mul_le _ _
          _ ≤ |R| * ‖inf q‖ := mul_le_mul (eR (1, i, k) x hx) (wq k) (norm_nonneg _) r0
    have h2 : 1 + ‖inf P‖ ≤ B * (1 + ‖inf q‖) := by
      rw [hB]; nlinarith [mul_nonneg r0 q0]
    have h3 : (1 + ‖inf q‖) ^ (-(N : ℝ)) ≤ B ^ N * (1 + ‖inf P‖) ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [mul_comm]; exact h2) N
    calc _ ≤ |M N| * (1 + ‖inf q‖) ^ (-(N : ℝ)) := h1
      _ ≤ |M N| * (B ^ N * (1 + ‖inf P‖) ^ (-(N : ℝ))) := by gcongr
      _ = _ := by ring
theorem act_centraliser_mul_eq (Φ : X (AdeleRingProduct K) n → ℂ) {γ : SquareMatrix₅ K n} (v₀ w₀ : Fin n → K) (a : RationalCentraliser γ) (t : AdelicCentraliser γ) (x : G K n) :
    act (jG ((AdelicCentraliser γ).subtype t * x)) (toA (pa γ v₀ w₀ a)) =
      act (jG x) (mk (γ.map (φK K)) (rv (v₀ ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ t.1) (adelicMatrixHom₂ t.1⁻¹ *ᵥ rv w₀)) := by
  have e : act (jG ((AdelicCentraliser γ).subtype t * x)) (toA (pa γ v₀ w₀ a)) = act (jG x) (act (jG t.1) (toA (pa γ v₀ w₀ a))) := by
    rw [CyclicBaseChange.E.PartialFourierSchwartz.act_act, map_mul]; rfl
  rw [e, pa, toA_mk, act_t]
theorem summable_integral_norm_rationalCentraliser (sa : GeometricSumAbsolutelyConvergent) {γ : SquareMatrix₅ K n} {v₀ w₀ : Fin n → K} {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {Φ : X (AdeleRingProduct K) n → ℂ}
    (hr : Reg (mk γ v₀ w₀)) (hΦ : IsAdelicSchwartzBruhat Φ) : Summable fun a : RationalCentraliser γ => ∫ x, ‖Φ (act (jG x) (toA (pa γ v₀ w₀ a)))‖ ∂μ := by
  refine ((sa K n μ Φ hμ hΦ).2.comp_injective (Subtype.val_injective.comp (oA_injective hr))).congr fun a => ?_
  obtain ⟨x, hx⟩ := out_rel ⟨pa γ v₀ w₀ a, regular_centraliser_translate hr a⟩
  have hx' : act x (Quotient.out (Quotient.mk (orb K n) ⟨pa γ v₀ w₀ a, regular_centraliser_translate hr a⟩)).1 = pa γ v₀ w₀ a := hx
  rw [← hx', norm_shift]
  rfl
theorem integrable_and_summable_torus_integral_norm (sa : GeometricSumAbsolutelyConvergent) {γ : SquareMatrix₅ K n} {v₀ w₀ : Fin n → K} {ν : Measure (AdelicCentraliser γ)} {Ψ : AdelicRowColumn K n → ℂ} (hr : Reg (mk γ v₀ w₀))
    (hν : ν.IsHaarMeasure) (hΨ : IsAdelicSchwartzBruhat Ψ) :
    (∀ a : RationalCentraliser γ, Integrable (fun t : AdelicCentraliser γ => Ψ (Sum.elim (rv (v₀ ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ t.1) (adelicMatrixHom₂ t.1⁻¹ *ᵥ rv w₀))) ν) ∧
    Summable fun a : RationalCentraliser γ => ∫ t : AdelicCentraliser γ, ‖Ψ (Sum.elim (rv (v₀ ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ t.1) (adelicMatrixHom₂ t.1⁻¹ *ᵥ rv w₀))‖ ∂ν := by
  have lgT : SimpleTraceFormula.LG (AdelicCentraliser γ) := SimpleTraceFormula.LG.sub _ (isClosed_adelicCentraliser₂ γ)
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure ν := SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' ν (adelicCentraliser_mul_comm_of_regular hr)
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := (SimpleTraceFormula.soft K n).uhA μ hμ
  obtain ⟨Kc, hKc, hK1⟩ := exists_compact_mem_nhds (1 : G K n)
  obtain ⟨Φ, hΦ, hmaj⟩ := exists_schwartzBruhat_majorant_slice γ hΨ hKc
  have hi : IsClosedEmbedding (AdelicCentraliser γ).subtype := (isClosed_adelicCentraliser₂ γ).isClosedEmbedding_subtypeVal
  obtain ⟨b, hb⟩ := (SimpleTraceFormula.qm' (AdelicCentraliser γ) (G K n) ν μ (AdelicCentraliser γ).subtype hi).1
  have mp := SimpleTraceFormula.BruhatQuotientIntegral.mp_act (μ := μ) hi.continuous hb
  set qm := SimpleTraceFormula.qm (AdelicCentraliser γ).subtype ν μ with hqm
  have sq : SFinite qm := by rw [hqm]; infer_instance
  have hU : IsOpen (interior Kc) := isOpen_interior
  let W : Set (G K n) := ⋃ s : AdelicCentraliser γ, (fun x => s.1 * x) ⁻¹' interior Kc
  have hW : IsOpen W := isOpen_iUnion fun s => hU.preimage (continuous_const.mul continuous_id)
  have qW : qm W ≠ 0 := fun h0 => by
    have p0 : 0 < μ (interior Kc) := hU.measure_pos μ ⟨1, mem_interior_iff_mem_nhds.2 hK1⟩
    rw [← mp.measure_preimage hU.measurableSet.nullMeasurableSet] at p0
    have sub : (fun p : G K n × AdelicCentraliser γ => (AdelicCentraliser γ).subtype p.2 * p.1) ⁻¹' interior Kc ⊆ W ×ˢ Set.univ := fun p hp =>
      ⟨Set.mem_iUnion.2 ⟨p.2, hp⟩, trivial⟩
    have := (measure_mono sub).trans_eq (Measure.prod_prod (μ := qm) (ν := ν) W Set.univ)
    rw [h0, zero_mul] at this
    exact absurd (lt_of_lt_of_le p0 this) (lt_irrefl _)
  set κ : ℝ≥0∞ := min (qm W) 1 with hκ
  have κ0 : κ ≠ 0 := by
    simp [hκ, qW]
  have κt : κ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let r : RationalCentraliser γ → AdelicCentraliser γ → AdelicRowColumn K n := fun a t => Sum.elim (rv (v₀ ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ t.1) (adelicMatrixHom₂ t.1⁻¹ *ᵥ rv w₀)
  let J : RationalCentraliser γ → ℝ≥0∞ := fun a => ∫⁻ t, ‖Ψ (r a t)‖ₑ ∂ν
  let Bf : RationalCentraliser γ → ℝ≥0∞ := fun a => ∫⁻ x, ‖Φ (act (jG x) (toA (pa γ v₀ w₀ a)))‖ₑ ∂μ
  have cΦ : Continuous Φ := ((schwartzClosure_holds K (MatrixRowColumnIndex n) Empty).2.2.2.1 Φ hΦ).1
  have fc : ∀ a, Continuous fun x : G K n => Φ (act (jG x) (toA (pa γ v₀ w₀ a))) := fun a => cΦ.comp (act_cont _)
  have JB : ∀ a, J a * κ ≤ Bf a := fun a => by
    have e1 : Bf a = ∫⁻ x, ∫⁻ t, ‖Φ (act (jG ((AdelicCentraliser γ).subtype t * x)) (toA (pa γ v₀ w₀ a)))‖ₑ ∂ν ∂qm := by
      have e0 := mp.lintegral_comp (fc a).enorm.measurable
      have e3 := lintegral_prod (μ := qm) (ν := ν) (fun p : G K n × AdelicCentraliser γ => ‖Φ (act (jG ((AdelicCentraliser γ).subtype p.2 * p.1)) (toA (pa γ v₀ w₀ a)))‖ₑ)
        (((fc a).enorm.measurable.comp mp.measurable).aemeasurable)
      exact e0.symm.trans e3
    have e2 : ∀ x ∈ W, J a ≤ ∫⁻ t, ‖Φ (act (jG ((AdelicCentraliser γ).subtype t * x)) (toA (pa γ v₀ w₀ a)))‖ₑ ∂ν := fun x hx => by
      obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
      rw [← lintegral_mul_right_eq_self (μ := ν) (fun t => ‖Φ (act (jG ((AdelicCentraliser γ).subtype t * x)) (toA (pa γ v₀ w₀ a)))‖ₑ) s]
      refine lintegral_mono fun t => ?_
      have h1 := hmaj _ (interior_subset hs) (rv (v₀ ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ t.1) (adelicMatrixHom₂ t.1⁻¹ *ᵥ rv w₀)
      have h2 := act_centraliser_mul_eq Φ v₀ w₀ a t (s.1 * x)
      rw [← h2] at h1
      rw [show (AdelicCentraliser γ).subtype (t * s) * x = (AdelicCentraliser γ).subtype t * (s.1 * x) by simp [mul_assoc]]
      exact enorm_le_iff_norm_le.2 h1
    rw [e1]
    calc J a * κ ≤ J a * qm W := by gcongr; exact min_le_left _ _
      _ = ∫⁻ x in W, J a ∂qm := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in W, ∫⁻ t, ‖Φ (act (jG ((AdelicCentraliser γ).subtype t * x)) (toA (pa γ v₀ w₀ a)))‖ₑ ∂ν ∂qm := setLIntegral_mono' hW.measurableSet e2
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have Bt : ∀ a, Bf a < ⊤ := fun a => ((sa K n μ Φ hμ hΦ).1 _ (regular_centraliser_translate hr a)).2
  have Jt : ∀ a, J a < ⊤ := fun a => by
    have := (ENNReal.le_div_iff_mul_le (Or.inl κ0) (Or.inl κt)).2 (JB a)
    exact this.trans_lt (ENNReal.div_lt_top (Bt a).ne κ0)
  have cΨ : Continuous Ψ := ((schwartzClosure_holds K (Fin n ⊕ Fin n) Empty).2.2.2.1 Ψ hΨ).1
  have rc : ∀ a, Continuous (r a) := fun a => cont_elim (continuous_const.matrix_vecMul (LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp continuous_subtype_val))
    ((LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp (continuous_inv.comp continuous_subtype_val)).matrix_mulVec continuous_const)
  have am : ∀ a, AEStronglyMeasurable (fun t => Ψ (r a t)) ν := fun a => (cΨ.comp (rc a)).aestronglyMeasurable
  refine ⟨fun a => ⟨am a, Jt a⟩, ?_⟩
  have κr : 0 < κ.toReal := ENNReal.toReal_pos κ0 κt
  refine Summable.of_nonneg_of_le (fun a => integral_nonneg fun t => norm_nonneg _) (fun a => ?_) ((summable_integral_norm_rationalCentraliser sa hμ hr hΦ).mul_right κ.toReal⁻¹)
  rw [integral_norm_eq_lintegral_enorm (am a), integral_norm_eq_lintegral_enorm (fc a).aestronglyMeasurable, le_mul_inv_iff₀ κr]
  show (J a).toReal * _ ≤ (Bf a).toReal
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (Bt a).ne (JB a)
end CyclicBaseChange.E.SchwartzBruhatSlices
namespace CyclicBaseChange.E
theorem SchwartzBruhatSlices.torusSum_absolutelyConvergent_of_geometricSum (sa : GeometricSumAbsolutelyConvergent) (sg : SchwartzClosure) : TorusSumAbsolutelyConvergent := fun K _ _ n γ v₀ w₀ ν Ψ hs hr hν hΨ => SchwartzBruhatSlices.integrable_and_summable_torus_integral_norm sa hr hν hΨ
end CyclicBaseChange.E
end
end
section
namespace CyclicBaseChange.E
theorem schwartzSliceFourier_of_schwartzClosure (sg : SchwartzClosure) : SchwartzSliceFourier := SchwartzBruhatSlices.schwartzSliceFourier_of_schwartzClosure₂ sg
theorem geometricSumAbsolutelyConvergent_of_orbitSum (h : GeometricOrbitSumConvergence) (sg : SchwartzClosure) : GeometricSumAbsolutelyConvergent := SchwartzBruhatSlices.geometricSum_absolutelyConvergent_of_orbitSum h sg
theorem geometricReductionExtension_of_exists (h : GeometricExtensionExists) : GeometricReductionExtension := SchwartzBruhatSlices.geometric_reduction_extension_of_exists h
theorem torusSumAbsolutelyConvergent_of_geometricSum (sa : GeometricSumAbsolutelyConvergent) (sg : SchwartzClosure) : TorusSumAbsolutelyConvergent := SchwartzBruhatSlices.torusSum_absolutelyConvergent_of_geometricSum sa sg
theorem uNF (sa : GeometricSumAbsolutelyConvergent) (sg : SchwartzClosure) : OrbitUnfolding := SchwartzBruhatSlices.orbitUnfolding_of_absolutelyConvergent sa sg
theorem hVa (sa : GeometricSumAbsolutelyConvergent) (sg : SchwartzClosure) (ss : SchwartzSliceFourier) (un : OrbitUnfolding) : HVa := SchwartzBruhatSlices.hVa' sa sg ss un
end CyclicBaseChange.E
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)

namespace SplittingHaarMeasure
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rowColumnPairFourier_translate (c : K) (Ψ : AdelicRowColumn K n → ℂ) (t : G K n) : RowColumnPairFourier c (tw t t Ψ) = tw t t (RowColumnPairFourier c Ψ) := by
  funext p
  have e1 : adelicMatrixHom₂ t * adelicMatrixHom₂ t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  show _ = ∫ q, Ψ q * _ ∂_
  rw [← (SchwartzBruhatSlices.tau_mp t).integral_comp']
  refine integral_congr_ae (.of_forall fun q => ?_)
  have a1 : (SchwartzBruhatSlices.rowColumnActionMeasurableEquiv t q) ∘ Sum.inl = q ∘ .inl ᵥ* adelicMatrixHom₂ t := by funext i; rfl
  have a2 : (SchwartzBruhatSlices.rowColumnActionMeasurableEquiv t q) ∘ Sum.inr = adelicMatrixHom₂ t⁻¹ *ᵥ q ∘ .inr := by funext i; rfl
  have b1 : ∀ (u w : AdelicRowVector K (Fin n)), (u ᵥ* adelicMatrixHom₂ t) ⬝ᵥ (adelicMatrixHom₂ t⁻¹ *ᵥ w) = u ⬝ᵥ w := fun u w => by
    rw [dotProduct_mulVec, vecMul_vecMul, e1, vecMul_one]
  show Ψ _ * _ = Ψ (SchwartzBruhatSlices.rowColumnActionMeasurableEquiv t q) * _
  simp only [a1, a2, Sum.elim_comp_inl, Sum.elim_comp_inr, b1]
  rfl
theorem mu_mul (C : UnitaryIdeleCharacterPair K) (a b : G K n) : C.mu (a * b) = C.mu a * C.mu b := by
  simp only [UnitaryIdeleCharacterPair.mu, adelicDet_mul, map_mul, Units.val_mul]
  field_simp
end gen
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n}
theorem voronoiDifference_eq_torusSum_sub (wf : TorusSumEqVoronoiSum) (F : Fr h θ γ) {C : UnitaryIdeleCharacterPair k} {C' : UnitaryIdeleCharacterPair L} (hN : IsNormPullbackCharacters h C C') (m : Measure (IdeleGroup₃ L)) (Ψ : AdelicRowColumn k n → ℂ) :
    VoronoiDifference F C' m Ψ = TorusSum C γ (m.map F.τ) F.v₀ F.w₀ Ψ - TorusSum C γ (m.map F.τ) F.v₀ F.w₀ (RowColumnPairFourier 1 Ψ) := by
  have a := wf k L h n θ γ F C C' m Ψ hN
  have b := wf k L h n θ γ F C C' m (RowColumnPairFourier 1 Ψ) hN
  rw [VoronoiDifference, a.1, b.1, a.2]
theorem mu_mul_torusSum_translate (F : Fr h θ γ) (C : UnitaryIdeleCharacterPair k) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (Ψ : AdelicRowColumn k n → ℂ) (t : G k n) (ht : t ∈ AdelicCentraliser γ) :
    C.mu t * TorusSum C γ (m.map F.τ) F.v₀ F.w₀ (tw t t Ψ) = TorusSum C γ (m.map F.τ) F.v₀ F.w₀ Ψ := by
  unfold TorusSum
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  have hemb : MeasurableEmbedding F.τ := F.τ.toHomeomorph.measurableEmbedding
  rw [mul_left_comm, hemb.integral_map, hemb.integral_map, ← integral_const_mul]
  congr 1
  obtain ⟨u, hu⟩ := F.τ.surjective ⟨t, ht⟩
  have hu' : (F.τ u).1 = t := by rw [hu]
  refine Eq.trans ?_ (integral_mul_right_eq_self (μ := m) _ u)
  refine integral_congr_ae (.of_forall fun s => ?_)
  have e : (F.τ (s * u)).1 = (F.τ s).1 * t := by rw [map_mul]; show (F.τ s).1 * (F.τ u).1 = _; rw [hu']
  simp only [e, tw, Sum.elim_comp_inl, Sum.elim_comp_inr, mu_mul]
  simp only [map_mul, Matrix.vecMul_vecMul, Matrix.mulVec_mulVec, _root_.mul_inv_rev]
  ring
end fr
end SplittingHaarMeasure
theorem SplittingHaarMeasure.torusInvarianceOfDifference_of_torusSumEqVoronoiSum (wf : TorusSumEqVoronoiSum) : TorusInvarianceOfDifference := fun k L _ _ h n θ γ F C C' hN m Ψ hm t ht => by
  rw [SplittingHaarMeasure.voronoiDifference_eq_torusSum_sub wf F hN, SplittingHaarMeasure.voronoiDifference_eq_torusSum_sub wf F hN, SplittingHaarMeasure.rowColumnPairFourier_translate, mul_sub, SplittingHaarMeasure.mu_mul_torusSum_translate F C m _ t ht, SplittingHaarMeasure.mu_mul_torusSum_translate F C m _ t ht]
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)

namespace SplittingHaarMeasure
section gen
open AdelicSymplecticBasics (Pl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem val_inv_adelicGL (x : G K n) : ((jG x)⁻¹).val = adelicMatrixHom₂ x⁻¹ := by rw [← map_inv]; rfl
theorem vGr (a : GL (Fin n) K) : adelicMatrixHom₂ (rationalToAdelicGL₄ K _ a) = a.val.map (φK K) := congrArg Units.val (LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map a)
theorem vG_conj_ratG (x : G K n) (δ : GL (Fin n) K) : adelicMatrixHom₂ (x⁻¹ * rationalToAdelicGL₄ K _ δ * x) = adelicMatrixHom₂ x⁻¹ * δ.val.map (φK K) * adelicMatrixHom₂ x := by
  rw [map_mul, map_mul, vGr]
theorem cpr (v : Pl K) (δ : GL (Fin n) K) : cp v (rationalToAdelicGL₄ K _ δ).2 = GeneralLinearGroup.map (algebraMap K (Fv K v)) δ :=
  Units.ext (Matrix.ext fun _ _ => rfl)
theorem unS {S' : Finset (Pl K)} (δ : GL (Fin n) K) (h : thS S' δ.val.det = 1) (x : G K n) :
    UnS S' (x⁻¹ * rationalToAdelicGL₄ K _ δ * x) := fun v hv => by
  have h' : δ.val.det ≠ 0 ∧ ∀ v ∉ S', ‖algebraMap K (Fv K v) δ.val.det‖ = 1 := by
    unfold thS at h; by_contra hc; rw [if_neg hc] at h; exact zero_ne_one h
  have e : (cp v (x⁻¹ * rationalToAdelicGL₄ K _ δ * x).2).val.det = algebraMap K (Fv K v) δ.val.det := by
    rw [Prod.snd_mul, Prod.snd_mul, map_mul, map_mul, Prod.snd_inv, map_inv, cpr]
    show ((cp v x.2)⁻¹ * GeneralLinearGroup.map _ δ * cp v x.2 : GL (Fin n) (Fv K v)).val.det = _
    rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj']
    exact (RingHom.map_det _ _).symm
  rw [e]; exact h'.2 v hv
theorem red_conj {S' : Finset (Pl K)} {C : UnitaryIdeleCharacterPair K} {μ : Measure (G K n)} {f : Y (G K n) (AdelicRowVector K (Fin n)) → ℂ} {Φ : X (AdeleRingProduct K) n → ℂ}
    (hR : IsRed C μ S' f Φ) (δ : GL (Fin n) K) (h : thS S' δ.val.det = 1) (x : G K n) (v w : AdelicRowVector K (Fin n)) :
    Red C μ f (x⁻¹ * rationalToAdelicGL₄ K _ δ * x) v w = Φ (mk (adelicMatrixHom₂ x⁻¹ * δ.val.map (φK K) * adelicMatrixHom₂ x) v w) := by
  rw [hR, if_pos (unS δ h x), vG_conj_ratG]
theorem Psi_zero {S' : Finset (Pl K)} {C : UnitaryIdeleCharacterPair K} {μ : Measure (G K n)} (Φ : X (AdeleRingProduct K) n → ℂ) (p : X K n)
    (H : ∀ x, Φ (act (jG x) (toA p)) = 0) : Psi C μ Φ p = 0 := by
  simp [Psi, H]
theorem SS_eq_tsum_charpoly_orbits {S' : Finset (Pl K)} {C : UnitaryIdeleCharacterPair K} {μ : Measure (G K n)} (Φ : X (AdeleRingProduct K) n → ℂ) (γ : SquareMatrix₅ K n) (hγ : thS S' γ.det = 1)
    (H : ∀ p : X K n, (mt p).charpoly ≠ γ.charpoly → thS S' (mt p).det = 1 → ∀ x, Φ (act (jG x) (toA p)) = 0) :
    OrbitDeterminantSum C μ (thS S') Φ = ∑' o : {o : Orb K n // (mt o.out.1).charpoly = γ.charpoly}, Psi C μ Φ o.1.out.1 := by
  have t := tsum_subtype {o : Orb K n | (mt o.out.1).charpoly = γ.charpoly} (fun o => Psi C μ Φ o.out.1)
  refine Eq.trans (tsum_congr fun o => ?_) t.symm
  by_cases hp : (mt o.out.1).charpoly = γ.charpoly
  · rw [Set.indicator_of_mem (s := {o : Orb K n | (mt o.out.1).charpoly = γ.charpoly}) hp]
    have e : (mt o.out.1).det = γ.det := by rw [Matrix.det_eq_sign_charpoly_coeff, hp, ← Matrix.det_eq_sign_charpoly_coeff]
    rw [e, hγ, one_mul]
  · rw [Set.indicator_of_notMem (s := {o : Orb K n | (mt o.out.1).charpoly = γ.charpoly}) hp]
    by_cases ht : thS S' (mt o.out.1).det = 1
    · rw [Psi_zero (S' := S') Φ _ (H _ hp ht), mul_zero]
    · have : thS S' (mt o.out.1).det = 0 := by
        unfold thS at ht ⊢; split_ifs at ht ⊢ with h1
        · exact absurd rfl ht
        · rfl
      rw [this, zero_mul]
theorem rationalCharValue_ne_zero (χ : IdeleGroup₃ K →* ℂˣ) {a : K} (h : a ≠ 0) : rv1 χ a ≠ 0 := by
  rw [rv1, dif_neg h]; exact Units.ne_zero _
end gen
section fr
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n}
theorem haar_τ (F : Fr h θ γ) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] : (m.map F.τ).IsHaarMeasure :=
  MulEquiv.isHaarMeasure_map m F.τ.toMulEquiv F.τ.continuous F.τ.symm.continuous
end fr
end SplittingHaarMeasure
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SplittingHaarMeasure in
theorem SplittingHaarMeasure.localisation_of_orbitUnfolding (ss : SchwartzSliceFourier) (rs : GeometricReductionExtension) (un : OrbitUnfolding) (wf : TorusSumEqVoronoiSum) : CharpolyLocalisation := fun k L _ _ h n θ γ F C C' hN hγ T μ m hn hirr hμ hm hth hf hSR => by
  obtain ⟨Φ, hS, hR, e1, e2⟩ := rs k n C T μ hn hμ
  have hz : ∀ (δ : GL (Fin n) k) (x : G k n) v w, δ.val.charpoly ≠ γ.charpoly → Red C μ T.f (x⁻¹ * rationalToAdelicGL₄ k _ δ * x) v w = 0 := by
    intro δ x v w hd
    have : ∀ B : G k n, T.f (x⁻¹ * rationalToAdelicGL₄ k _ δ * x * B, B, v, adelicMatrixHom₂ B⁻¹ *ᵥ w) = 0 := fun B => by
      by_contra hc; exact hd (hf δ x B _ _ hc)
    simp [Red, this]
  have hz' : ∀ p : X k n, (mt p).charpoly ≠ γ.charpoly → thS T.S' (mt p).det = 1 → ∀ (x : G k n) v w,
      Φ (mk ((mt (act (jG x) (toA p)))) v w) = 0 := by
    intro p hp ht x v w
    have hd : (mt p).det ≠ 0 := by
      intro e; rw [thS, if_neg (by simp [e])] at ht; exact zero_ne_one ht
    let δ : GL (Fin n) k := GeneralLinearGroup.mkOfDetNeZero (mt p) hd
    have e := red_conj hR δ ht x v w
    rw [hz δ x v w hp] at e
    refine Eq.trans ?_ e.symm
    congr 2
  have H1 : ∀ p : X k n, (mt p).charpoly ≠ γ.charpoly → thS T.S' (mt p).det = 1 → ∀ x, Φ (act (jG x) (toA p)) = 0 :=
    fun p hp ht x => hz' p hp ht x _ _
  have H2 : ∀ p : X k n, (mt p).charpoly ≠ γ.charpoly → thS T.S' (mt p).det = 1 → ∀ x, RowColumnFourierTransform 1 Φ (act (jG x) (toA p)) = 0 := by
    intro p hp ht x
    simp only [RowColumnFourierTransform, hz' p hp ht x, zero_mul, integral_zero]
  have hν := haar_τ F m
  have sep : γ.charpoly.Separable := hirr.separable
  have hs := ss k n Φ γ 1 hS one_ne_zero
  have u1 := un k n C γ F.v₀ F.w₀ μ (m.map F.τ) Φ sep F.reg hμ hν hS
  have u2 := un k n C γ F.v₀ F.w₀ μ (m.map F.τ) (RowColumnFourierTransform 1 Φ) sep F.reg hμ hν hs.1
  refine ⟨Φ, hS, fun x p => ?_, ?_⟩
  · have e := red_conj hR (GeneralLinearGroup.mkOfDetNeZero γ hγ) hth x (p ∘ .inl ᵥ* adelicMatrixHom₂ x) (adelicMatrixHom₂ x⁻¹ *ᵥ p ∘ .inr)
    refine Eq.trans ?_ e.symm
    rw [slc, act, val_inv_adelicGL]; rfl
  · have e3 : OrbitDeterminantSum C μ (thS T.S') Φ = OrbitDeterminantSum C μ (thS T.S') (RowColumnFourierTransform 1 Φ) := by rw [← e1, ← e2]; exact hSR
    rw [SS_eq_tsum_charpoly_orbits Φ γ hth H1, SS_eq_tsum_charpoly_orbits (RowColumnFourierTransform 1 Φ) γ hth H2, u1.2, u2.2] at e3
    have hD : rv1 C.χ₁ (D1 (mk γ F.v₀ F.w₀)) * rv1 C.χ₂ (D2 (mk γ F.v₀ F.w₀)) ≠ 0 :=
      mul_ne_zero (rationalCharValue_ne_zero _ F.reg.1.ne_zero) (rationalCharValue_ne_zero _ F.reg.2.ne_zero)
    have e4 := mul_left_cancel₀ hD e3
    have e5 : ∀ x, C.mu x * VoronoiDifference F C' m (slc Φ γ x) = C.mu x * TorusSum C γ (m.map F.τ) F.v₀ F.w₀ (slc Φ γ x) -
        C.mu x * TorusSum C γ (m.map F.τ) F.v₀ F.w₀ (slc (RowColumnFourierTransform 1 Φ) γ x) := fun x => by
      rw [voronoiDifference_eq_torusSum_sub wf F hN, ← (hs.2 x).2.2, mul_sub]
    simp only [e5]
    rw [integral_sub u1.1 u2.1, e4, sub_self]
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
theorem rf (sec : SplittingAndTorusExistence) : ReductionFactorises := SplittingHaarMeasure.rf0 sec
theorem loc (sg : SchwartzClosure) (ss : SchwartzSliceFourier) (rs : GeometricReductionExtension) (un : OrbitUnfolding) (wf : TorusSumEqVoronoiSum) : CharpolyLocalisation := SplittingHaarMeasure.localisation_of_orbitUnfolding ss rs un wf
theorem inv (wf : TorusSumEqVoronoiSum) (sec : SplittingAndTorusExistence) : TorusInvarianceOfDifference := SplittingHaarMeasure.torusInvarianceOfDifference_of_torusSumEqVoronoiSum wf
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
