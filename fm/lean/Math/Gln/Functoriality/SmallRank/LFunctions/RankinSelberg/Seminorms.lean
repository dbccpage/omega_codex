import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Calculus
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
variable {φ : G K n → ℂ} {k : ℕ} {B : ℝ}
theorem isEmbedding_rI : IsEmbedding (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).emb
theorem unit_of_matrixRealisation (h : ArchimedeanGL₃ K n) : uI (rI h) = h := by
  have : ∃ g, rI g = rI h := ⟨h, rfl⟩
  rw [uI, dif_pos this]; exact isEmbedding_rI.injective this.choose_spec
theorem localChart_matrixRealisation (φ : G K n → ℂ) (g : G K n) (h : ArchimedeanGL₃ K n) : lc φ g (rI h) = φ (g * (h, 1)) := by rw [lc, unit_of_matrixRealisation]
theorem lc_one (φ : G K n → ℂ) (g : G K n) : lc φ g 1 = φ g := by
  rw [← map_one rI, localChart_matrixRealisation, Prod.mk_one_one, mul_one]
theorem range_matrixRealisation : range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) = {M | IsUnit M} := by
  refine Set.ext fun M => ⟨fun ⟨g, e⟩ => e ▸ (Group.isUnit g).map rI, fun (h : IsUnit M) => ?_⟩
  obtain ⟨a, b⟩ := Prod.isUnit_iff.1 h
  exact ⟨(fun w => (Pi.isUnit_iff.1 a w).unit, fun w => (Pi.isUnit_iff.1 b w).unit), rfl⟩
theorem isOpen_range_rI : IsOpen (range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n)) := by rw [range_matrixRealisation]; exact Units.isOpen
theorem one_mem_range_matrixRealisation : (1 : ArchimedeanMatrixAlgebra₂ K n) ∈ range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := ⟨1, map_one _⟩
theorem inverse_matrixRealisation (h : ArchimedeanGL₃ K n) : Ring.inverse (rI h) = rI h⁻¹ := by
  have := Ring.inverse_unit (rI.toHomUnits h)
  exact this
theorem exists_nhds_one_norm_inv_le : ∃ (s : Set (ArchimedeanMatrixAlgebra₂ K n)) (D : ℝ), IsOpen s ∧ 1 ∈ s ∧ 1 ≤ D ∧ ∀ M ∈ s, ∃ x, rI x = M ∧ ‖rI x⁻¹‖ ≤ D := by
  have c : ContinuousAt (fun M : ArchimedeanMatrixAlgebra₂ K n => ‖Ring.inverse M‖) 1 := (NormedRing.inverse_continuousAt (1 : (ArchimedeanMatrixAlgebra₂ K n)ˣ)).norm
  obtain ⟨s, a, b, d⟩ := mem_nhds_iff.1 (inter_mem (isOpen_range_rI.mem_nhds (one_mem_range_matrixRealisation (K := K) (n := n)))
    (c.eventually_lt_const (lt_add_one _)))
  refine ⟨s, _, b, d, le_add_of_nonneg_left (norm_nonneg (Ring.inverse (1 : ArchimedeanMatrixAlgebra₂ K n))), fun M h => ?_⟩
  obtain ⟨⟨x, rfl⟩, e⟩ := a h
  exact ⟨x, rfl, inverse_matrixRealisation x ▸ le_of_lt e⟩
theorem lc_shift (φ : G K n → ℂ) (g : G K n) (x : ArchimedeanGL₃ K n) {M} (h : M ∈ range rI) :
    lc φ g M = lc φ (g * (x, 1)) (rI x⁻¹ * M) := by
  obtain ⟨y, rfl⟩ := h
  rw [← map_mul, localChart_matrixRealisation, localChart_matrixRealisation, mul_assoc g, Prod.mk_mul_mk x, mul_inv_cancel_left, mul_one]
theorem lc_ev (φ : G K n → ℂ) (g : G K n) (x : ArchimedeanGL₃ K n) : lc φ g =ᶠ[𝓝 (rI x)]
    fun M => lc φ (g * (x, 1)) (ContinuousLinearMap.mul ℝ _ (rI x⁻¹) M + 0) :=
  mem_of_superset (isOpen_range_rI.mem_nhds ⟨x, rfl⟩) fun M h => by simpa using lc_shift φ g x h
theorem matrixRealisation_inv_mul (x : ArchimedeanGL₃ K n) : rI x⁻¹ * rI x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem Sm.at (h : Sm φ) (g x) : ContDiffAt ℝ ∞ (lc φ g) (rI x) := at_of isOpen_range_rI (h g) ⟨x, rfl⟩
theorem smoothFunction_of_contDiffAt_one (h : ∀ g, ContDiffAt ℝ ∞ (lc φ g) 1) : Sm φ := by
  rintro g _ ⟨x, rfl⟩
  refine (ContDiffAt.congr_of_eventuallyEq ?_ (lc_ev φ g x)).contDiffWithinAt
  refine ContDiffAt.comp _ (g := lc φ (g * (x, 1))) ?_ (by fun_prop)
  simpa [matrixRealisation_inv_mul] using h _
theorem RightDerivativesBounded.norm (h : RightDerivativesBounded₂ k B φ) (g) : ‖φ g‖ ≤ B := by simpa [lc_one] using h 0 k.zero_le g
theorem RightDerivativesBounded.nn (h : RightDerivativesBounded₂ k B φ) : 0 ≤ B := (norm_nonneg _).trans (RightDerivativesBounded.norm h 1)
theorem RightDerivativesBounded.mono (h : RightDerivativesBounded₂ k B φ) {k' B'} (a : k' ≤ k) (b : B ≤ B') : RightDerivativesBounded₂ k' B' φ := fun i hi g => (h i (hi.trans a) g).trans b
theorem norm_iteratedFDeriv_lc_le_of_sem (hs : Sm φ) (h : RightDerivativesBounded₂ k B φ) {i} (hi : i ≤ k) (g x) :
    ‖iteratedFDeriv ℝ i (lc φ g) (rI x)‖ ≤ B * ‖rI x⁻¹‖ ^ i := by
  rw [((lc_ev φ g x).iteratedFDeriv ℝ i).eq_of_nhds]
  have e : ContinuousLinearMap.mul ℝ _ (rI x⁻¹) (rI x) + 0 = 1 := by simp [matrixRealisation_inv_mul]
  refine (norm_aff isOpen_range_rI (hs _) _ _ (e ▸ one_mem_range_matrixRealisation) i).trans ?_
  rw [e]
  have := RightDerivativesBounded.nn h
  gcongr
  exacts [h i hi _, ContinuousLinearMap.opNorm_mul_apply_le ..]
theorem localChart_rightTranslate (φ : G K n → ℂ) (x g : G K n) : EqOn (lc (SymplecticTransfer.rt x φ) g)
    (fun M => lc φ (g * x) (ContinuousLinearMap.mulLeftRight ℝ _ (rI x.1⁻¹) (rI x.1) M + 0)) (range rI) := by
  rintro _ ⟨y, rfl⟩
  simp only [ContinuousLinearMap.mulLeftRight_apply, add_zero, ← map_mul, localChart_matrixRealisation, SymplecticTransfer.rt]
  congr 1
  ext <;> simp [mul_assoc]
theorem smoothFunction_rightTranslate (hs : Sm φ) (x : G K n) : Sm (SymplecticTransfer.rt x φ) := fun g => ((hs (g * x)).comp (by fun_prop) (by
  rintro _ ⟨y, rfl⟩
  exact ⟨x.1⁻¹ * y * x.1, by simp⟩)).congr (localChart_rightTranslate φ x g)
theorem sem_rt_mul_pow (hs : Sm φ) (h : RightDerivativesBounded₂ k B φ) (x : G K n) {D : ℝ} (h1 : 1 ≤ D) (hD : ‖rI x.1⁻¹‖ * ‖rI x.1‖ ≤ D) :
    RightDerivativesBounded₂ k (B * D ^ k) (SymplecticTransfer.rt x φ) := fun i hi g => by
  rw [(((localChart_rightTranslate φ x g).eventuallyEq_of_mem (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation)).iteratedFDeriv ℝ i).eq_of_nhds]
  have e : ContinuousLinearMap.mulLeftRight ℝ _ (rI x.1⁻¹) (rI x.1) 1 + 0 = 1 := by simp [matrixRealisation_inv_mul]
  refine (norm_aff isOpen_range_rI (hs _) _ _ (by rw [e]; exact one_mem_range_matrixRealisation) i).trans ?_
  rw [e]
  have := RightDerivativesBounded.nn h
  refine mul_le_mul (h i hi _) ?_ (by positivity) this
  exact (pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ..).trans hD) i).trans
    (pow_le_pow_right₀ h1 hi)
theorem lc_lt (φ : G K n → ℂ) (c : ℂ) (x g : G K n) : lc (fun h => φ (x * h) * c) g = c • lc φ (x * g) := funext fun M => by
  simp [lc, mul_assoc, mul_comm]
theorem smoothFunction_leftTranslate_mul (hs : Sm φ) (c : ℂ) (x : G K n) : Sm fun h => φ (x * h) * c := fun g => by
  rw [lc_lt]; exact (hs _).const_smul c
theorem sem_mul_left_mul_const (hs : Sm φ) (h : RightDerivativesBounded₂ k B φ) (c : ℂ) (x : G K n) : RightDerivativesBounded₂ k (‖c‖ * B) fun h => φ (x * h) * c := fun i hi g => by
  rw [lc_lt, iteratedFDeriv_const_smul_apply ((at_of isOpen_range_rI (hs _) one_mem_range_matrixRealisation).of_le (le_inf i)), norm_smul]
  exact mul_le_mul_of_nonneg_left (h i hi _) (norm_nonneg _)
theorem smoothFunction_const_mul (hs : Sm φ) (c : ℂ) : Sm fun h => c * φ h := by simpa [mul_comm] using smoothFunction_leftTranslate_mul hs c 1
theorem sem_const_mul (hs : Sm φ) (h : RightDerivativesBounded₂ k B φ) (c : ℂ) : RightDerivativesBounded₂ k (‖c‖ * B) fun h => c * φ h := by
  simpa [mul_comm c] using sem_mul_left_mul_const hs h c 1
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {Φ : Y → G K n → ℂ}
theorem iteratedFDeriv_integral_family (hm : ∀ g, AEStronglyMeasurable (Φ · g) ν) (hs : ∀ y, Sm (Φ y))
    (hb : ∀ k, ∃ b, Integrable b ν ∧ ∀ y, RightDerivativesBounded₂ k (b y) (Φ y)) : Sm (fun g => ∫ y, Φ y g ∂ν) ∧
    ∀ i g, Integrable (fun y => iteratedFDeriv ℝ i (lc (Φ y) g) 1) ν ∧
      iteratedFDeriv ℝ i (lc (fun g => ∫ y, Φ y g ∂ν) g) 1 = ∫ y, iteratedFDeriv ℝ i (lc (Φ y) g) 1 ∂ν := by
  obtain ⟨s, D, so, s1, D1, hD⟩ := exists_nhds_one_norm_inv_le (K := K) (n := n)
  have H := fun g => smooth_int (ν := ν) (F := fun y => lc (Φ y) g) so
    (fun y => (hs y g).mono fun M h => let ⟨x, e, _⟩ := hD M h; ⟨x, e⟩) (fun M _ => hm _) fun i => by
      obtain ⟨b, b1, b2⟩ := hb i
      refine ⟨_, b1.mul_const (D ^ i), fun y M h => ?_⟩
      obtain ⟨x, rfl, e⟩ := hD M h
      have := RightDerivativesBounded.nn (b2 y)
      exact (norm_iteratedFDeriv_lc_le_of_sem (hs y) (b2 y) le_rfl g x).trans (by gcongr)
  exact ⟨smoothFunction_of_contDiffAt_one fun g => at_of so (H g).1 s1, fun i g => (H g).2 i 1 s1⟩
theorem sem_integral (hm : ∀ g, AEStronglyMeasurable (Φ · g) ν) (hs : ∀ y, Sm (Φ y))
    (hb : ∀ k, ∃ b, Integrable b ν ∧ ∀ y, RightDerivativesBounded₂ k (b y) (Φ y)) {b : Y → ℝ} (b1 : Integrable b ν) (b2 : ∀ y, RightDerivativesBounded₂ k (b y) (Φ y)) :
    RightDerivativesBounded₂ k (∫ y, b y ∂ν) fun g => ∫ y, Φ y g ∂ν := fun i hi g => by
  rw [((iteratedFDeriv_integral_family hm hs hb).2 i g).2]
  exact norm_integral_le_of_norm_le b1 (.of_forall fun y => b2 y i hi g)
variable {χ : AddChar (AdeleRingProduct K) ℂ}
theorem continuous_partialWhittakerCoefficient (h : IsNondegenerateAdeleCharacter χ) (hc : Continuous φ) (j) : Continuous (PartialWhittakerCoefficient χ j φ) :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV j) ((hc.comp ((continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_snd)).mul continuous_fst)).mul
    (Complex.continuous_conj.comp (h.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp (continuous_subtype_val.comp continuous_snd)))))
theorem continuous_whittakerIntegrand₂ (h : IsNondegenerateAdeleCharacter χ) (hc : Continuous φ) (j g) :
    Continuous fun u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K j => φ (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)) :=
  (hc.comp (by fun_prop)).mul (Complex.continuous_conj.comp (h.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val)))
theorem sm_WK_and_sem_WK (h : IsNondegenerateAdeleCharacter χ) (hc : Continuous φ) (hs : Sm φ) (hb : ∀ k, ∃ B, RightDerivativesBounded₂ k B φ) (j) :
    Sm (PartialWhittakerCoefficient χ j φ) ∧ ∀ k B, RightDerivativesBounded₂ k B φ → RightDerivativesBounded₂ k B (PartialWhittakerCoefficient χ j φ) := by
  have := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := n) j).prob
  have a : ∀ k B, RightDerivativesBounded₂ k B φ → ∀ u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K j, RightDerivativesBounded₂ k B fun g => φ (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)) :=
    fun k B e u => by simpa [h.nrm] using sem_mul_left_mul_const hs e (conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1))) u.1.1
  have b : ∀ k, ∃ b, Integrable b ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K j).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K j)) ∧ ∀ u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K j,
      RightDerivativesBounded₂ k (b u) fun g => φ (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)) := fun k =>
    let ⟨B, e⟩ := hb k; ⟨_, integrable_const B, a k B e⟩
  have c := fun g => (continuous_whittakerIntegrand₂ h hc j g).aestronglyMeasurable (μ := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K j).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K j))
  refine ⟨(iteratedFDeriv_integral_family c (fun u => smoothFunction_leftTranslate_mul hs _ _) b).1, fun k B e => ?_⟩
  have := sem_integral c (fun u => smoothFunction_leftTranslate_mul hs _ _) b (integrable_const B) (a k B e)
  rwa [integral_const, probReal_univ, one_smul] at this
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
variable {φ : G K n → ℂ} {k : ℕ} {B : ℝ} {S : Set (G K n → ℂ)}
def InWeakClosure (S : Set (G K n → ℂ)) (φ : G K n → ℂ) : Prop := ∀ (X : Type) [MeasurableSpace X] (l : Measure X) [IsFiniteMeasure l]
  (p : X → G K n) (η : X → ℂ), Measurable p → Integrable η l → (∀ ψ ∈ S, ∫ x, ψ (p x) * η x ∂l = 0) → ∫ x, φ (p x) * η x ∂l = 0
theorem InWeakClosure.eq (h : InWeakClosure S φ) {a b : G K n} {c : ℂ} (e : ∀ ψ ∈ S, ψ a = c * ψ b) : φ a = c * φ b := by
  have := h Bool Measure.count (fun x => if x then a else b) (fun x => if x then 1 else -c) (measurable_of_finite _)
    (Integrable.of_finite) fun ψ hψ => by simp [integral_count, e ψ hψ, mul_comm]
  simp [integral_count] at this
  linear_combination this
theorem InWeakClosure.q (h : InWeakClosure S φ) {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] {Γ U : Subgroup H} {ν E}
    (q : SymplecticTransfer.IsQ Γ U ν E) {p : U → G K n} (hp : Measurable p) (e : ∀ ψ ∈ S, ∫ u in E, ψ (p u) ∂ν = 0) : ∫ u in E, φ (p u) ∂ν = 0 := by
  have : IsFiniteMeasure (ν.restrict E) := ⟨by simp [q.2.2.1]⟩
  simpa using h _ (ν.restrict E) p 1 hp (integrable_const _) fun ψ a => by simpa using e ψ a
theorem InWeakClosure.cu (h : InWeakClosure S φ) (hc : Continuous φ) (e : ∀ ψ ∈ S, Cu ψ) : Cu φ := by
  refine ⟨⟨hc, fun γ g => by simpa using h.eq (c := 1) fun ψ a => by simpa using (e ψ a).inv γ g⟩, fun g b hb ν E q x => ?_⟩
  exact h.q q (p := fun u => (u.1 * x).1 * g) (by fun_prop : Continuous _).measurable fun ψ a => (e ψ a).cuspidalTranslate g b hb ν E q x
theorem InWeakClosure.fix (h : InWeakClosure S φ) {U} (e : ∀ ψ ∈ S, Fix U ψ) : Fix U φ := fun u hu g => by
  simpa using h.eq (c := 1) fun ψ a => by simpa using e ψ a u hu g
theorem perp {X : Type} [MeasurableSpace X] {μ : Measure X} {σ : Submodule ℂ (X → ℂ)} (hσ : ∀ ψ ∈ σ, MemLp ψ 2 μ) {f : X → ℂ}
    (hf : MemLp f 2 μ) (h : ∀ η, MemLp η 2 μ → (∀ ψ ∈ σ, ∫ x, ψ x * η x ∂μ = 0) → ∫ x, f x * η x ∂μ = 0) (ε : ℝ≥0∞) (e : 0 < ε) :
    ∃ ψ ∈ σ, eLpNorm (f - ψ) 2 μ < ε := by
  let T : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {v | ∃ ψ ∈ σ, v =ᵐ[μ] ψ}
      zero_mem' := ⟨0, zero_mem _, Lp.coeFn_zero ..⟩
      add_mem' := fun ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ⟨_, add_mem a1 b1, (Lp.coeFn_add ..).trans (a2.add b2)⟩
      smul_mem' := fun c _ ⟨a, a1, a2⟩ => ⟨_, σ.smul_mem c a1, (Lp.coeFn_smul ..).trans (a2.const_smul c)⟩ }
  have i : ∀ (w : Lp ℂ 2 μ) a (ha : MemLp a 2 μ), inner ℂ w (ha.toLp a) = ∫ x, a x * conj (w x) ∂μ := fun w a ha => by
    rw [L2.inner_def]
    exact integral_congr_ae (ha.coeFn_toLp.mono fun x e => by simp [e])
  have m : hf.toLp f ∈ T.topologicalClosure := by
    rw [← T.orthogonal_orthogonal_eq_closure]
    refine fun w hw => (i w f hf).trans (h _ (Lp.memLp w).star fun ψ a => ?_)
    exact (i w ψ (hσ ψ a)).symm.trans (T.inner_left_of_mem_orthogonal ⟨ψ, a, MemLp.coeFn_toLp _⟩ hw)
  obtain ⟨v, ⟨ψ, a, b⟩, d⟩ := EMetric.mem_closure_iff.1 m ε e
  refine ⟨ψ, a, ?_⟩
  rwa [Lp.edist_def, eLpNorm_congr_ae (hf.coeFn_toLp.sub b)] at d
theorem InWeakClosure.mem (h : InWeakClosure S φ) (hc : Continuous φ) (hb : ∀ g, ‖φ g‖ ≤ B) (π : Cusp K (Fin n)) (e : ∀ ψ ∈ S, ψ ∈ π.1) : φ ∈ π.1 := by
  obtain ⟨⟨s, hs⟩, μ, D, hμ, hD, H⟩ := π.2
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ D hμ hD).1⟩
  have c : Continuous (res1 φ) := hc.comp continuous_subtype_val
  have l : MemLp (res1 φ) 2 (μ.restrict D) := MemLp.of_bound c.aestronglyMeasurable B (.of_forall fun g => hb _)
  obtain ⟨ψ, a, b⟩ := H.1.2.2 (res1 φ) ⟨c, by
      rintro γ ⟨γ', r⟩ g
      exact (h.eq (a := (γ * g).1) (b := g.1) (c := 1) fun ψ a => by
        rw [one_mul, Subgroup.coe_mul, ← π.rat (e ψ a) γ' g.1]; exact congrArg (fun z => ψ (z * g.1)) r.symm).trans (one_mul _), l,
      fun U hU ν E q x => h.q q (p := fun u => (u.1 * x).1) (by fun_prop : Continuous _).measurable
        fun ψ a => (H.1.1 ⟨ψ, e ψ a, rfl⟩).2.2.2 U hU ν E q x⟩
    (perp (fun ψ a => (H.1.1 a).2.2.1) l fun η a b => h _ _ _ η continuous_subtype_val.measurable
      (a.integrable one_le_two) fun ψ d => b _ ⟨ψ, e ψ d, rfl⟩)
  rwa [show φ = ψ from funext fun g => by
    rw [hs.eq a, show ψ (pj g).1 = φ (pj g).1 from congrFun b _]
    exact h.eq fun ψ d => hs.eq (e ψ d) g]
theorem inWeakClosure_of_tendsto {f : ℕ → G K n → ℂ} (hc : ∀ i, Continuous (f i)) (hb : ∀ i g, ‖f i g‖ ≤ B)
    (hl : ∀ g, Tendsto (f · g) atTop (𝓝 (φ g))) : InWeakClosure (range f) φ := fun X _ l _ p η hp hη h =>
  tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (F := fun i x => f i (p x) * η x) (fun x => B * ‖η x‖)
    (fun i => ((hc i).measurable.comp hp).aestronglyMeasurable.mul hη.1) (hη.norm.const_mul B)
    (fun i => .of_forall fun x => by rw [norm_mul]; gcongr; exact hb _ _) (.of_forall fun x => (hl _).mul_const _))
    (by simp only [h _ (mem_range_self _)]; exact tendsto_const_nhds)
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
  {ν : Measure Y} [SFinite ν] {Φ : Y → G K n → ℂ} {b : Y → ℝ}
theorem fubini_integral_integral_mul_swap_of_bound (hc : Continuous (Function.uncurry Φ)) (b1 : Integrable b ν) (b2 : ∀ y g, ‖Φ y g‖ ≤ b y) {X : Type}
    [MeasurableSpace X] (l : Measure X) [IsFiniteMeasure l] {p : X → G K n} {η : X → ℂ} (hp : Measurable p) (hη : Integrable η l) :
    ∫ x, (∫ y, Φ y (p x) ∂ν) * η x ∂l = ∫ y, ∫ x, Φ y (p x) * η x ∂l ∂ν := by
  simp only [← integral_mul_const]
  refine (integral_integral_swap (f := fun y x => Φ y (p x) * η x) ((b1.mul_prod hη.norm).mono' ?_ (.of_forall fun z => ?_))).symm
  · exact (hc.measurable.comp (measurable_id.prodMap hp)).aestronglyMeasurable.mul hη.1.comp_snd
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (b2 _ _) (norm_nonneg _))
theorem inWeakClosure_integral (hc : Continuous (Function.uncurry Φ)) (b1 : Integrable b ν) (b2 : ∀ y g, ‖Φ y g‖ ≤ b y) :
    InWeakClosure (range Φ) fun g => ∫ y, Φ y g ∂ν := fun X _ l _ p η hp hη h => by
  rw [fubini_integral_integral_mul_swap_of_bound hc b1 b2 l hp hη]; simp [h _ (mem_range_self _)]
theorem cont_int (hc : Continuous (Function.uncurry Φ)) (b1 : Integrable b ν) (b2 : ∀ y g, ‖Φ y g‖ ≤ b y) :
    Continuous fun g => ∫ y, Φ y g ∂ν := continuous_of_dominated (fun g => (hc.uncurry_right g).aestronglyMeasurable)
  (fun g => .of_forall fun y => b2 y g) b1 (.of_forall fun y => hc.uncurry_left y)
structure Fam (ν : Measure Y) (Φ : Y → G K n → ℂ) : Prop where
  cont : Continuous (Function.uncurry Φ)
  cu : ∀ y, Cu (Φ y)
  sm : ∀ y, Sm (Φ y)
  lev : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ ∀ y, Fix U (Φ y)
  bd : ∀ k, ∃ b, Integrable b ν ∧ ∀ y, RightDerivativesBounded₂ k (b y) (Φ y)
theorem Fam.me (F : Fam ν Φ) (g) : AEStronglyMeasurable (Φ · g) ν := (F.cont.uncurry_right g).aestronglyMeasurable
theorem Fam.wl (F : Fam ν Φ) : InWeakClosure (range Φ) fun g => ∫ y, Φ y g ∂ν :=
  let ⟨_, a, b⟩ := F.bd 0; inWeakClosure_integral F.cont a fun y => RightDerivativesBounded.norm (b y)
theorem Fam.sem (F : Fam ν Φ) (b1 : Integrable b ν) (b2 : ∀ y, RightDerivativesBounded₂ k (b y) (Φ y)) : RightDerivativesBounded₂ k (∫ y, b y ∂ν) fun g => ∫ y, Φ y g ∂ν :=
  sem_integral F.me F.sm F.bd b1 b2
theorem Fam.fix (F : Fam ν Φ) {U} (h : ∀ y, Fix U (Φ y)) : Fix U fun g => ∫ y, Φ y g ∂ν :=
  F.wl.fix (forall_mem_range.2 h)
theorem Fam.sc (F : Fam ν Φ) : IsSmoothBoundedCuspidal fun g => ∫ y, Φ y g ∂ν :=
  let ⟨_, a, b⟩ := F.bd 0
  let ⟨U, c, d⟩ := F.lev
  ⟨F.wl.cu (cont_int F.cont a fun y => RightDerivativesBounded.norm (b y)) (forall_mem_range.2 F.cu), (iteratedFDeriv_integral_family F.me F.sm F.bd).1,
    ⟨U, c, F.fix d⟩, fun k => let ⟨_, a, b⟩ := F.bd k; ⟨_, F.sem a b⟩⟩
theorem Fam.mem (F : Fam ν Φ) (π : Cusp K (Fin n)) (h : ∀ y, Φ y ∈ π.1) : (fun g => ∫ y, Φ y g ∂ν) ∈ π.1 :=
  let ⟨_, a⟩ := F.sc.bd 0; F.wl.mem F.sc.cont (RightDerivativesBounded.norm a) π (forall_mem_range.2 h)
theorem partialWhittakerCoefficient_integral₂ {χ : AddChar (AdeleRingProduct K) ℂ} (h : IsNondegenerateAdeleCharacter χ) (hc : Continuous (Function.uncurry Φ)) (b1 : Integrable b ν)
    (b2 : ∀ y g, ‖Φ y g‖ ≤ b y) (j g) : PartialWhittakerCoefficient χ j (fun g => ∫ y, Φ y g ∂ν) g = ∫ y, PartialWhittakerCoefficient χ j (Φ y) g ∂ν := by
  have : IsFiniteMeasure ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K j).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K j)) := ⟨by simp [(LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := n) j).2.2.1]⟩
  have i := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV j).integrableOn (continuous_whittakerIntegrand₂ h (φ := fun _ => 1) continuous_const j g)
  simp only [one_mul] at i
  exact fubini_integral_integral_mul_swap_of_bound hc b1 b2 _ (p := fun u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K j => u.1.1 * g) (by fun_prop : Continuous _).measurable i
theorem Fam.wk (F : Fam ν Φ) {χ : AddChar (AdeleRingProduct K) ℂ} (h : IsNondegenerateAdeleCharacter χ) (j g) :
    PartialWhittakerCoefficient χ j (fun g => ∫ y, Φ y g ∂ν) g = ∫ y, PartialWhittakerCoefficient χ j (Φ y) g ∂ν :=
  let ⟨_, a, b⟩ := F.bd 0; partialWhittakerCoefficient_integral₂ h F.cont a (fun y => RightDerivativesBounded.norm (b y)) j g
theorem isBoundedCuspidal_rightTranslate (h : Cu φ) (c : ℂ) (x : G K n) : Cu fun g => c * φ (g * x) :=
  ⟨⟨continuous_const.mul (h.cont.comp (continuous_mul_const x)), fun γ g => by simp only [mul_assoc, h.inv]⟩,
    fun g b hb ν E q y => by
      have := h.cuspidalTranslate (g * x) b hb ν E q y
      simp only [res1, LinearMap.funLeft_apply, SymplecticTransfer.rt, mul_assoc] at this ⊢
      rw [integral_const_mul, this, mul_zero]⟩
theorem fix_archimedean_rightTranslate {U} (h : Fix U φ) (c : ℂ) (x : ArchimedeanGL₃ K n) : Fix U fun g => c * φ (g * (x, 1)) := fun u hu g => by
  simp only; rw [← h u hu (g * (x, 1))]; simp [mul_assoc]
theorem partialWhittakerCoefficient_mul_rightTranslate (χ : AddChar (AdeleRingProduct K) ℂ) (j) (φ : G K n → ℂ) (c : ℂ) (x g : G K n) :
    PartialWhittakerCoefficient χ j (fun g => c * φ (g * x)) g = c * PartialWhittakerCoefficient χ j φ (g * x) := by
  simp only [PartialWhittakerCoefficient, mul_assoc, integral_const_mul]
theorem rightTranslate_mem_cusp (π : Cusp K (Fin n)) (h : φ ∈ π.1) (c : ℂ) (x : G K n) : (fun g => c * φ (g * x)) ∈ π.1 :=
  π.1.smul_mem c (π.rinv x _ h)
theorem cu_of_mem_cusp (π : Cusp K (Fin n)) (h : φ ∈ π.1) : Cu φ := ⟨⟨π.cont h, π.rat h⟩, fun g => by
  obtain ⟨-, μ, D, -, -, H⟩ := π.2
  exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.cuspidal_of_mem_cuspidal_L2 (H.1.1 ⟨_, π.rinv g _ h, rfl⟩)⟩
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
open AutomorphicRepresentationsGL RankinSelbergTheory.A1
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def cvO (ν : Measure (ArchimedeanGL₃ K n)) (a : ArchimedeanMatrixAlgebra₂ K n → ℂ) : Op K n := fun w h => ∫ x, a (rI x) * w (h * x) ∂ν
def rtO (x : ArchimedeanGL₃ K n) : Op K n := fun w h => w (h * x)
theorem lift_convolution (ν : Measure (ArchimedeanGL₃ K n)) (a : ArchimedeanMatrixAlgebra₂ K n → ℂ) (φ : G K n → ℂ) :
    lift (cvO ν a) φ = fun g => ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν := by
  funext g; simp only [lift, cvO]; congr 1; funext x; congr 2; ext <;> simp
theorem lift_rightTranslate (x : ArchimedeanGL₃ K n) (φ : G K n → ℂ) : lift (rtO x) φ = SymplecticTransfer.rt ((x, 1) : G K n) φ := by
  funext g; simp only [lift, rtO, SymplecticTransfer.rt]; congr 1; ext <;> simp
theorem lift_comp (T S : Op K n) (φ : G K n → ℂ) : lift (fun w => T (S w)) φ = lift T (lift S φ) := rfl
theorem GoodOp.comp {T S : Op K n} (hT : GoodOp T) (hS : GoodOp S) : GoodOp fun w => T (S w) where
  hom c w := by rw [hS.hom, hT.hom]
  sc φ h := hT.sc _ (hS.sc φ h)
  mem π hu φ hφ h := hT.mem π hu _ (hS.mem π hu φ hφ h) (hS.sc φ h)
  wk χ k φ hχ h := by
    rw [lift_comp, hT.wk χ k _ hχ (hS.sc φ h), hS.wk χ k φ hχ h]; rfl
theorem rightTranslate_eq_one_mul (φ : G K n → ℂ) (x : G K n) : SymplecticTransfer.rt x φ = fun g => 1 * φ (g * x) := by
  funext g; simp [SymplecticTransfer.rt]
theorem rightDerivativesBounded_rightTranslate {φ : G K n → ℂ} (hs : Sm φ) {k B} (h : RightDerivativesBounded₂ k B φ) (x : ArchimedeanGL₃ K n) :
    RightDerivativesBounded₂ k (B * (max 1 (‖rI x⁻¹‖ * ‖rI x‖)) ^ k) (SymplecticTransfer.rt ((x, 1) : G K n) φ) :=
  sem_rt_mul_pow hs h (x, 1) (le_max_left _ _) (le_max_right _ _)
theorem smoothCusp_archimedean_rightTranslate {φ : G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) (x : ArchimedeanGL₃ K n) : IsSmoothBoundedCuspidal (SymplecticTransfer.rt ((x, 1) : G K n) φ) := by
  obtain ⟨U, hU, hf⟩ := h.lev
  refine ⟨by rw [rightTranslate_eq_one_mul]; exact isBoundedCuspidal_rightTranslate h.toCu 1 _, smoothFunction_rightTranslate h.sm _, ⟨U, hU, by rw [rightTranslate_eq_one_mul]; exact fix_archimedean_rightTranslate hf 1 x⟩, fun k => ?_⟩
  obtain ⟨B, hB⟩ := h.bd k
  exact ⟨_, rightDerivativesBounded_rightTranslate h.sm hB x⟩
theorem goodOp_rightTranslate (x : ArchimedeanGL₃ K n) : GoodOp (rtO (K := K) x) where
  hom c w := rfl
  sc φ h := by rw [lift_rightTranslate]; exact smoothCusp_archimedean_rightTranslate h x
  mem π hu φ hφ h := by rw [lift_rightTranslate]; exact π.rinv _ _ hφ
  wk χ k φ hχ h := by
    rw [lift_rightTranslate, lift_rightTranslate, rightTranslate_eq_one_mul, rightTranslate_eq_one_mul]; funext g; rw [partialWhittakerCoefficient_mul_rightTranslate]
section cv
variable {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure] {a : ArchimedeanMatrixAlgebra₂ K n → ℂ}
def ConjugationBound (x : ArchimedeanGL₃ K n) : ℝ := max 1 (‖rI x⁻¹‖ * ‖rI x‖)
theorem continuous_Dc₂ : Continuous (ConjugationBound (K := K) (n := n)) :=
  continuous_const.max (((continuous_norm.comp (isEmbedding_rI.continuous.comp continuous_inv))).mul
    (continuous_norm.comp isEmbedding_rI.continuous))
theorem tcc (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) : Continuous fun x : ArchimedeanGL₃ K n => a (rI x) :=
  t.1.continuous.comp isEmbedding_rI.continuous
theorem tcs (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) : HasCompactSupport fun x : ArchimedeanGL₃ K n => a (rI x) := t.2
theorem int_b (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) (k : ℕ) :
    Integrable (fun x : ArchimedeanGL₃ K n => ‖a (rI x)‖ * ConjugationBound x ^ k) ν :=
  ((tcc t).norm.mul (continuous_Dc₂.pow k)).integrable_of_hasCompactSupport (tcs t).norm.mul_right
theorem family_convolution_integrand (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) {φ : G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) :
    Fam ν fun x g => a (rI x) * φ (g * ((x, 1) : G K n)) := by
  obtain ⟨U, hU, hf⟩ := h.lev
  refine ⟨?_, fun x => isBoundedCuspidal_rightTranslate h.toCu _ _, fun x => ?_, ⟨U, hU, fun x => fix_archimedean_rightTranslate hf _ x⟩, fun k => ?_⟩
  · exact ((tcc t).comp continuous_fst).mul (h.cont.comp (continuous_snd.mul
      (continuous_fst.prodMk continuous_const)))
  · exact smoothFunction_const_mul (smoothFunction_rightTranslate h.sm _) _
  · obtain ⟨B, hB⟩ := h.bd k
    refine ⟨fun x => B * (‖a (rI x)‖ * ConjugationBound x ^ k), (int_b t k).const_mul B, fun x => ?_⟩
    have := sem_const_mul (smoothFunction_rightTranslate h.sm _) (rightDerivativesBounded_rightTranslate h.sm hB x) (a (rI x))
    refine RightDerivativesBounded.mono this le_rfl (le_of_eq ?_)
    simp only [ConjugationBound]; ring
theorem exists_sem_lift_cvO (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ B, IsSmoothBoundedCuspidal φ → RightDerivativesBounded₂ k B φ →
    RightDerivativesBounded₂ k (C * B) (lift (cvO ν a) φ) := by
  refine ⟨∫ x, ‖a (rI x)‖ * ConjugationBound x ^ k ∂ν, integral_nonneg fun x => mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _), fun φ B h hB => ?_⟩
  rw [lift_convolution]
  have := (family_convolution_integrand (ν := ν) t h).sem ((int_b t k).const_mul B) fun x =>
    RightDerivativesBounded.mono (sem_const_mul (smoothFunction_rightTranslate h.sm _) (rightDerivativesBounded_rightTranslate h.sm hB x) (a (rI x))) le_rfl (le_of_eq (by simp only [ConjugationBound]; ring))
  rwa [integral_const_mul, mul_comm] at this
theorem goodOp_convolution (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) : GoodOp (cvO ν a) where
  hom c w := by funext h; simp only [cvO, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]
  sc φ h := by rw [lift_convolution]; exact (family_convolution_integrand t h).sc
  mem π hu φ hφ h := by rw [lift_convolution]; exact (family_convolution_integrand t h).mem π fun x => rightTranslate_mem_cusp π hφ _ _
  wk χ k φ hχ h := by
    funext g
    rw [lift_convolution, lift_convolution, (family_convolution_integrand t h).wk hχ]
    exact integral_congr_ae (.of_forall fun x => partialWhittakerCoefficient_mul_rightTranslate χ k φ _ _ g)
end cv
end RankinSelbergTheory.S1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {φ : G K n → ℂ} {k : ℕ} {B : ℝ} {O K0 : Set W} {q : W → ArchimedeanGL₃ K n} {Φ : W → ℂ}
structure SmoothParametrisationData (O K0 : Set W) (q : W → ArchimedeanGL₃ K n) : Prop where
  op : IsOpen O
  cp : IsCompact K0
  sub : K0 ⊆ O
  sm : ContDiffOn ℝ ∞ (fun x => rI (q x)) O
structure IsBumpSupportedIn (K0 : Set W) (Φ : W → ℂ) : Prop where
  sm : ContDiff ℝ ∞ Φ
  su : tsupport Φ ⊆ K0
structure SmoothBoundedFamily (φ : G K n → ℂ) : Prop where
  cont : Continuous φ
  sm : Sm φ
  bd : ∀ k, ∃ B, RightDerivativesBounded₂ k B φ
theorem sb0 (h : IsSmoothBoundedCuspidal φ) : SmoothBoundedFamily φ := ⟨h.cont, h.sm, h.bd⟩
theorem SmoothBoundedFamily.wk (h : SmoothBoundedFamily φ) {χ} (hχ : IsNondegenerateAdeleCharacter χ) (j) : SmoothBoundedFamily (PartialWhittakerCoefficient χ j φ) :=
  ⟨continuous_partialWhittakerCoefficient hχ h.cont j, (sm_WK_and_sem_WK hχ h.cont h.sm h.bd j).1, fun k => (h.bd k).imp ((sm_WK_and_sem_WK hχ h.cont h.sm h.bd j).2 k)⟩
def fo (Φ : W → ℂ) (q : W → ArchimedeanGL₃ K n) (φ : G K n → ℂ) (y : W) (g : G K n) : ℂ := 𝓕 (fun x => Φ x * φ (g * (q x, 1))) y
def ee (x y : W) : ℂ := Real.fourierChar (-inner ℝ x y)
theorem norm_fourierKernel (x y : W) : ‖ee x y‖ = 1 := Circle.norm_coe _
theorem continuous_fourierKernel : Continuous fun p : W × W => ee p.1 p.2 :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
theorem fo_eq_integral (y g) : fo Φ q φ y g = ∫ x, (ee x y * Φ x) * φ (g * (q x, 1)) := by
  simp only [fo, Real.fourier_eq, Circle.smul_def, smul_eq_mul, ee, mul_assoc]
theorem c2 {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y → ℂ}
    (h : Continuous (Function.uncurry f)) {a : Z → X} {b : Z → Y} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun z => f (a z) (b z) := h.comp (ha.prodMk hb)
theorem SmoothParametrisationData.cont (Q : SmoothParametrisationData O K0 q) : ContinuousOn q O := isEmbedding_rI.continuousOn_iff.2 Q.sm.continuousOn
theorem SmoothParametrisationData.cj (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (hc : Continuous φ) : Continuous fun p : W × G K n => Φ p.1 * φ (p.2 * (q p.1, 1)) :=
  continuous_mul_of_tsupport_subset Q.op P.sm.continuous (P.su.trans Q.sub) continuous_fst (hc.comp_continuousOn (continuousOn_snd.mul
    ((Q.cont.comp continuousOn_fst fun _ h => h).prodMk continuousOn_const)))
theorem IsBumpSupportedIn.int (P : IsBumpSupportedIn K0 Φ) (h : IsCompact K0) : Integrable Φ :=
  P.sm.continuous.integrable_of_hasCompactSupport (h.of_isClosed_subset (isClosed_tsupport _) P.su)
theorem SmoothParametrisationData.cy (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (hc : Continuous φ) (y) :
    Continuous (Function.uncurry fun x (g : G K n) => (ee x y * Φ x) * φ (g * (q x, 1))) := by
  simp only [mul_assoc]
  exact (continuous_fourierKernel.comp (continuous_fst.prodMk continuous_const)).mul (Q.cj P hc)
theorem SmoothParametrisationData.bd (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (h : SmoothBoundedFamily φ) (y k) : ∃ b, Integrable b ∧
    ∀ x, RightDerivativesBounded₂ k (b x) fun g => (ee x y * Φ x) * φ (g * (q x, 1)) := by
  obtain ⟨B, hB⟩ := h.bd k
  obtain ⟨D, hD⟩ := Q.cp.exists_bound_of_continuousOn (f := fun x => ‖rI (q x)⁻¹‖ * ‖rI (q x)‖)
    (((isEmbedding_rI.continuous.comp_continuousOn Q.cont.inv).norm.mul Q.sm.continuousOn.norm).mono Q.sub)
  refine ⟨_, (P.int Q.cp).norm.mul_const (B * max 1 D ^ k), fun x => ?_⟩
  by_cases hx : x ∈ K0
  · simpa [norm_fourierKernel, SymplecticTransfer.rt] using sem_const_mul (smoothFunction_rightTranslate h.sm (q x, 1)) (sem_rt_mul_pow h.sm hB (q x, 1) (le_max_left 1 D)
      ((le_abs_self _).trans ((hD x hx).trans (le_max_right _ _)))) (ee x y * Φ x)
  · simpa [image_eq_zero_of_notMem_tsupport fun e => hx (P.su e)] using sem_const_mul h.sm hB 0
theorem SmoothParametrisationData.sx (h : SmoothBoundedFamily φ) (c : ℂ) (x : G K n) : Sm fun g => c * φ (g * x) := smoothFunction_const_mul (smoothFunction_rightTranslate h.sm x) c
theorem SmoothParametrisationData.fam (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (h : IsSmoothBoundedCuspidal φ) (y) : Fam volume fun x g => (ee x y * Φ x) * φ (g * (q x, 1)) :=
  ⟨Q.cy P h.cont y, fun x => isBoundedCuspidal_rightTranslate h.toCu _ _, fun x => SmoothParametrisationData.sx (sb0 h) _ _,
    let ⟨U, a, b⟩ := h.lev; ⟨U, a, fun x => fix_archimedean_rightTranslate b _ _⟩, Q.bd P (sb0 h) y⟩
theorem cont_int' {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] {Φ : W → Z → ℂ} {b : W → ℝ}
    (hc : Continuous (Function.uncurry Φ)) (b1 : Integrable b) (b2 : ∀ y g, ‖Φ y g‖ ≤ b y) :
    Continuous fun g => ∫ y, Φ y g := continuous_of_dominated (fun g => (hc.uncurry_right g).aestronglyMeasurable)
  (fun g => .of_forall fun y => b2 y g) b1 (.of_forall fun y => hc.uncurry_left y)
theorem SmoothParametrisationData.continuous_fourierFamily (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (hc : Continuous φ) (hb : ∀ g, ‖φ g‖ ≤ B) :
    Continuous (Function.uncurry (fo Φ q φ)) := by
  rw [show Function.uncurry (fo Φ q φ) = _ from funext fun p => fo_eq_integral p.1 p.2]
  refine cont_int' (Φ := fun x (p : W × G K n) => (ee x p.1 * Φ x) * φ (p.2 * (q x, 1))) ?_ ((P.int Q.cp).norm.mul_const B)
    fun x p => by rw [norm_mul, norm_mul, norm_fourierKernel, one_mul]; gcongr; exact hb _
  simp only [mul_assoc]
  exact (c2 (f := ee) continuous_fourierKernel continuous_fst continuous_snd.fst).mul
    (c2 (f := fun x (g : G K n) => Φ x * φ (g * (q x, 1))) (Q.cj P hc) continuous_fst continuous_snd.snd)
theorem SmoothParametrisationData.sm_fo (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (h : SmoothBoundedFamily φ) (y) : Sm (fo Φ q φ y) := by
  rw [funext (fo_eq_integral y)]
  exact (iteratedFDeriv_integral_family (fun g => ((Q.cy P h.cont y).uncurry_right g).aestronglyMeasurable) (fun x => SmoothParametrisationData.sx h _ _) (Q.bd P h y)).1
theorem SmoothParametrisationData.sem_fo_rapid_decay (Q : SmoothParametrisationData O K0 q) (k N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Φ : W → ℂ) (a : ℝ) (φ : G K n → ℂ) (B : ℝ), IsBumpSupportedIn K0 Φ → 0 ≤ a →
    (∀ j ≤ N, ∀ x ∈ K0, ‖iteratedFDeriv ℝ j Φ x‖ ≤ a) → SmoothBoundedFamily φ → RightDerivativesBounded₂ (N + k) B φ → ∀ y,
    RightDerivativesBounded₂ k (C * a * B * (1 + ‖y‖) ^ (-(N : ℝ))) (fo Φ q φ y) := by
  obtain ⟨C, C0, hC⟩ := four_dec Q.cp N
  have oS := (isOpen_range_rI (K := K) (n := n)).prod Q.op
  have sP : ContDiffOn ℝ ∞ (fun z : ArchimedeanMatrixAlgebra₂ K n × W => z.1 * rI (q z.2)) (range rI ×ˢ O) :=
    contDiffOn_fst.mul (Q.sm.comp contDiffOn_snd fun _ h => h.2)
  have mP : MapsTo (fun z : ArchimedeanMatrixAlgebra₂ K n × W => z.1 * rI (q z.2)) (range rI ×ˢ O) (range rI) := by
    rintro ⟨_, x⟩ ⟨⟨z, rfl⟩, -⟩; exact ⟨z * q x, map_mul ..⟩
  obtain ⟨D, D1, hD⟩ := unif Q.cp (c := fun x => ((1 : ArchimedeanMatrixAlgebra₂ K n), x)) (by fun_prop)
    (fun x hx => at_of oS sP ⟨one_mem_range_matrixRealisation, Q.sub hx⟩) (N + k)
  obtain ⟨D', hD'⟩ := Q.cp.exists_bound_of_continuousOn (f := fun x => rI (q x)⁻¹)
    ((isEmbedding_rI.continuous.comp_continuousOn Q.cont.inv).mono Q.sub)
  let c : ℝ := (N + k).factorial * max 1 D' ^ (N + k) * D ^ (N + k)
  refine ⟨C * (2 ^ N * c), by positivity, fun Φ a φ B P a0 ha h hB y i hi g => ?_⟩
  have B0 := RightDerivativesBounded.nn hB
  obtain ⟨m1, m2⟩ := mixed isOpen_range_rI Q.op ((h.sm g).comp sP mP) one_mem_range_matrixRealisation i
  set H0 := fun x => iteratedFDeriv ℝ i (fun z => lc φ g (z * rI (q x))) 1
  have e : iteratedFDeriv ℝ i (lc (fo Φ q φ y) g) 1 = 𝓕 (fun x => Φ x • H0 x) y := by
    rw [funext (fo_eq_integral y), ((iteratedFDeriv_integral_family (fun g => ((Q.cy P h.cont y).uncurry_right g).aestronglyMeasurable)
      (fun x => SmoothParametrisationData.sx h _ _) (Q.bd P h y)).2 i g).2, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have : lc (fun g => (ee x y * Φ x) * φ (g * (q x, 1))) g =ᶠ[𝓝 1] (ee x y * Φ x) • fun z => lc φ g (z * rI (q x)) :=
      mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) (by
        rintro _ ⟨z, rfl⟩
        simp [← map_mul, localChart_matrixRealisation, mul_assoc])
    simp only
    rw [(this.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_smul_apply, mul_smul]
    · rfl
    · refine (ContDiffAt.comp _ (g := lc φ g) ?_ (by fun_prop)).of_le (le_inf i)
      simpa using Sm.at h.sm g (q x)
  have b0 : ∀ j ≤ N, ∀ x ∈ K0, ‖iteratedFDeriv ℝ j H0 x‖ ≤ c * B := fun j hj x hx => by
    refine (m2 j x (Q.sub hx)).trans ((norm_comp isOpen_range_rI (h.sm g) oS sP mP ⟨one_mem_range_matrixRealisation, Q.sub hx⟩ (C := B * max 1 D' ^ (N + k))
      (D := D) (fun l hl => ?_) fun l l1 hl => (hD l (by omega) x hx).trans (le_self_pow₀ D1 (by omega))).trans ?_)
    · simp only [one_mul]
      refine (norm_iteratedFDeriv_lc_le_of_sem h.sm hB (by omega) g (q x)).trans (mul_le_mul_of_nonneg_left ?_ B0)
      exact (pow_le_pow_left₀ (norm_nonneg _) ((hD' x hx).trans (le_max_right 1 _)) l).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    · have : j + i ≤ N + k := by omega
      calc _ = (j + i).factorial * max 1 D' ^ (N + k) * D ^ (j + i) * B := by ring
        _ ≤ _ := by simp only [c]; gcongr
  rw [e]
  refine (hC _ (2 ^ N * a * (c * B)) (smooth_smul Q.op P.sm m1 (P.su.trans Q.sub))
    ((tsupport_smul_subset_left _ _).trans P.su) (fun j hj x hx => ?_) (by positivity) y).trans_eq (by ring)
  refine (norm_iteratedFDeriv_smul_le_two_pow Q.op P.sm.contDiffOn m1 (Q.sub hx) (fun l hl => ha l (hl.trans hj) x hx)
    fun l hl => b0 l (hl.trans hj) x hx).trans ?_
  gcongr; exact one_le_two
theorem SmoothParametrisationData.exists_sem_fo_decay (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (h : SmoothBoundedFamily φ) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, RightDerivativesBounded₂ k (C * (1 + ‖y‖) ^ (-(N : ℝ))) (fo Φ q φ y) := by
  obtain ⟨C, C0, hC⟩ := Q.sem_fo_rapid_decay k N
  obtain ⟨a, a1, ha⟩ := unif Q.cp continuous_id (fun x _ => P.sm.contDiffAt) N
  obtain ⟨B, hB⟩ := h.bd (N + k)
  have := RightDerivativesBounded.nn hB
  exact ⟨_, by positivity, hC Φ a φ B P (by positivity) ha h hB⟩
theorem int_dec : Integrable fun y : W => (1 + ‖y‖) ^ (-((Module.finrank ℝ W + 1 : ℕ) : ℝ)) :=
  integrable_one_add_norm (by push_cast; exact lt_add_one _)
theorem SmoothParametrisationData.inv (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (h : SmoothBoundedFamily φ) (g x) :
    ∫ y, ee (-x) y * fo Φ q φ y g = Φ x * φ (g * (q x, 1)) := by
  have c := (Q.cj P h.cont).comp (continuous_id.prodMk (continuous_const (y := g)))
  obtain ⟨C, -, hC⟩ := Q.exists_sem_fo_decay P h 0 (Module.finrank ℝ W + 1)
  obtain ⟨B, hB⟩ := h.bd 0
  have := congrFun (Continuous.fourierInv_fourier_eq (f := fun x => Φ x * φ (g * (q x, 1))) c
    (c.integrable_of_hasCompactSupport (HasCompactSupport.mul_right (Q.cp.of_isClosed_subset (isClosed_tsupport _) P.su)))
    ((int_dec.const_mul C).mono' ((Q.continuous_fourierFamily P h.cont (RightDerivativesBounded.norm hB)).uncurry_right g).aestronglyMeasurable
      (.of_forall fun y => RightDerivativesBounded.norm (hC y) g))) x
  rw [← this, Real.fourierInv_eq]
  simp [ee, fo, Circle.smul_def, real_inner_comm]
variable {u : W → ArchimedeanGL₃ K n}
def HasQuadraticConjugationGrowth (u : W → ArchimedeanGL₃ K n) : Prop := Continuous u ∧ ∃ c : ℝ, ∀ y, ‖rI (u y)⁻¹‖ * ‖rI (u y)‖ ≤ c * (1 + ‖y‖) ^ 2
def st (Φ : W → ℂ) (q u : W → ArchimedeanGL₃ K n) (φ : G K n → ℂ) (g : G K n) : ℂ := ∫ y, 1 * fo Φ q φ y (g * (u y, 1))
theorem HasQuadraticConjugationGrowth.sem (U : HasQuadraticConjugationGrowth u) (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (φ : G K n → ℂ) (C : ℝ) y, Sm φ →
    RightDerivativesBounded₂ k (C * (1 + ‖y‖) ^ (-((Module.finrank ℝ W + 1 + 2 * k : ℕ) : ℝ))) φ →
    RightDerivativesBounded₂ k (c * C * (1 + ‖y‖) ^ (-((Module.finrank ℝ W + 1 : ℕ) : ℝ))) fun g => 1 * φ (g * (u y, 1)) := by
  obtain ⟨-, c, hc⟩ := U
  refine ⟨max 1 c ^ k, by positivity, fun φ C y s h => ?_⟩
  have p : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  have := sem_const_mul (smoothFunction_rightTranslate s (u y, 1)) (sem_rt_mul_pow s h (u y, 1) (D := max 1 c * (1 + ‖y‖) ^ 2)
    (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ p)) ((hc y).trans (by gcongr; exact le_max_right _ _))) 1
  refine RightDerivativesBounded.mono this le_rfl (le_of_eq ?_)
  simp only [Real.rpow_neg (zero_le_one.trans p), Real.rpow_natCast, norm_one, pow_add, mul_pow, pow_mul]
  field_simp
theorem SmoothParametrisationData.sc (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (h : IsSmoothBoundedCuspidal φ) (y) : IsSmoothBoundedCuspidal (fo Φ q φ y) := by
  rw [funext (fo_eq_integral y)]; exact (Q.fam P h y).sc
theorem SmoothParametrisationData.fix (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (h : IsSmoothBoundedCuspidal φ) (y) {U} (e : Fix U φ) : Fix U (fo Φ q φ y) := by
  rw [funext (fo_eq_integral y)]; exact (Q.fam P h y).fix fun x => fix_archimedean_rightTranslate e _ _
theorem SmoothParametrisationData.mem (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (h : IsSmoothBoundedCuspidal φ) (y) (π : Cusp K (Fin n)) (e : φ ∈ π.1) : fo Φ q φ y ∈ π.1 := by
  rw [funext (fo_eq_integral y)]; exact (Q.fam P h y).mem π fun x => rightTranslate_mem_cusp π e _ _
theorem SmoothParametrisationData.wk (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (h : IsSmoothBoundedCuspidal φ) (y) {χ} (hχ : IsNondegenerateAdeleCharacter χ) (j) :
    PartialWhittakerCoefficient χ j (fo Φ q φ y) = fo Φ q (PartialWhittakerCoefficient χ j φ) y := funext fun g => by
  rw [funext (fo_eq_integral y), (Q.fam P h y).wk hχ, fo_eq_integral]; simp only [partialWhittakerCoefficient_mul_rightTranslate]
theorem SmoothParametrisationData.family_fourier_rightTranslate (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (U : HasQuadraticConjugationGrowth u) (h : IsSmoothBoundedCuspidal φ) : Fam volume fun y g => 1 * fo Φ q φ y (g * (u y, 1)) := by
  obtain ⟨B, hB⟩ := h.bd 0
  refine ⟨continuous_const.mul (c2 (Q.continuous_fourierFamily P h.cont (RightDerivativesBounded.norm hB)) continuous_fst (continuous_snd.mul
    ((U.1.comp continuous_fst).prodMk continuous_const))), fun y => isBoundedCuspidal_rightTranslate (Q.sc P h y).toCu _ _,
    fun y => SmoothParametrisationData.sx (sb0 (Q.sc P h y)) _ _, let ⟨V, a, b⟩ := h.lev; ⟨V, a, fun y => fix_archimedean_rightTranslate (Q.fix P h y b) _ _⟩, fun k => ?_⟩
  obtain ⟨c, -, hc⟩ := U.sem k
  obtain ⟨C, -, hC⟩ := Q.exists_sem_fo_decay P (sb0 h) k (Module.finrank ℝ W + 1 + 2 * k)
  exact ⟨_, int_dec.const_mul _, fun y => hc _ C y (Q.sc P h y).sm (hC y)⟩
theorem SmoothParametrisationData.exists_sem_st (Q : SmoothParametrisationData O K0 q) (U : HasQuadraticConjugationGrowth u) (k : ℕ) : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Φ : W → ℂ) (a : ℝ) (φ : G K n → ℂ) (B : ℝ),
    IsBumpSupportedIn K0 Φ → 0 ≤ a → (∀ j ≤ N, ∀ x ∈ K0, ‖iteratedFDeriv ℝ j Φ x‖ ≤ a) → IsSmoothBoundedCuspidal φ → RightDerivativesBounded₂ (N + k) B φ →
    RightDerivativesBounded₂ k (C * a * B) (st Φ q u φ) := by
  obtain ⟨c, c0, hc⟩ := U.sem k
  obtain ⟨C, C0, hC⟩ := Q.sem_fo_rapid_decay k (Module.finrank ℝ W + 1 + 2 * k)
  have i0 : 0 ≤ ∫ y : W, (1 + ‖y‖) ^ (-((Module.finrank ℝ W + 1 : ℕ) : ℝ)) := integral_nonneg fun y => by positivity
  refine ⟨Module.finrank ℝ W + 1 + 2 * k, c * C * _, mul_nonneg (mul_nonneg c0 C0) i0, fun Φ a φ B P a0 ha h hB => ?_⟩
  have := (Q.family_fourier_rightTranslate P U h).sem (int_dec.const_mul _) fun y => hc _ _ y (Q.sc P h y).sm (hC Φ a φ B P a0 ha (sb0 h) hB y)
  rw [integral_const_mul] at this
  exact RightDerivativesBounded.mono this le_rfl (le_of_eq (by ring))
theorem SmoothParametrisationData.partialWhittakerCoefficient_comm_st (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (U : HasQuadraticConjugationGrowth u) (h : IsSmoothBoundedCuspidal φ) {χ} (hχ : IsNondegenerateAdeleCharacter χ) (j) :
    PartialWhittakerCoefficient χ j (st Φ q u φ) = st Φ q u (PartialWhittakerCoefficient χ j φ) := funext fun g => by
  rw [st, ← funext fun y => Q.wk P h y hχ j]
  exact ((Q.family_fourier_rightTranslate P U h).wk hχ j g).trans (by simp only [partialWhittakerCoefficient_mul_rightTranslate])
theorem SmoothParametrisationData.st_mem (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (U : HasQuadraticConjugationGrowth u) (h : IsSmoothBoundedCuspidal φ) (π : Cusp K (Fin n)) (e : φ ∈ π.1) : st Φ q u φ ∈ π.1 :=
  (Q.family_fourier_rightTranslate P U h).mem π fun y => rightTranslate_mem_cusp π (Q.mem P h y π e) _ _
theorem SmoothParametrisationData.st_eq (Q : SmoothParametrisationData O K0 q) (P : IsBumpSupportedIn K0 Φ) (h : SmoothBoundedFamily φ) {g x} (e : ∀ y z, φ (g * (u y, 1) * z) = ee (-x) y * φ (g * z)) :
    st Φ q u φ g = Φ x * φ (g * (q x, 1)) := by
  rw [← Q.inv P h g x, st]
  simp only [fo_eq_integral, e, one_mul, ← integral_const_mul, mul_left_comm]
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk LeadingInclusionMatrix upperLeftEmbedMatrix)
variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [CompleteSpace R] {k : ℕ}
variable (K R m) in
structure ArchimedeanGLEmbedding where
  ι : GL (Fin m) R →* ArchimedeanGL₃ K m
  l : Matrix (Fin m) (Fin m) R →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K m
  val : ∀ g, rI (ι g) = 1 + l (g.val - 1)
abbrev HOp (R : Type) [CommRing R] (m : ℕ) := (GL (Fin m) R → ℂ) → GL (Fin m) R → ℂ
def op (e : ArchimedeanGLEmbedding K m R) (T : HOp R m) : Op K m := fun F g => T (fun h => F (g * e.ι h)) 1
def Eqv (T : HOp R m) : Prop := ∀ w a g, T (fun h => w (a * h)) g = T w (a * g)
def SeminormPolynomialBound (T : ℝ → Op K m) : Prop := ∀ k, ∃ (k' N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t φ B, IsSmoothBoundedCuspidal φ → RightDerivativesBounded₂ k' B φ →
  RightDerivativesBounded₂ k (C * (1 + |t|) ^ N * B) (lift (T t) φ)
structure GoodOperatorFamily (e : ArchimedeanGLEmbedding K m R) (T : ℝ → HOp R m) : Prop where
  eqv : ∀ t, Eqv (T t)
  good : ∀ t, GoodOp (op e (T t))
  sem : SeminormPolynomialBound fun t => op e (T t)
theorem good_comp {S T : Op K m} (a : GoodOp S) (b : GoodOp T) : GoodOp (S ∘ T) :=
  ⟨fun c w => by rw [Function.comp, b.hom, a.hom]; rfl, fun φ h => a.sc _ (b.sc φ h),
    fun π u φ h s => a.mem π u _ (b.mem π u φ h s) (b.sc φ s), fun χ j φ p s =>
      (a.wk χ j _ p (b.sc φ s)).trans (by rw [b.wk χ j φ p s]; rfl)⟩
variable {e : ArchimedeanGLEmbedding K m R}
theorem op_comp (S : HOp R m) {T : HOp R m} (h : Eqv T) : op e (S ∘ T) = op e S ∘ op e T := by
  funext F g
  simp only [op, Function.comp, map_mul, ← mul_assoc]
  congr 1; funext x
  simpa only [map_mul, mul_assoc, mul_one] using (h (fun z => F (g * e.ι z)) x 1).symm
theorem lift_comp (S T : Op K m) (φ : G K m → ℂ) : lift (S ∘ T) φ = lift S (lift T φ) := rfl
theorem GoodOperatorFamily.comp {S T : ℝ → HOp R m} (a : GoodOperatorFamily e S) (b : GoodOperatorFamily e T) : GoodOperatorFamily e fun t => S t ∘ T t := by
  refine ⟨fun t w x g => ?_, fun t => op_comp (e := e) (S t) (b.eqv t) ▸ good_comp (a.good t) (b.good t), fun k => ?_⟩
  · simp only [Function.comp]
    rw [← a.eqv t, funext fun h => b.eqv t w x h]
  · obtain ⟨k1, N1, C1, c1, h1⟩ := a.sem k
    obtain ⟨k2, N2, C2, c2, h2⟩ := b.sem k1
    refine ⟨k2, N1 + N2, C1 * C2, by positivity, fun t φ B s h => ?_⟩
    simp only [op_comp (e := e) (S t) (b.eqv t), lift_comp]
    exact RightDerivativesBounded.mono (h1 t _ _ ((b.good t).sc φ s) (h2 t φ B s h)) le_rfl (le_of_eq (by ring))
theorem op_id : op e id = id := by funext F g; simp [op]
theorem GoodOperatorFamily.id : GoodOperatorFamily e fun _ => id := ⟨fun _ _ _ _ => rfl, fun _ => by
    rw [op_id]; exact ⟨fun _ _ => rfl, fun _ h => h, fun _ _ _ h _ => h, fun _ _ _ _ _ => rfl⟩,
  fun k => ⟨k, 0, 1, zero_le_one, fun t φ B _ h => by simp only [op_id, pow_zero, one_mul]; exact h⟩⟩
theorem lift_op (T : HOp R m) (φ : G K m → ℂ) (g) : lift (op e T) φ g = T (fun h => φ (g * (e.ι h, 1))) 1 := by
  simp only [lift, op]; congr 1; funext h; congr 1; ext <;> simp
theorem toGL_val {A : Type} [CommRing A] {M : Matrix (Fin k) (Fin k) A} (h : IsUnit M) : (toGL M).val = M :=
  Classical.epsilon_spec (p := fun g : GL (Fin k) A => g.val = M) ⟨h.unit, rfl⟩
theorem toGL_inv {A : Type} [CommRing A] {M : Matrix (Fin k) (Fin k) A} (h : IsUnit M) : (toGL M)⁻¹.val = Ring.inverse M := by
  rw [← Ring.inverse_unit, toGL_val h]
abbrev EuclideanModel (V : Type) [AddCommGroup V] [Module ℝ V] := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
variable (k R) in
def euclideanModelEquiv : EuclideanModel (Fin k → R) ≃L[ℝ] (Fin k → R) := toEuclidean.symm
def IsNondegenerateTraceForm (tr : R →ₗ[ℝ] ℝ) : Prop := ∀ x, (∀ y, tr (y * x) = 0) → x = 0
variable {tr : R →ₗ[ℝ] ℝ}
theorem ex_dual (h : IsNondegenerateTraceForm tr) (k : ℕ) : ∃ a : EuclideanModel (Fin k → R) ≃L[ℝ] (Fin k → R), ∀ x y, tr (euclideanModelEquiv R k x ⬝ᵥ a y) = inner ℝ x y := by
  let b := stdOrthonormalBasis ℝ (EuclideanModel (Fin k → R))
  let θ : (Fin k → R) →ₗ[ℝ] EuclideanModel (Fin k → R) :=
    { toFun := fun v => ∑ i, tr (euclideanModelEquiv R k (b i) ⬝ᵥ v) • b i
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, mul_smul] }
  have a : ∀ x v, inner ℝ x (θ v) = tr (euclideanModelEquiv R k x ⬝ᵥ v) := fun x v => by
    conv_rhs => rw [← b.sum_repr' x]
    simp [θ, inner_sum, inner_smul_right, sum_dotProduct, real_inner_comm, mul_comm]
  have i : Function.Injective θ := (injective_iff_map_eq_zero _).2 fun v z => funext fun i => h _ fun y => by
    simpa [z] using (a ((euclideanModelEquiv R k).symm (Pi.single i y)) v).symm
  let E := θ.linearEquivOfInjective i (by simp)
  refine ⟨E.symm.toContinuousLinearEquiv, fun x y => ?_⟩
  rw [← a]; exact congrArg _ (E.apply_symm_apply y)
theorem unit_open {s : (Fin k → R) → Matrix (Fin k) (Fin k) R} (hs : ContDiff ℝ ∞ s) : IsOpen {x | IsUnit (s x)} :=
  Units.isOpen.preimage hs.continuous
theorem inv_smooth {s : (Fin k → R) → Matrix (Fin k) (Fin k) R} (hs : ContDiff ℝ ∞ s) :
    ContDiffOn ℝ ∞ (fun x => (toGL (s x))⁻¹.val) {x | IsUnit (s x)} :=
  ContDiffOn.congr (fun x hx => ((contDiffAt_ringInverse ℝ (IsUnit.unit hx)).comp x hs.contDiffAt).contDiffWithinAt)
    fun x hx => toGL_inv hx
theorem emb_smooth (e : ArchimedeanGLEmbedding K m R) (h : k ≤ m) {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {O : Set X} {q : X → GL (Fin k) R}
    (hq : ContDiffOn ℝ ∞ (fun x => (q x).val) O) : ContDiffOn ℝ ∞ (fun x => rI (e.ι (emb h (q x)))) O := by
  let L : Matrix (Fin k) (Fin k) R →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K m :=
    { toFun := fun M => e.l (LeadingInclusionMatrix R m k * M * (LeadingInclusionMatrix R m k)ᵀ)
      map_add' := fun a b => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a b => by simp }
  refine (contDiffOn_const (c := (1 : ArchimedeanMatrixAlgebra₂ K m)).add ((LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn
    (hq.sub (contDiffOn_const (c := 1))))).congr fun x _ => ?_
  simp [e.val, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, upperLeftEmbedMatrix, L]
  rfl
def euclideanGLParametrisation (e : ArchimedeanGLEmbedding K m R) (h : k ≤ m) (s : (Fin k → R) → Matrix (Fin k) (Fin k) R) (x : EuclideanModel (Fin k → R)) : ArchimedeanGL₃ K m :=
  e.ι (emb h (toGL (s (euclideanModelEquiv R k x)))⁻¹)
variable {s : (Fin k → R) → Matrix (Fin k) (Fin k) R} {K0 : Set (Fin k → R)}
theorem qd (e : ArchimedeanGLEmbedding K m R) (h : k ≤ m) (hs : ContDiff ℝ ∞ s) (hK : IsCompact K0) (hu : ∀ x ∈ K0, IsUnit (s x)) :
    SmoothParametrisationData (euclideanModelEquiv R k ⁻¹' {x | IsUnit (s x)}) (euclideanModelEquiv R k ⁻¹' K0) (euclideanGLParametrisation e h s) :=
  ⟨(unit_open hs).preimage (euclideanModelEquiv R k).continuous, (euclideanModelEquiv R k).toHomeomorph.isCompact_preimage.2 hK, fun x => hu _,
    (emb_smooth e h (inv_smooth hs)).comp (euclideanModelEquiv R k).contDiff.contDiffOn fun _ h => h⟩
structure PolynomialBumpFamily {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (K0 : Set V) (Φ : ℝ → V → ℂ) : Prop where
  sm : ∀ t, ContDiff ℝ ∞ (Φ t)
  su : ∀ t, tsupport (Φ t) ⊆ K0
  bd : ∀ N, ∃ (C : ℝ) (N' : ℕ), 0 ≤ C ∧ ∀ t, ∀ j ≤ N, ∀ x ∈ K0, ‖iteratedFDeriv ℝ j (Φ t) x‖ ≤ C * (1 + |t|) ^ N'
variable {Φ : ℝ → (Fin k → R) → ℂ}
theorem PolynomialBumpFamily.comp_euclideanModelEquiv (P : PolynomialBumpFamily K0 Φ) : PolynomialBumpFamily (euclideanModelEquiv R k ⁻¹' K0) fun t x => Φ t (euclideanModelEquiv R k x) := by
  refine ⟨fun t => (P.sm t).comp (A1.euclideanModelEquiv R k).contDiff, fun t => (tsupport_comp_subset_preimage (Φ t)
    (A1.euclideanModelEquiv R k).continuous).trans (preimage_mono (P.su t)), fun N => ?_⟩
  obtain ⟨C, N', C0, h⟩ := P.bd N
  refine ⟨C * max 1 ‖(A1.euclideanModelEquiv R k).toContinuousLinearMap‖ ^ N, N', by positivity, fun t j hj x hx => ?_⟩
  have := norm_aff isOpen_univ (P.sm t).contDiffOn (A1.euclideanModelEquiv R k).toContinuousLinearMap 0 (x := x) trivial j
  simp only [add_zero] at this
  refine this.trans ((mul_le_mul (h t j hj _ hx) ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) j).trans
    (pow_le_pow_right₀ (le_max_left _ _) hj)) (by positivity) (by positivity)).trans_eq (by ring))
theorem PolynomialBumpFamily.bp {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K0 : Set V} {Φ : ℝ → V → ℂ} (P : PolynomialBumpFamily K0 Φ) (t) :
    IsBumpSupportedIn K0 (Φ t) := ⟨P.sm t, P.su t⟩
theorem ud (e : ArchimedeanGLEmbedding K m R) (hk : k < m) (a : EuclideanModel (Fin k → R) ≃L[ℝ] (Fin k → R)) : HasQuadraticConjugationGrowth fun y => e.ι (xk hk (a y)) := by
  let L0 : EuclideanModel (Fin k → R) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K m :=
    { toFun := fun y => e.l (vecMulVec (LeadingInclusionMatrix R m k *ᵥ a y) (Pi.single ⟨k, hk⟩ 1))
      map_add' := fun a b => by simp [mulVec_add, add_vecMulVec]
      map_smul' := fun a b => by simp [mulVec_smul, smul_vecMulVec] }
  let L := LinearMap.toContinuousLinearMap L0
  have v : ∀ y, rI (e.ι (xk hk (a y))) = 1 + L y := fun y => by simp [e.val, LocalHarmonicAnalysis.MirabolicRankinSelberg.xk_val_eq_xM, LocalHarmonicAnalysis.MirabolicRankinSelberg.xM, L, L0]
  let L' : (ℝ × EuclideanModel (Fin k → R)) →L[ℝ] ArchimedeanMatrixAlgebra₂ K m := (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ _) 1) +
    L.comp (ContinuousLinearMap.snd ℝ ℝ _)
  obtain ⟨c, c0, hc⟩ := L'.isBoundedLinearMap.bound
  have b : ∀ y, ‖1 + L y‖ ≤ c * (1 + ‖y‖) := fun y => by
    have e1 : L' (1, y) = 1 + L y := by simp [L']
    refine (e1 ▸ hc (1, y)).trans (mul_le_mul_of_nonneg_left ?_ c0.le)
    rw [Prod.norm_def, norm_one]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)
  refine ⟨isEmbedding_rI.continuous_iff.2 ((continuous_const.add L.continuous).congr fun y => (v y).symm),
    c ^ 2, fun y => ?_⟩
  rw [← map_inv, LocalHarmonicAnalysis.MirabolicRankinSelberg.columnUnipotent_inv, ← map_neg, v, v]
  exact (mul_le_mul (b _) (b _) (norm_nonneg _) (by positivity)).trans_eq (by rw [norm_neg]; ring)
def cH (tr : R →ₗ[ℝ] ℝ) (u : GL (Fin m) R) : ℂ := Real.fourierChar (tr (supA u.val))
def IsWhittakerBasePoint (e : ArchimedeanGLEmbedding K m R) (χ : AddChar (AdeleRingProduct K) ℂ) (tr : R →ₗ[ℝ] ℝ) (g : G K m) : Prop := ∀ φ, IsSmoothBoundedCuspidal φ → ∀ u, UniT u → ∀ z,
  PartialWhittakerCoefficient χ 1 φ (g * (e.ι u, 1) * z) = cH tr u * PartialWhittakerCoefficient χ 1 φ (g * z)
theorem step (e : ArchimedeanGLEmbedding K m R) (nd : IsNondegenerateTraceForm tr) (hk : k < m) (hs : ContDiff ℝ ∞ s) (hK : IsCompact K0) (hu : ∀ x ∈ K0, IsUnit (s x))
    (P : PolynomialBumpFamily K0 Φ) : ∃ T, GoodOperatorFamily e T ∧ ∀ χ t φ g, IsNondegenerateAdeleCharacter χ → IsSmoothBoundedCuspidal φ → IsWhittakerBasePoint e χ tr g → ∀ h : GL (Fin k) R,
      PartialWhittakerCoefficient χ 1 (lift (op e (T t)) φ) (g * (e.ι (emb hk.le h), 1)) = Φ t (eA k R ᵥ* h.val) *
        PartialWhittakerCoefficient χ 1 φ (g * (e.ι (emb hk.le (h * (toGL (s (eA k R ᵥ* h.val)))⁻¹)), 1)) := by
  obtain ⟨a, ha⟩ := ex_dual nd k
  have Q := qd e hk.le hs hK hu
  have U := ud e hk a
  have P' := P.comp_euclideanModelEquiv
  let T : ℝ → HOp R m := fun t w g => ∫ y, 1 * 𝓕 (fun x => Φ t (euclideanModelEquiv R k x) *
    w (g * xk hk (a y) * emb hk.le (toGL (s (euclideanModelEquiv R k x)))⁻¹)) y
  have E : ∀ t φ, lift (op e (T t)) φ = st (fun x => Φ t (euclideanModelEquiv R k x)) (euclideanGLParametrisation e hk.le s) (fun y => e.ι (xk hk (a y))) φ :=
    fun t φ => funext fun g => by simp [lift_op, T, st, fo, euclideanGLParametrisation, mul_assoc]
  refine ⟨T, ⟨fun t w x g => by simp only [T, mul_assoc], fun t => ⟨fun c w => funext fun g => ?_,
    fun φ h => E t φ ▸ (Q.family_fourier_rightTranslate (P'.bp t) U h).sc, fun π _ φ h s => E t φ ▸ Q.st_mem (P'.bp t) U s π h,
    fun χ j φ p h => by rw [E, E, Q.partialWhittakerCoefficient_comm_st (P'.bp t) U h p]⟩, fun j => ?_⟩, fun χ t φ g p h b z => ?_⟩
  · simp only [op, T, Real.fourier_eq, Pi.smul_apply, smul_eq_mul, Circle.smul_def, ← integral_const_mul, mul_left_comm c]
  · obtain ⟨N, C, C0, h1⟩ := Q.exists_sem_st U j
    obtain ⟨C', N', C0', h2⟩ := P'.bd N
    refine ⟨N + j, N', C * C', by positivity, fun t φ B h hB => ?_⟩
    simp only [E]
    exact RightDerivativesBounded.mono (h1 _ _ φ B (P'.bp t) (by positivity) (h2 t) h hB) le_rfl (le_of_eq (by ring))
  · rw [E, Q.partialWhittakerCoefficient_comm_st (P'.bp t) U h p, Q.st_eq (P'.bp t) ((sb0 h).wk p 1) (x := (euclideanModelEquiv R k).symm (eA k R ᵥ* z.val))]
    · simp [euclideanGLParametrisation, mul_assoc]
    · intro y w
      rw [mul_assoc g, mul_assoc g, show (e.ι (emb hk.le z), (1 : GF K m)) * (e.ι (xk hk (a y)), 1) =
          (e.ι (xk hk (z.val *ᵥ a y)), 1) * (e.ι (emb hk.le z), 1) by
            refine Prod.ext ?_ (by simp)
            simp only [Prod.fst_mul, ← map_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.embed_mul_columnUnipotent],
        mul_assoc (e.ι _, 1), ← mul_assoc g, b φ h _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _), cH, LocalHarmonicAnalysis.MirabolicRankinSelberg.supA_xk_eq_dotProduct, ee, inner_neg_left, neg_neg, ← ha,
        ContinuousLinearEquiv.apply_symm_apply, dotProduct_comm, dotProduct_mulVec, mul_assoc]
end RankinSelbergTheory.A1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleEstimates
open A1
section core
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
def RightMulCLM (X : A) : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip X
theorem Rm_apply (X M : A) : RightMulCLM X M = M * X := rfl
theorem rightMul_one₂ : RightMulCLM (1 : A) = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext fun M => by simp [Rm_apply]
theorem continuous_rightMul : Continuous (RightMulCLM : A → _) := ((ContinuousLinearMap.mul ℝ A).flip).cont
theorem core (i : ℕ) {B ε : ℝ} (B0 : 0 ≤ B) (ε0 : 0 < ε) : ∃ δ > 0, ∀ X : A, ‖X - 1‖ < δ → IsUnit X → ∀ f : A → ℂ,
    ContDiffOn ℝ ∞ f {M | IsUnit M} → ‖iteratedFDeriv ℝ i f 1‖ ≤ B →
    (∀ z : Aˣ, ‖iteratedFDeriv ℝ (i + 1) f z‖ ≤ B * ‖((z⁻¹ : Aˣ) : A)‖ ^ (i + 1)) →
    ‖iteratedFDeriv ℝ i (fun M => f (RightMulCLM X M + 0) - f M) 1‖ ≤ ε := by
  let T : A → _ := fun X => ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) fun _ : Fin i => RightMulCLM X
  have cT : Continuous T := (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin i => A) (fun _ : Fin i => A) ℂ).cont.comp (continuous_pi fun _ => continuous_rightMul)
  have T1 : ∀ B, T 1 B = B := fun B => by
    ext v; simp only [T, rightMul_one₂]; rfl
  have UO : IsOpen {M : A | IsUnit M} := Units.isOpen
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = ‖RightMulCLM (1 : A)‖ + 1 := ⟨_, rfl⟩
  have c₀0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = ‖Ring.inverse (1 : A)‖ + 1 := ⟨_, rfl⟩
  have c₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have ev1 : ∀ᶠ z in 𝓝 (1 : A), IsUnit z ∧ ‖Ring.inverse z‖ ≤ c₁ := by
    have : ContinuousAt (Ring.inverse : A → A) 1 := by
      simpa using NormedRing.inverse_continuousAt (1 : Aˣ)
    filter_upwards [UO.mem_nhds isUnit_one, this.norm.eventually (gt_mem_nhds (show _ < c₁ by rw [hc₁]; linarith))] with z a b
    exact ⟨a, b.le⟩
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.1 ev1
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = B * c₁ ^ (i + 1) := ⟨_, rfl⟩
  have Cb0 : 0 ≤ Cb := by rw [hCb]; positivity
  have mv : ∀ (f : A → ℂ), ContDiffOn ℝ ∞ f {M | IsUnit M} →
      (∀ z : Aˣ, ‖iteratedFDeriv ℝ (i + 1) f z‖ ≤ B * ‖((z⁻¹ : Aˣ) : A)‖ ^ (i + 1)) → ∀ X, X ∈ Metric.ball (1 : A) r →
      ‖iteratedFDeriv ℝ i f X - iteratedFDeriv ℝ i f 1‖ ≤ Cb * ‖X - 1‖ := fun f hf hb X hX => by
    refine (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z hz => ?_) (fun z hz => ?_)
      (Metric.mem_ball_self r0) hX
    · exact (contDiffAt_iteratedFDeriv_smooth (at_of UO hf (hr z hz).1) i).differentiableAt (by simp)
    · obtain ⟨⟨y, rfl⟩, b⟩ := hr z hz
      rw [norm_fderiv_iteratedFDeriv]
      refine (hb y).trans ?_
      rw [Ring.inverse_unit] at b
      rw [hCb]
      gcongr
  have t1 : Tendsto (fun X => ‖T X - T 1‖ * B) (𝓝 1) (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 (show Tendsto T (𝓝 1) (𝓝 (T 1)) from cT.tendsto 1)).mul_const B
    rwa [zero_mul] at this
  have t2 : Tendsto (fun X : A => Cb * ‖X - 1‖ * c₀ ^ i) (𝓝 1) (𝓝 0) := by
    have : Tendsto (fun X : A => Cb * ‖X - 1‖ * c₀ ^ i) (𝓝 1) (𝓝 (Cb * ‖(1 : A) - 1‖ * c₀ ^ i)) :=
      ((((continuous_id.tendsto 1).sub tendsto_const_nhds).norm).const_mul Cb).mul_const _
    simpa using this
  have ε2 : 0 < ε / 2 := half_pos ε0
  have ev : ∀ᶠ X in 𝓝 (1 : A), X ∈ Metric.ball (1 : A) r ∧ ‖T X - T 1‖ * B < ε / 2 ∧ Cb * ‖X - 1‖ * c₀ ^ i < ε / 2 ∧
      ‖RightMulCLM X‖ < c₀ := by
    filter_upwards [Metric.ball_mem_nhds 1 r0, t1.eventually (gt_mem_nhds ε2), t2.eventually (gt_mem_nhds ε2),
      (continuous_rightMul.norm.tendsto 1).eventually (gt_mem_nhds (show _ < c₀ by rw [hc₀]; linarith))] with X a b c d
    exact ⟨a, b, c, d⟩
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨δ, δ0, fun X hX uX f hf nB hb => ?_⟩
  obtain ⟨a, b, c, d⟩ := hδ (by simpa [dist_eq_norm] using hX)
  have hx : RightMulCLM X 1 + 0 ∈ {M : A | IsUnit M} := by simpa [Rm_apply] using uX
  have e1 : RightMulCLM X 1 + 0 = X := by simp [Rm_apply]
  have f1 : ContDiffAt ℝ ∞ f 1 := at_of UO hf isUnit_one
  have f2 : ContDiffAt ℝ ∞ (fun M => f (RightMulCLM X M + 0)) 1 :=
    ContDiffAt.comp (f := fun M => RightMulCLM X M + 0) 1 (at_of UO hf hx) (by fun_prop)
  rw [show (fun M => f (RightMulCLM X M + 0) - f M) = (fun M => f (RightMulCLM X M + 0)) - f from rfl,
    iteratedFDeriv_sub_apply (f2.of_le (le_inf i)) (f1.of_le (le_inf i)), iteratedFDeriv_comp_affine UO hf _ _ hx i, e1]
  set A₀ := iteratedFDeriv ℝ i f 1
  set A₁ := iteratedFDeriv ℝ i f X
  have e2 : A₁.compContinuousLinearMap (fun _ => RightMulCLM X) - A₀ = T X (A₁ - A₀) + (T X - T 1) A₀ := by
    rw [_root_.sub_apply, T1, map_sub]
    simp only [T, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
    abel
  rw [e2]
  have nT : ‖T X‖ ≤ c₀ ^ i := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℂ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
  calc _ ≤ ‖T X (A₁ - A₀)‖ + ‖(T X - T 1) A₀‖ := norm_add_le _ _
    _ ≤ c₀ ^ i * (Cb * ‖X - 1‖) + ‖T X - T 1‖ * B := by
        gcongr
        · exact ((T X).le_opNorm _).trans (mul_le_mul nT (mv f hf hb _ a) (norm_nonneg _) (by positivity))
        · exact ((T X - T 1).le_opNorm _).trans (by gcongr)
    _ ≤ ε := by linarith
end core
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : G K n → ℂ} {k i : ℕ} {B : ℝ}
theorem lc_sub (φ : G K n → ℂ) (g : G K n) (x : ArchimedeanGL₃ K n) : lc (fun g => φ (g * (x, 1)) - φ g) g =ᶠ[𝓝 1]
    fun M => lc φ g (RightMulCLM (rI x) M + 0) - lc φ g M := by
  filter_upwards [isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation] with M hM
  obtain ⟨y, rfl⟩ := hM
  simp only [Rm_apply, add_zero, ← map_mul, localChart_matrixRealisation]
  simp [mul_assoc]
theorem norm_iteratedFDeriv_translate_sub_le (hs : Sm φ) (h : RightDerivativesBounded₂ (i + 1) B φ) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ > 0, ∀ x : ArchimedeanGL₃ K n, ‖rI x - 1‖ < δ → ∀ g,
    ‖iteratedFDeriv ℝ i (lc (fun g => φ (g * (x, 1)) - φ g) g) 1‖ ≤ ε := by
  obtain ⟨δ, δ0, H⟩ := core (A := ArchimedeanMatrixAlgebra₂ K n) i (RightDerivativesBounded.nn h) ε0
  refine ⟨δ, δ0, fun x hx g => ?_⟩
  rw [((lc_sub φ g x).iteratedFDeriv ℝ i).eq_of_nhds]
  refine H _ hx ((Group.isUnit x).map rI) _ ?_ (h i (Nat.le_succ i) g) fun z => ?_
  · rw [← range_matrixRealisation]; exact hs g
  · obtain ⟨y, e⟩ : (z : ArchimedeanMatrixAlgebra₂ K n) ∈ range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := by rw [range_matrixRealisation]; exact z.isUnit
    have : ((z⁻¹ : (ArchimedeanMatrixAlgebra₂ K n)ˣ) : ArchimedeanMatrixAlgebra₂ K n) = rI y⁻¹ := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [← e, ← map_mul]; simp
    rw [this, ← e]
    exact norm_iteratedFDeriv_lc_le_of_sem hs h le_rfl g y
theorem rightDerivativesBounded_translate_sub (hs : Sm φ) (h : RightDerivativesBounded₂ (k + 1) B φ) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ > 0, ∀ x : ArchimedeanGL₃ K n, ‖rI x - 1‖ < δ →
    RightDerivativesBounded₂ k ε fun g => φ (g * (x, 1)) - φ g := by
  choose! δ δ0 H using fun i (hi : i ∈ Finset.range (k + 1)) => norm_iteratedFDeriv_translate_sub_le (i := i) hs
    (RightDerivativesBounded.mono h (by have := Finset.mem_range.1 hi; omega) le_rfl) ε0
  obtain ⟨d, d0, hd⟩ : ∃ d > 0, ∀ i ∈ Finset.range (k + 1), d ≤ δ i := by
    have ne : (Finset.range (k + 1)).Nonempty := ⟨0, by simp⟩
    refine ⟨(Finset.range (k + 1)).inf' ne δ, (Finset.lt_inf'_iff ne).2 δ0, fun i hi => Finset.inf'_le _ hi⟩
  refine ⟨d, d0, fun x hx i hi g => H i (Finset.mem_range.2 (by omega)) x (hx.trans_le (hd i (Finset.mem_range.2 (by omega)))) g⟩
end RankinSelbergTheory.PoleAnalysis.PoleEstimates
end
end
