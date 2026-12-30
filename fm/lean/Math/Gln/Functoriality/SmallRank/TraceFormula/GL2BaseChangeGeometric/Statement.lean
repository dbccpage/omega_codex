import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Statement
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MinimalVectorMajorants
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
section defs
variable {K : Type} [Field K] [NumberField K] {j k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
def IsSchwartzBruhatWithBounds (L m N : ℕ) (M : ℝ) (Φ : AdelicRowVector K ι → ℂ) : Prop := (∀ p, Φ p ≠ 0 → Lev L p) ∧
  (∀ a b (c : ι → FiniteAdeles₄ K), (∀ i, c i ∈ IntegralFiniteAdeles₃ K) → Φ (jn a fun i => b i + L * c i) = Φ (jn a b)) ∧
  (∀ b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun a => Φ (jn a b)) ∧
  ∀ i ≤ m, ∀ a b, ‖iteratedFDeriv ℝ i (fun a => Φ (jn a b)) a‖ ≤ M * (1 + ‖a‖) ^ (-(N : ℝ))
def uA (a : Kˣ) : (AdeleRingProduct K)ˣ := Units.map (φK K).toMonoidHom a
def uv (v : Pl K) (a : Kˣ) : (Fv K v)ˣ := Units.map (algebraMap K (Fv K v)).toMonoidHom a
def Sec (μ' : Measure (G K (j + 1))) (μ : Measure (G K j)) (ν : Measure (G K (j + 1))) : Prop := SFinite ν ∧
  ∀ f : G K (j + 1) → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μ' = ∫⁻ h, ∫⁻ s, f (em j.le_succ h * s) ∂ν ∂μ
def IsDescentWithMajorant (C : UnitaryIdeleCharacterPair K) (ν : Measure (G K (j + 1))) (a b : Kˣ) (Φ : X (AdeleRingProduct K) (j + 1) → ℂ) (Φ' : X (AdeleRingProduct K) j → ℂ) : Prop :=
  (∀ p, Φ' p = ∫ s, Φ (act (jG s) (yd (uA a) (uA b) p)) * C.mu s ∂ν) ∧ ∃ L, 0 < L ∧ ∀ N : ℕ, ∃ M : ℝ, ∀ p,
    ∫⁻ s, ‖Φ (act (jG s) (yd (uA a) (uA b) p))‖ₑ ∂ν ≤ ENNReal.ofReal (M * wt L N p)
def HasRegularSupport (Φ : X (AdeleRingProduct K) j → ℂ) : Prop := ∀ p, Φ p ≠ 0 → d1 p ≠ 0 ∧ d2 p ≠ 0
instance (priority := high) measurableSpace_localGL (n : ℕ) : MeasurableSpace (GLv (Fin n) v) := borel _
instance borelSpace_localGL (n : ℕ) : BorelSpace (GLv (Fin n) v) := ⟨rfl⟩
def localDetCharacterRatio (C : UnitaryIdeleCharacterPair K) (x : GLv (Fin j) v) : ℂ := C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) / C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x))
def localDescent (C : UnitaryIdeleCharacterPair K) (ν : Measure (GLv (Fin (j + 1)) v)) (a b : (Fv K v)ˣ) (g : X (Fv K v) (j + 1) → ℂ) (p : X (Fv K v) j) : ℂ :=
  ∫ s, g (act s (yd a b p)) * localDetCharacterRatio C s ∂ν
def IsLocalSectionMeasure (ν : Measure (GLv (Fin (j + 1)) v)) : Prop := SFinite ν ∧
  (∃ (μ' : Measure (GLv (Fin (j + 1)) v)) (μ : Measure (GLv (Fin j) v)), μ'.IsHaarMeasure ∧ μ.IsHaarMeasure ∧
    ∀ f : GLv (Fin (j + 1)) v → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μ' = ∫⁻ h, ∫⁻ s, f (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h * s) ∂ν ∂μ) ∧
  ∀ (C : UnitaryIdeleCharacterPair K) a b g, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (localDescent C ν a b g) ∧ ∀ p, Integrable (fun s => g (act s (yd a b p))) ν
def LocalPartialFourier (c : Fv K v) (g : X (Fv K v) j → ℂ) (p : X (Fv K v) j) : ℂ :=
  hat (psi v) (fun y => hat (psi v) (fun y' => g (mk (mt p) y y')) (c • rw p)) (c • cl p)
def EqL (C : UnitaryIdeleCharacterPair K) (g g' : X (Fv K v) j → ℂ) : Prop := SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g' ∧
  g - g' ∈ Submodule.span ℂ {f | ∃ x q, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ q ∧ f = fun p => localDetCharacterRatio C x * q (act x p) - q p}
def redL (C : UnitaryIdeleCharacterPair K) (F : YL v k → ℂ) (p : X (Fv K v) k) : ℂ := if h : (mt p).det ≠ 0 then
  ∫ B, F (GeneralLinearGroup.mkOfDetNeZero _ h * B, B, rw p, (B⁻¹).val *ᵥ cl p) *
    (C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det B)) * √‖B.val.det‖ : ℂ)⁻¹ ∂SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin k)) else 0
instance yT0 : TopologicalSpace (G K k × AdelicRowVector K (Fin k) × AdelicRowVector K (Fin k)) := instTopologicalSpaceProd
instance yT : TopologicalSpace (Y (G K k) (AdelicRowVector K (Fin k))) := instTopologicalSpaceProd
def Fam (S' : Finset (Pl K)) (F : Y (G K k) (AdelicRowVector K (Fin k)) → ℂ) : Prop := Continuous F ∧ ∃ (Ψ : G K k → X (AdeleRingProduct K) k → ℂ) (Ω : Set (G K k)) (L : ℕ),
  IsCompact Ω ∧ 0 < L ∧ Continuous (Function.uncurry Ψ) ∧ (∀ B ∉ Ω, Ψ B = 0) ∧ (∀ m N, ∃ M, ∀ B, IsSchwartzBruhatWithBounds L m N M (Ψ B)) ∧
  ∀ B g x y, F (g * B, B, x, adelicMatrixHom₂ B⁻¹ *ᵥ y) = if UnS S' g then Ψ B (mk (adelicMatrixHom₂ g) x y) else 0
def TId (C : UnitaryIdeleCharacterPair K) (θ : K → ℂ) (Φ : X (AdeleRingProduct K) j → ℂ) (d : K) (z : G K j) (c : GL (Fin j) K) : ℂ :=
  C.mu z * rv1 C.χ₂ c.val.det * NN fun a g => (if eL K j ⬝ᵥ a.val *ᵥ eL K j = d then θ (a.val.det / c.val.det) else 0) *
    Φ (act (jG z) (mk (g * jG (iT (rationalToAdelicGL₄ K _ c))).val (eL _ j) (RankinSelbergTheory.rv (eL K j ᵥ* c.val))))
end defs
def AllJ (P : ∀ (K : Type) [Field K] [NumberField K] (j : ℕ), Prop) : Prop := ∀ (K : Type) [Field K] [NumberField K] (j : ℕ), P K j
def SchwartzBruhatCalculus : Prop := (∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ Φ : AdelicRowVector K ι → ℂ, IsAdelicSchwartzBruhat Φ ↔ ∃ L, 0 < L ∧ ∀ m N, ∃ M, IsSchwartzBruhatWithBounds L m N M Φ) ∧
    (∀ L m N M (Φ : AdelicRowVector K ι → ℂ), 0 < L → IsSchwartzBruhatWithBounds L m N M Φ → Continuous Φ ∧ ∀ p, ‖Φ p‖ ≤ M * wt L N p) ∧
    (∀ Φ Φ' : AdelicRowVector K ι → ℂ, IsAdelicSchwartzBruhat Φ → IsAdelicSchwartzBruhat Φ' → IsAdelicSchwartzBruhat (Φ + Φ')) ∧ (∀ (c : ℂ) (Φ : AdelicRowVector K ι → ℂ), IsAdelicSchwartzBruhat Φ → IsAdelicSchwartzBruhat (c • Φ)) ∧
    ∀ S g (Φ : AdelicRowVector K ι → ℂ), (∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g v)) → Away S Φ → IsAdelicSchwartzBruhat (tn S g Φ)) ∧
  AllJ fun K _ _ j => ∀ (x : G K j) (Φ : X (AdeleRingProduct K) j → ℂ), IsAdelicSchwartzBruhat Φ → IsAdelicSchwartzBruhat fun p => Φ (act (jG x) p)
def FCs : Prop := AllJ fun K _ _ j => ∀ S (c : K) (Φ : X (AdeleRingProduct K) j → ℂ), c ≠ 0 → Away S Φ → ∃ Φ', Away S Φ' ∧
  ∀ g, (∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g v)) → (∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (LocalPartialFourier (algebraMap K _ c) (g v))) ∧
    RowColumnFourierTransform c (tn S g Φ) = tn S (fun v => LocalPartialFourier (algebraMap K _ c) (g v)) Φ'
def AdelicDescent : Prop := AllJ fun K _ _ j => ∀ (μ' : Measure (G K (j + 1))) (μ : Measure (G K j)) (S : Finset (Pl K)), μ'.IsHaarMeasure →
  μ.IsHaarMeasure → ∃ (ν : Measure (G K (j + 1))) (νv : ∀ v : Pl K, Measure (GLv (Fin (j + 1)) v)), Sec μ' μ ν ∧ (∀ v ∈ S, IsLocalSectionMeasure (νv v)) ∧
    ∀ (C : UnitaryIdeleCharacterPair K) a b Φ, Away S Φ → ∃ Φ', Away S Φ' ∧ ∀ g, (∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g v)) →
      IsDescentWithMajorant C ν a b (tn S g Φ) (tn S (fun v => localDescent C (νv v) (uv v a) (uv v b) (g v)) Φ')
def OrbitSumAbsolutelyConvergent : Prop := AllJ fun K _ _ j => ∀ (μ : Measure (G K j)) (L : ℕ), μ.IsHaarMeasure → 0 < L → ∃ N : ℕ,
  ∑' o : Orb K j, ∫⁻ x, ENNReal.ofReal (wt L N (act (jG x) (toA o.out.1))) ∂μ < ⊤
def SumTAbsolutelyConvergent : Prop := AllJ fun K _ _ j => ∀ (μ : Measure (G K j)) D (L : ℕ), μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D → 0 < L → ∃ (m N : ℕ) (B : ℝ),
  ∀ (C : UnitaryIdeleCharacterPair K) θ M Φ, (∀ t, ‖θ t‖ ≤ 1) → IsSchwartzBruhatWithBounds L m N M Φ →
    ∫⁻ z in D, ∑' q : AuxiliarySpace₂ K j, ∑' d : K, ‖TId C θ Φ d z q.out‖ₑ ∂μ ≤ ENNReal.ofReal (B * M)
def TIb : Prop := AllJ fun K _ _ j => ∀ (C : UnitaryIdeleCharacterPair K) θ (Φ : X (AdeleRingProduct K) j → ℂ), (∀ t, ‖θ t‖ ≤ 1) → IsAdelicSchwartzBruhat Φ →
  (∀ d c, Continuous fun z => TId C θ Φ d z c) ∧ (∀ c, Continuous fun z => SumTIntegrand C θ Φ z c) ∧
  (∀ z c, HasSum (fun d => TId C θ Φ d z c) (SumTIntegrand C θ Φ z c)) ∧
  (∀ d z c (n : GL (Fin j) K), SymplecticTransfer.UniT n → TId C θ Φ d z (n * c) = TId C θ Φ d z c ∧
    TId C θ Φ d (rationalToAdelicGL₄ K _ n * z) (c * ⟨n.valᵀ, (n⁻¹).valᵀ, by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one], by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]⟩) = TId C θ Φ d z c) ∧
  ∀ Φ', IsAdelicSchwartzBruhat Φ' → ∀ (a : ℂ) z c, SumTIntegrand C θ (a • Φ + Φ') z c = a * SumTIntegrand C θ Φ z c + SumTIntegrand C θ Φ' z c
def OrbitSumRecursion : Prop := AllJ fun K _ _ j => ∀ (C : UnitaryIdeleCharacterPair K) (μ' : Measure (G K (j + 1))) (μ : Measure (G K j)) ν θ Φ
  (Φd : Kˣ × Kˣ → X (AdeleRingProduct K) j → ℂ), μ'.IsHaarMeasure → μ.IsHaarMeasure → Sec μ' μ ν → (∀ t, ‖θ t‖ ≤ 1) → IsAdelicSchwartzBruhat Φ → HasRegularSupport Φ →
  (∀ d, IsDescentWithMajorant C ν d.1 d.2 Φ (Φd d)) →
  OrbitDeterminantSum C μ' θ Φ = ∑' d : Kˣ × Kˣ, rv1 C.χ₂ d.2 * OrbitDeterminantSum C μ (fun t => θ (t * d.1 / d.2)) (Φd d)
def SumTRecursion : Prop := AllJ fun K _ _ j => ∀ (C : UnitaryIdeleCharacterPair K) (μ' : Measure (G K (j + 1))) (μ : Measure (G K j)) ν D' D θ Φ
  (Φd : Kˣ × Kˣ → X (AdeleRingProduct K) j → ℂ), μ'.IsHaarMeasure → μ.IsHaarMeasure → Sec μ' μ ν → IsRationalFundamentalDomain 0 μ' D' → IsRationalFundamentalDomain 0 μ D → (∀ t, ‖θ t‖ ≤ 1) →
  IsAdelicSchwartzBruhat Φ → HasRegularSupport Φ → (∀ d, IsDescentWithMajorant C ν d.1 d.2 Φ (Φd d)) →
  TT C μ' D' θ Φ = ∑' d : Kˣ × Kˣ, rv1 C.χ₂ d.2 * TT C μ D (fun t => θ (t * d.1 / d.2)) (RowColumnFourierTransform (d.1⁻¹ : Kˣ) (Φd d))
def EqG : Prop := AllJ fun K _ _ j => ∀ (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) D θ S g g' (Φ : X (AdeleRingProduct K) j → ℂ), μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D →
  (∀ t, ‖θ t‖ ≤ 1) → Away S Φ → (∀ v ∈ S, EqL C (g v) (g' v)) →
  OrbitDeterminantSum C μ θ (tn S g Φ) = OrbitDeterminantSum C μ θ (tn S g' Φ) ∧ TT C μ D θ (tn S g Φ) = TT C μ D θ (tn S g' Φ)
def RankZeroBaseCase : Prop := (∀ (K : Type) [Field K] [NumberField K] (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K 0)) D θ Φ, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D →
  TT C μ D θ Φ = OrbitDeterminantSum C μ θ Φ) ∧ AllJ fun K _ _ j => ∃ (μ : Measure (G K j)) (D : Set (G K j)), μ.IsHaarMeasure ∧ IsRationalFundamentalDomain 0 μ D
def TopLevelFamilyCondition : Prop := AllJ fun K _ _ k => ∀ T : Top K k, Fam T.S' T.f ∧ Fam T.S' (DualTestFunction T.f)
def TopLevelReductionExtension : Prop := AllJ fun K _ _ k => ∀ (C : UnitaryIdeleCharacterPair K) (T : Top K k) (μ : Measure (G K k)) S, μ.IsHaarMeasure → S ⊆ T.S' →
  (∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (redL C (T.F v)) ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (redL C.dual (Fdv (T.F v)))) ∧
  (∃ Φ, Away S Φ ∧ IsRed C μ T.S' T.f (tn S (fun v => redL C (T.F v)) Φ)) ∧
  ∃ Φ, Away S Φ ∧ IsRed C.dual μ T.S' (DualTestFunction T.f) (tn S (fun v => redL C.dual (Fdv (T.F v))) Φ)
def SumTReduction : Prop := AllJ fun K _ _ k => ∀ (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) D S' F Φ, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D → Fam S' F →
  IsAdelicSchwartzBruhat Φ → IsRed C μ S' F Φ → SumTOriginalVariables C μ D F = TT C μ D (thS S') Φ ∧ SR C μ (Red C μ F) = OrbitDeterminantSum C μ (thS S') Φ
def OrbitSumDuality : Prop := AllJ fun K _ _ k => ∀ (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) S' F, μ.IsHaarMeasure → Fam S' F → Fam S' (DualTestFunction F) →
  SR C μ (VectorPairFourier (Red C μ F)) = SR C.dual μ (Red C.dual μ (DualTestFunction F))
def ExistsMonomialDataClass : Prop := ∃ 𝒰 : ∀ (K : Type) [Field K] [NumberField K] (C : UnitaryIdeleCharacterPair K) (v : Pl K) (η : (Fv K v)ˣ →* ℂˣ) (k : ℕ),
    (X (Fv K v) k → ℂ) → Prop, ∀ (K : Type) [Field K] [NumberField K] (C : UnitaryIdeleCharacterPair K) (v : Pl K) (η : (Fv K v)ˣ →* ℂˣ), Ram η →
  (∀ k, 0 < k → ∃ g, 𝒰 K C v η k g ∧ IsRegularSplitEquivariant η g ∧ ∃ O : Set (Fin k → Fv K v), IsOpen O ∧ O.Nonempty ∧
    ∀ l ∈ O, Function.Injective l ∧ ∃ r : Fin k → (Fv K v)ˣ, ∀ μ : Measure (GLv (Fin k) v), μ.IsHaarMeasure → ∃ c ≠ 0, ∀ a : Fin k → (Fv K v)ˣ,
      localOrbitalIntegral C μ g (mk (diagonal l) (fun i => a i) 1) = if ∀ i, ‖(a i).val‖ = ‖(r i).val‖ then c * ∏ i, (η (a i / r i) : ℂ) else 0) ∧
  (∀ k g, 𝒰 K C v η k g → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g ∧ ∀ p, g p ≠ 0 → (mt p).det ≠ 0 ∧ (0 < k → d1 p ≠ 0 ∧ d2 p ≠ 0)) ∧
  (∀ j g ν a b, 𝒰 K C v η (j + 1) g → IsLocalSectionMeasure ν → ∃ g' g'', EqL C (localDescent C ν a b g) g' ∧ IsRegularSplitEquivariant η⁻¹ g' ∧
    EqL C (LocalPartialFourier (a⁻¹).val (localDescent C ν a b g)) (LocalPartialFourier (a⁻¹).val g') ∧ EqL C (LocalPartialFourier (a⁻¹).val g') g'' ∧ 𝒰 K C v η j g'') ∧
  ∀ k g, 𝒰 K C v η k g → redL C (lift g) = g ∧ (∃ g'', EqL C.dual (redL C.dual (Fdv (lift g))) g'' ∧ 𝒰 K C.dual v η⁻¹ k g'') ∧
    (0 < k → Mono C (lift g) ∧ Mono C.dual (Fdv (lift g)))
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain)
namespace GeometricSideAssembly
variable {K : Type} [Field K] [NumberField K]
theorem ram_inv {v : Pl K} {η : (Fv K v)ˣ →* ℂˣ} (h : Ram η) : Ram η⁻¹ :=
  ⟨h.1.inv, fun x => by simp [h.2.1 x], let ⟨x, a, b⟩ := h.2.2; ⟨x, a, by simpa using b⟩⟩
def pv (v : Pl K) : AdeleRingProduct K →+* Fv K v := (ev v).comp (RingHom.snd _ _)
theorem secondInvariant_localComponent {j : ℕ} (v : Pl K) (p : X (AdeleRingProduct K) j) : d2 (cv v p) = pv v (d2 p) := by
  simp only [d2, dotProduct, map_sum, map_mul]; rfl
theorem firstInvariant_localComponent {j : ℕ} (v : Pl K) (p : X (AdeleRingProduct K) j) : d1 (cv v p) = pv v (d1 p) := by
  simp only [d1, dotProduct, mulVec, map_sum, map_mul]; rfl
theorem algebraMap_inv_eq_localUnit_inv (v : Pl K) (a : Kˣ) : algebraMap K (Fv K v) ((a⁻¹ : Kˣ) : K) = ((uv v a)⁻¹).val := by
  simp [uv]
theorem norm_theta_le_one (S : Finset (Pl K)) (t : K) : ‖thS S t‖ ≤ 1 := by unfold thS; split_ifs <;> simp
end GeometricSideAssembly
open GeometricSideAssembly
theorem geo_of (hL : SchwartzBruhatCalculus) (hF : FCs) (hD : AdelicDescent) (hS : OrbitSumRecursion) (hT : SumTRecursion) (hE : EqG) (hB : RankZeroBaseCase) (hX : TopLevelFamilyCondition) (hR : TopLevelReductionExtension)
    (hRt : SumTReduction) (hDu : OrbitSumDuality) (hU : ExistsMonomialDataClass) : GeometricSide := by
  obtain ⟨𝒰, U⟩ := hU
  have key : ∀ (K : Type) [Field K] [NumberField K] (C : UnitaryIdeleCharacterPair K) (S : Finset (Pl K)) (η : ∀ v : Pl K, (Fv K v)ˣ →* ℂˣ),
      S.Nonempty → (∀ v ∈ S, Ram (η v)) → ∀ j, (∀ i < j, VoronoiFormula C S i) → ∀ (g : ∀ v : Pl K, X (Fv K v) j → ℂ) Φ θ (μ : Measure (G K j)) D,
      (∀ v ∈ S, 𝒰 K C v (η v) j (g v)) → Away S Φ → (∀ t, ‖θ t‖ ≤ 1) → μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D →
      TT C μ D θ (tn S g Φ) = OrbitDeterminantSum C μ θ (tn S g Φ) := by
    intro K _ _ C S η ne ra j
    induction j with
    | zero => exact fun _ g Φ θ μ D _ _ _ h f => hB.1 K C μ D θ _ h f
    | succ j ih =>
      intro V g Φ θ μ' D' u aw th h' f'
      obtain ⟨μ, D, h, f⟩ := hB.2 K j
      obtain ⟨ν, νv, sec, sl, des⟩ := hD K j μ' μ S h' h
      choose Φ' aw' ds using fun d : Kˣ × Kˣ => des C d.1 d.2 Φ aw
      have lc : ∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g v) := fun v m => ((U K C v _ (ra v m)).2.1 _ _ (u v m)).1
      have sch := (hL.1 K _).2.2.2.2 S g Φ lc aw
      have nz : HasRegularSupport (tn S g Φ) := fun p hp => by
        obtain ⟨v, m⟩ := ne
        have : g v (cv v p) ≠ 0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hp) v m
        obtain ⟨a, b⟩ := (((U K C v _ (ra v m)).2.1 _ _ (u v m)).2 _ this).2 j.succ_pos
        rw [firstInvariant_localComponent] at a; rw [secondInvariant_localComponent] at b
        exact ⟨fun e => a (by rw [e, map_zero]), fun e => b (by rw [e, map_zero])⟩
      rw [hT K j C μ' μ ν D' D θ _ _ h' h sec f' f th sch nz fun d => ds d g lc,
        hS K j C μ' μ ν θ _ _ h' h sec th sch nz fun d => ds d g lc]
      refine tsum_congr fun d => congrArg _ ?_
      have ex : ∀ v, ∃ g' g'', v ∈ S → EqL C (localDescent C (νv v) (uv v d.1) (uv v d.2) (g v)) g' ∧ IsRegularSplitEquivariant (η v)⁻¹ g' ∧
          EqL C (LocalPartialFourier ((uv v d.1)⁻¹).val (localDescent C (νv v) (uv v d.1) (uv v d.2) (g v))) (LocalPartialFourier ((uv v d.1)⁻¹).val g') ∧
          EqL C (LocalPartialFourier ((uv v d.1)⁻¹).val g') g'' ∧ 𝒰 K C v (η v) j g'' := fun v => by
        by_cases m : v ∈ S
        · obtain ⟨a, b, c⟩ := (U K C v _ (ra v m)).2.2.1 j (g v) (νv v) (uv v d.1) (uv v d.2) (u v m) (sl v m)
          exact ⟨a, b, fun _ => c⟩
        · exact ⟨0, 0, fun e => (m e).elim⟩
      choose g' g'' H using ex
      have th' : ∀ t, ‖θ (t * d.1 / d.2)‖ ≤ 1 := fun t => th _
      obtain ⟨Ψ, awΨ, fc⟩ := hF K j S ((d.1⁻¹ : Kˣ) : K) (Φ' d) (Units.ne_zero _) (aw' d)
      have e1 := (fc _ fun v m => (H v m).1.1).2
      have e2 := (fc g' fun v m => (H v m).1.2.1).2
      simp only [algebraMap_inv_eq_localUnit_inv] at e1 e2
      rw [e1, (hE K j C μ D _ S _ _ Ψ h f th' awΨ fun v m => (H v m).2.2.1).2,
        (hE K j C μ D _ S _ g'' Ψ h f th' awΨ fun v m => (H v m).2.2.2.1).2,
        ih (fun i hi => V i (hi.trans j.lt_succ_self)) g'' Ψ _ μ D (fun v m => (H v m).2.2.2.2) awΨ th' h f,
        ← (hE K j C μ D _ S _ g'' Ψ h f th' awΨ fun v m => (H v m).2.2.2.1).1, ← e2,
        ← V j j.lt_succ_self μ (fun v => (η v)⁻¹) g' (Φ' d) _ _ h (fun v m => ⟨ram_inv (ra v m), (H v m).2.1⟩) (aw' d) th' (Units.ne_zero _),
        (hE K j C μ D _ S _ g' (Φ' d) h f th' (aw' d) fun v m => (H v m).1).1]
  refine ⟨fun K _ _ C v η k g => Ram η ∧ 𝒰 K C v η k g, fun K _ _ C k k0 => ⟨fun v η ra => ?_, fun v η g u => ?_, ?_⟩⟩
  · obtain ⟨g, u, sl, O, o1, o2, o3⟩ := (U K C v η ra).1 k k0
    refine ⟨g, ⟨ra, u⟩, sl, fun p hp => (((U K C v η ra).2.1 _ _ u).2 p hp).1, O, o1, o2, fun l hl => ?_⟩
    obtain ⟨i, r, hr⟩ := o3 l hl
    refine ⟨i, r, ?_⟩
    intro ms bs μ hμ
    obtain rfl : ms = _root_.borel _ := bs.measurable_eq
    exact hr μ hμ
  · exact ((U K C v η u.1).2.2.2 k g u.2).2.2 k0
  · intro T S η g μ D ne sub hg h f V e
    obtain ⟨lc, ⟨Φ, aw, r⟩, Φ', aw', r'⟩ := hR K k C T μ S h sub
    obtain ⟨fa, fa'⟩ := hX K k T
    have s := (hL.1 K _).2.2.2.2 S _ Φ (fun v m => (lc v m).1) aw
    have s' := (hL.1 K _).2.2.2.2 S _ Φ' (fun v m => (lc v m).2) aw'
    obtain ⟨a1, a2⟩ := hRt K k C μ D T.S' _ _ h f fa s r
    obtain ⟨b1, b2⟩ := hRt K k C.dual μ D T.S' _ _ h f fa' s' r'
    have ex : ∀ v, ∃ g'', v ∈ S → EqL C.dual (redL C.dual (Fdv (T.F v))) g'' ∧ 𝒰 K C.dual v (η v)⁻¹ k g'' := fun v => by
      by_cases m : v ∈ S
      · obtain ⟨a, b⟩ := ((U K C v _ (hg v m).1).2.2.2 k _ (hg v m).2.1.2).2.1
        exact ⟨a, fun _ => (hg v m).2.2 ▸ b⟩
      · exact ⟨0, fun e => (m e).elim⟩
    choose g'' H using ex
    have q := hE K k C.dual μ D _ S _ g'' Φ' h f (norm_theta_le_one T.S') aw' fun v m => (H v m).1
    rw [hDu K k C μ T.S' _ h fa fa', a2, b2, q.1, ← key K C.dual S (fun v => (η v)⁻¹) ne (fun v m => ram_inv (hg v m).1) k
      (fun i hi => (V i hi).2) g'' Φ' _ μ D (fun v m => (H v m).2) aw' (norm_theta_le_one _) h f, ← q.2, ← b1, ← e, a1]
    refine (key K C S η ne (fun v m => (hg v m).1) k (fun i hi => (V i hi).1) _ Φ _ μ D (fun v m => ?_) aw (norm_theta_le_one _) h f).symm
    rw [(hg v m).2.2, ((U K C v _ (hg v m).1).2.2.2 k _ (hg v m).2.1.2).1]; exact (hg v m).2.1.2
end CyclicBaseChange.E
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideTranspose
open SymplecticTransfer (UniT supA)
variable {A B : Type} [CommRing A] [CommRing B] {j : ℕ}
def bm (M : Matrix (Fin j) (Fin j) A) (x y : Fin j → A) (t : A) : Matrix (Fin (j + 1)) (Fin (j + 1)) A :=
  of fun r s => Fin.lastCases (motive := fun _ => A) (Fin.lastCases (motive := fun _ => A) t (fun s => y s) s)
    (fun r => Fin.lastCases (motive := fun _ => A) (x r) (fun s => M r s) s) r
section
variable (M M' : Matrix (Fin j) (Fin j) A) (x y x' y' : Fin j → A) (t t' : A)
@[simp] theorem borderedMatrix_castSucc_castSucc₂ (r s) : bm M x y t (Fin.castSucc r) (Fin.castSucc s) = M r s := by simp [bm]
@[simp] theorem borderedMatrix_castSucc_last₂ (r) : bm M x y t (Fin.castSucc r) (Fin.last j) = x r := by simp [bm]
@[simp] theorem borderedMatrix_last_castSucc₂ (s) : bm M x y t (Fin.last j) (Fin.castSucc s) = y s := by simp [bm]
@[simp] theorem borderedMatrix_last_last₂ : bm M x y t (Fin.last j) (Fin.last j) = t := by simp [bm]
theorem matrix_ext_castSucc_last₂ {N N' : Matrix (Fin (j + 1)) (Fin (j + 1)) A} (a : ∀ r s, N (Fin.castSucc r) (Fin.castSucc s) = N' r.castSucc s.castSucc)
    (b : ∀ r, N (Fin.castSucc r) (Fin.last j) = N' r.castSucc (Fin.last j))
    (c : ∀ r, N (Fin.last j) (Fin.castSucc r) = N' (Fin.last j) r.castSucc)
    (d : N (Fin.last j) (Fin.last j) = N' (Fin.last j) (Fin.last j)) : N = N' := by
  ext r s
  induction r using Fin.lastCases <;> induction s using Fin.lastCases <;> simp [*]
theorem borderedMatrix_mul₃ : bm M x y t * bm M' x' y' t' =
    bm (M * M' + vecMulVec x y') (M *ᵥ x' + t' • x) (y ᵥ* M' + t • y') (y ⬝ᵥ x' + t * t') := by
  apply matrix_ext_castSucc_last₂ <;> intros <;> simp [mul_apply, Fin.sum_univ_castSucc, vecMulVec_apply, mulVec, vecMul, dotProduct, mul_comm]
theorem borderedMatrix_one₂ : bm (1 : Matrix (Fin j) (Fin j) A) 0 0 1 = 1 := by
  apply matrix_ext_castSucc_last₂ <;> intros <;> simp [one_apply, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
theorem borderedMatrix_transpose : (bm M x y t)ᵀ = bm Mᵀ y x t := by apply matrix_ext_castSucc_last₂ <;> intros <;> simp
theorem borderedMatrix_map (f : A →+* B) : (bm M x y t).map f = bm (M.map f) (f ∘ x) (f ∘ y) (f t) := by apply matrix_ext_castSucc_last₂ <;> intros <;> simp
theorem borderedMatrix_inj (h : bm M x y t = bm M' x' y' t') : M = M' ∧ x = x' ∧ y = y' ∧ t = t' :=
  ⟨Matrix.ext fun r s => by simpa using congrFun₂ h r.castSucc s.castSucc,
    funext fun r => by simpa using congrFun₂ h r.castSucc (Fin.last j),
    funext fun r => by simpa using congrFun₂ h (Fin.last j) r.castSucc, by simpa using congrFun₂ h (Fin.last j) (Fin.last j)⟩
theorem det_borderedMatrix_zero_row : (bm M x 0 t).det = M.det * t := by
  rw [det_succ_row _ (Fin.last j), Fin.sum_univ_castSucc]
  have : (bm M x 0 t).submatrix Fin.castSucc Fin.castSucc = M := by ext; simp
  simp [Fin.succAbove_last, this, ← two_mul, mul_comm]
end
theorem eq_bm_submatrix (N : Matrix (Fin (j + 1)) (Fin (j + 1)) A) : N = bm (N.submatrix Fin.castSucc Fin.castSucc)
    (fun r => N r.castSucc (Fin.last j)) (fun r => N (Fin.last j) r.castSucc) (N (Fin.last j) (Fin.last j)) := by
  apply matrix_ext_castSucc_last₂ <;> intros <;> simp
@[simp] theorem eL_last : eL A (j + 1) (Fin.last j) = 1 := by simp [eL]
@[simp] theorem eL_castSucc (r : Fin j) : eL A (j + 1) r.castSucc = 0 := by simp [eL, r.2.ne]
theorem eL_vecMul_eq_last_row (N : Matrix (Fin (j + 1)) (Fin (j + 1)) A) : eL A (j + 1) ᵥ* N = N (Fin.last j) := by
  funext s; simp [vecMul, dotProduct, Fin.sum_univ_castSucc]
theorem mulVec_eL_eq_last_col (N : Matrix (Fin (j + 1)) (Fin (j + 1)) A) : N *ᵥ eL A (j + 1) = fun r => N r (Fin.last j) := by
  funext s; simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
theorem eL_dotProduct_mulVec_eL (N : Matrix (Fin (j + 1)) (Fin (j + 1)) A) : eL A (j + 1) ⬝ᵥ N *ᵥ eL A (j + 1) = N (Fin.last j) (Fin.last j) := by
  simp [mulVec_eL_eq_last_col, dotProduct, Fin.sum_univ_castSucc]
theorem lastBasis_vecMul_unipotent {n : GL (Fin j) A} (h : UniT n) : eL A j ᵥ* n.val = eL A j := by
  cases j with
  | zero => exact Subsingleton.elim _ _
  | succ j =>
    rw [eL_vecMul_eq_last_row, ← vecMul_one (eL A (j + 1)), eL_vecMul_eq_last_row]
    exact funext fun s => h _ _ (Fin.le_last s)
theorem uni_iff {n : GL (Fin j) A} : UniT n ↔ n ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 A :=
  ⟨fun h a b _ e => by rw [h a b e, one_apply]; simp [eq_comm], fun h a b e => by rw [h a b (Nat.zero_le _) e, one_apply]; simp [eq_comm]⟩
theorem col_iff {n : GL (Fin j) A} : CellEstimates.MirabolicSeriesAndConstantTerms.Col 1 n ↔ UniT n :=
  ⟨LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent, fun h a b e => uni_iff.1 h a b (Nat.zero_le _) (by rw [Fin.le_def]; omega)⟩
theorem uni_inv {n : GL (Fin j) A} (h : UniT n) : UniT n⁻¹ := uni_iff.2 (inv_mem (uni_iff.1 h))
theorem uni_det {n : GL (Fin j) A} (h : UniT n) : n.val.det = 1 := (LocalHarmonicAnalysis.Four.rad_col.2 (col_iff.2 h)).det
def PP (g : GL (Fin j) A) (x : Fin j → A) (t : Aˣ) : GL (Fin (j + 1)) A :=
  ⟨bm g.val x 0 t, bm (g⁻¹).val (-((t⁻¹).val • ((g⁻¹).val *ᵥ x))) 0 (t⁻¹).val,
    by simp [borderedMatrix_mul₃, mulVec_neg, mulVec_smul, mulVec_mulVec, borderedMatrix_one₂, -coe_units_inv],
    by simp [borderedMatrix_mul₃, smul_smul, borderedMatrix_one₂, -coe_units_inv]⟩
theorem PP_val_eq_bm (g : GL (Fin j) A) (x t) : (PP g x t).val = bm g.val x 0 t := rfl
theorem parabolicElement_mul₂ (g g' : GL (Fin j) A) (x x' t t') : PP g x t * PP g' x' t' = PP (g * g') (g.val *ᵥ x' + t'.val • x) (t * t') :=
  Units.ext (by simp [PP_val_eq_bm, borderedMatrix_mul₃])
theorem parabolicElement_inv₂ (g : GL (Fin j) A) (x t) : (PP g x t)⁻¹ = PP g⁻¹ (-((t⁻¹).val • ((g⁻¹).val *ᵥ x))) t⁻¹ := Units.ext rfl
theorem uniT_PP_iff {g : GL (Fin j) A} (x) : UniT (PP g x 1) ↔ UniT g := by
  refine ⟨fun h a b e => by simpa [PP_val_eq_bm, one_apply] using h a.castSucc b.castSucc (by simpa), fun h a b e => ?_⟩
  rw [← borderedMatrix_one₂]
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp [PP_val_eq_bm]
  · exact absurd e (not_le.2 (Fin.castSucc_lt_last _))
  · exact h _ _ (by simpa using e)
theorem unipotent_eq_borderedMatrix {n : GL (Fin (j + 1)) A} (h : UniT n) :
    n.val = bm (n.val.submatrix Fin.castSucc Fin.castSucc) (fun r => n.val r.castSucc (Fin.last j)) 0 1 := by
  apply matrix_ext_castSucc_last₂ <;> intros <;> simp [h _ _ (Fin.le_last _), one_apply, (Fin.castSucc_lt_last _).ne']
def ul (n : GL (Fin (j + 1)) A) (h : UniT n) : GL (Fin j) A :=
  ⟨n.val.submatrix Fin.castSucc Fin.castSucc, (n⁻¹).val.submatrix Fin.castSucc Fin.castSucc, by
    have := n.mul_inv
    rw [unipotent_eq_borderedMatrix h, unipotent_eq_borderedMatrix (uni_inv h), borderedMatrix_mul₃, ← borderedMatrix_one₂] at this
    simpa using (borderedMatrix_inj _ _ _ _ _ _ _ _ this).1, by
    have := n.inv_mul
    rw [unipotent_eq_borderedMatrix h, unipotent_eq_borderedMatrix (uni_inv h), borderedMatrix_mul₃, ← borderedMatrix_one₂] at this
    simpa using (borderedMatrix_inj _ _ _ _ _ _ _ _ this).1⟩
theorem PP_ul_eq_self {n : GL (Fin (j + 1)) A} (h : UniT n) : PP (ul n h) (fun r => n.val r.castSucc (Fin.last j)) 1 = n :=
  Units.ext (unipotent_eq_borderedMatrix h).symm
theorem parabolicElement_inj {g g' : GL (Fin j) A} {x x' t t'} (h : PP g x t = PP g' x' t') : g = g' ∧ x = x' ∧ t = t' :=
  let ⟨a, b, _, c⟩ := borderedMatrix_inj _ _ _ _ _ _ _ _ (congrArg Units.val h); ⟨Units.ext a, b, Units.ext c⟩
theorem supA_PP_eq_add (g : GL (Fin j) A) (x) : supA (PP g x 1).val = supA g.val + eL A j ⬝ᵥ x := by
  simp only [SymplecticTransfer.superdiagonalSum_fin, PP_val_eq_bm, Fin.sum_univ_castSucc, Finset.sum_add_distrib, dotProduct, eL]
  simp [eq_comm]
theorem map_parabolicElement (f : A →+* B) (g : GL (Fin j) A) (x t) : GeneralLinearGroup.map f (PP g x t) =
    PP (GeneralLinearGroup.map f g) (f ∘ x) (Units.map f.toMonoidHom t) :=
  Units.ext ((borderedMatrix_map _ _ _ _ f).trans (by congr 1; funext; simp))
theorem emb_eq_PP_zero_one (g : GL (Fin j) A) : LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ g = PP g 0 1 := Units.ext (by
  show LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix _ g.val = bm _ _ _ _
  apply matrix_ext_castSucc_last₂ <;> intros <;> simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne'])
def tr (n : GL (Fin j) A) : GL (Fin j) A := ⟨n.valᵀ, (n⁻¹).valᵀ,
  by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one],
  by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]⟩
theorem tr_val (n : GL (Fin j) A) : (tr n).val = n.valᵀ := rfl
theorem tr_mul (a b : GL (Fin j) A) : tr (a * b) = tr b * tr a := Units.ext (transpose_mul _ _)
theorem tr_inv (a : GL (Fin j) A) : tr a⁻¹ = (tr a)⁻¹ := Units.ext rfl
theorem transpose_leviElement (g : GL (Fin j) A) (t) : tr (PP g 0 t) = PP (tr g) 0 t := Units.ext (borderedMatrix_transpose _ _ _ _)
def dec (x y : Fin j → A) (g : GL (Fin j) A) (t : Aˣ) : GL (Fin (j + 1)) A := PP 1 x 1 * (PP g 0 t * tr (PP 1 y 1))
theorem dec_val (x y : Fin j → A) (g t) :
    (dec x y g t).val = bm (g.val + vecMulVec x (t.val • y)) (t.val • x) (t.val • y) t := by
  simp [dec, tr_val, PP_val_eq_bm, borderedMatrix_transpose, borderedMatrix_mul₃]
theorem dec_inj {x y x' y' : Fin j → A} {g g' t t'} (h : dec x y g t = dec x' y' g' t') : x = x' ∧ y = y' ∧ g = g' ∧ t = t' := by
  have := congrArg Units.val h
  rw [dec_val, dec_val] at this
  obtain ⟨a, b, c, d⟩ := borderedMatrix_inj _ _ _ _ _ _ _ _ this
  obtain rfl := Units.ext d
  obtain rfl : x = x' := (MulAction.injective t) b
  obtain rfl : y = y' := (MulAction.injective t) c
  exact ⟨rfl, rfl, Units.ext (add_right_cancel a), rfl⟩
theorem dec_det (x y : Fin j → A) (g t) : (dec x y g t).val.det = g.val.det * t := by
  simp [dec, tr_val, PP_val_eq_bm, det_borderedMatrix_zero_row]
theorem dec_ex {F : Type} [Field F] (a : GL (Fin (j + 1)) F) (t : Fˣ) (h : a.val (Fin.last j) (Fin.last j) = t) :
    ∃ x y g, dec x y g t = a := by
  let x : Fin j → F := (t⁻¹).val • fun r => a.val r.castSucc (Fin.last j)
  let y : Fin j → F := (t⁻¹).val • fun r => a.val (Fin.last j) r.castSucc
  let M := a.val.submatrix Fin.castSucc Fin.castSucc - vecMulVec x (t.val • y)
  have e : a.val = (PP 1 x 1).val * (bm M 0 0 t * (tr (PP 1 y 1)).val) := by
    conv_lhs => rw [eq_bm_submatrix a.val]
    simp [tr_val, PP_val_eq_bm, borderedMatrix_transpose, borderedMatrix_mul₃, M, x, y, h, smul_smul]
  have d : M.det ≠ 0 := fun z => a.det_ne_zero (by rw [e]; simp [det_borderedMatrix_zero_row, z])
  exact ⟨x, y, GeneralLinearGroup.mkOfDetNeZero M d, Units.ext e.symm⟩
theorem act_mul (x y : GL (Fin j) A) (p : X A j) : act (x * y) p = act y (act x p) := by
  have e1 : ∀ g v w, mt (mk g v w : X A j) = g := fun _ _ _ => rfl
  have e2 : ∀ g v w, rw (mk g v w : X A j) = v := fun _ _ _ => rfl
  have e3 : ∀ g v w, cl (mk g v w : X A j) = w := fun _ _ _ => rfl
  simp only [act, e1, e2, e3, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, vecMul_vecMul, mulVec_mulVec]
theorem d_act (x : GL (Fin j) A) (g v w) : d1 (act x (mk g v w)) = v ⬝ᵥ g *ᵥ w ∧ d2 (act x (mk g v w)) = v ⬝ᵥ w := by
  constructor
  · show (v ᵥ* x.val) ⬝ᵥ ((x⁻¹).val * g * x.val) *ᵥ ((x⁻¹).val *ᵥ w) = _
    simp only [← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  · show (v ᵥ* x.val) ⬝ᵥ ((x⁻¹).val *ᵥ w) = _
    simp only [← dotProduct_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec]
theorem act_mk (x : GL (Fin j) A) (g v w) : act x (mk g v w) = mk ((x⁻¹).val * g * x.val) (v ᵥ* x.val) ((x⁻¹).val *ᵥ w) := rfl
theorem yd_mk_eq_mk_bm (a b : Aˣ) (g : Matrix (Fin j) (Fin j) A) (v w) : yd a b (mk g v w) =
    mk (bm (g + (a⁻¹).val • vecMulVec w v) ((b⁻¹).val • w) v (a.val * (b⁻¹).val)) (eL A _) (b.val • eL A _) := by
  show mk (bm (of fun r s => g r s + w r * v s * (a⁻¹).val) (fun r => w r * (b⁻¹).val) v _) _ _ = _
  congr 2
  · ext; simp [vecMulVec_apply, mul_comm]
  · funext; simp [mul_comm]
theorem key (h z₁ z₂ a c : GL (Fin j) A) (y₁ y₂ x₁ x₂ : Fin j → A) (d b : Aˣ) :
    act (PP h 0 1) (mk ((PP z₁ y₁ 1)⁻¹ * dec x₁ x₂ a d * tr (PP z₂ y₂ 1)⁻¹ * tr (PP c 0 b)⁻¹).val (eL A _)
      (fun r => b.val * eL A _ r)) =
    yd d b (mk ((h⁻¹).val * (z₁⁻¹ * a * tr z₂⁻¹ * tr c⁻¹).val * h.val)
      ((d.val • ((z₂⁻¹).val *ᵥ (x₂ - y₂))) ᵥ* (tr c⁻¹ * h).val) ((h⁻¹).val *ᵥ (d.val • ((z₁⁻¹).val *ᵥ (x₁ - y₁))))) := by
  have e : ∀ (z : GL (Fin j) A) y x, (PP z y 1)⁻¹ * PP 1 x 1 = PP z⁻¹ ((z⁻¹).val *ᵥ (x - y)) 1 := fun z y x => by
    simp [parabolicElement_inv₂, parabolicElement_mul₂, mulVec_sub, sub_eq_add_neg, mulVec_add, mulVec_neg, -coe_units_inv]
  have e' : (PP z₁ y₁ 1)⁻¹ * dec x₁ x₂ a d * tr (PP z₂ y₂ 1)⁻¹ =
      PP z₁⁻¹ ((z₁⁻¹).val *ᵥ (x₁ - y₁)) 1 * PP a 0 d * tr (PP z₂⁻¹ ((z₂⁻¹).val *ᵥ (x₂ - y₂)) 1) := by
    rw [← e, ← e, tr_mul, dec]; simp only [mul_assoc]
  rw [e']
  generalize (z₁⁻¹).val *ᵥ (x₁ - y₁) = β₁
  generalize (z₂⁻¹).val *ᵥ (x₂ - y₂) = β₂
  generalize z₁⁻¹ = w₁
  generalize z₂⁻¹ = w₂
  rw [yd_mk_eq_mk_bm, act_mk]
  congr 1
  · simp only [parabolicElement_inv₂, Units.val_mul, tr_val, PP_val_eq_bm, borderedMatrix_transpose, borderedMatrix_mul₃]
    generalize (c⁻¹).valᵀ = C
    generalize (h⁻¹).val = H
    congr 1
    · simp [mul_vecMulVec, vecMulVec_mul, Matrix.mul_add, Matrix.add_mul, mulVec_smul, smul_vecMul,
        Matrix.mul_assoc, smul_smul]
    · simp [mulVec_smul]
    · simp [smul_vecMul]
    · simp
  · rw [eL_vecMul_eq_last_row, PP_val_eq_bm, ← vecMul_one (eL A _), eL_vecMul_eq_last_row, ← borderedMatrix_one₂]
    funext r; induction r using Fin.lastCases <;> simp
  · show _ *ᵥ (b.val • eL A _) = _
    rw [mulVec_smul, mulVec_eL_eq_last_col, parabolicElement_inv₂, PP_val_eq_bm]
    funext r; induction r using Fin.lastCases <;> simp
end CyclicBaseChange.E.GeometricSideTranspose
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def vc (A : Matrix ι ι (AdeleRingProduct K)) : AdelicRowVector K (ι × ι) := fun p => A p.1 p.2
theorem nrm_row (A : Matrix ι ι (AdeleRingProduct K)) (i : ι) : ‖inf (A i)‖ ≤ ‖inf (vc A)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => norm_le_pi_norm (inf (vc A)) (i, k)
theorem mat_bd {S : Set (AutomorphicRepresentationsGL.GA K ι)} (hS : IsCompact S) : ∃ (c : ℝ) (M : ℕ), 1 ≤ c ∧ 0 < M ∧ ∀ g ∈ S,
    ∀ A : Matrix ι ι (AdeleRingProduct K), ‖inf (vc (A * adelicMatrixHom₂ g))‖ ≤ c * ‖inf (vc A)‖ ∧
      ∀ N, Lev N (vc A) → Lev (N * M) (vc (A * adelicMatrixHom₂ g)) := by
  obtain ⟨c, M, c1, M0, h⟩ := RankinSelbergTheory.act_bd hS
  refine ⟨c, M, c1, M0, fun g hg A => ⟨?_, fun N hN p => ?_⟩⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
    have a1 : ‖inf (vc (A * adelicMatrixHom₂ g)) p‖ ≤ ‖inf (RankinSelbergTheory.act (A p.1) g)‖ := norm_le_pi_norm (inf (RankinSelbergTheory.act (A p.1) g)) p.2
    have a2 := (h g hg (A p.1)).1
    have a3 := mul_le_mul_of_nonneg_left (nrm_row A p.1) (by positivity : 0 ≤ c)
    linarith
  · exact (h g hg (A p.1)).2 N (fun k => hN (p.1, k)) p.2
theorem nrm_tr (A : Matrix ι ι (AdeleRingProduct K)) : ‖inf (vc Aᵀ)‖ ≤ ‖inf (vc A)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => norm_le_pi_norm (inf (vc A)) (p.2, p.1)
theorem lev_tr {N : ℕ} {A : Matrix ι ι (AdeleRingProduct K)} (h : Lev N (vc A)) : Lev N (vc Aᵀ) := fun p => h (p.2, p.1)
theorem adelicMatrix_transpose_eq (g : AutomorphicRepresentationsGL.GA K ι) : (adelicMatrixHom₂ g)ᵀ = adelicMatrixHom₂ (iT g⁻¹) := by rw [RankinSelbergTheory.vG_iT_eq_transpose, inv_inv]
theorem mat_bd2 {S T : Set (AutomorphicRepresentationsGL.GA K ι)} (hS : IsCompact S) (hT : IsCompact T) : ∃ (c : ℝ) (M : ℕ), 1 ≤ c ∧ 0 < M ∧
    ∀ g ∈ S, ∀ h ∈ T, ∀ A : Matrix ι ι (AdeleRingProduct K), ‖inf (vc (adelicMatrixHom₂ g * A * adelicMatrixHom₂ h))‖ ≤ c * ‖inf (vc A)‖ ∧
      ∀ N, Lev N (vc A) → Lev (N * M) (vc (adelicMatrixHom₂ g * A * adelicMatrixHom₂ h)) := by
  obtain ⟨c₁, M₁, a1, b1, h1⟩ := mat_bd hT
  have cs : IsCompact ((fun g : AutomorphicRepresentationsGL.GA K ι => iT g⁻¹) '' S) := hS.image (RankinSelbergTheory.continuous_adelicInvTranspose.comp continuous_inv)
  obtain ⟨c₂, M₂, a2, b2, h2⟩ := mat_bd cs
  refine ⟨c₁ * c₂, M₂ * M₁, by nlinarith, by positivity, fun g hg h hh A => ?_⟩
  have e : adelicMatrixHom₂ g * A = (Aᵀ * adelicMatrixHom₂ (iT g⁻¹))ᵀ := by rw [← adelicMatrix_transpose_eq, ← transpose_mul, transpose_transpose]
  obtain ⟨p1, p2⟩ := h2 _ ⟨g, hg, rfl⟩ Aᵀ
  refine ⟨?_, fun N hN => ?_⟩
  · have q1 := (h1 h hh (adelicMatrixHom₂ g * A)).1
    have q2 : ‖inf (vc (adelicMatrixHom₂ g * A))‖ ≤ c₂ * ‖inf (vc A)‖ := by
      rw [e]
      refine (nrm_tr _).trans (p1.trans ?_)
      have := nrm_tr A
      gcongr
    have := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ c₁)
    linarith
  · have q := p2 N (lev_tr hN)
    have q' : Lev (N * M₂) (vc (adelicMatrixHom₂ g * A)) := by rw [e]; exact lev_tr q
    rw [← mul_assoc]
    exact (h1 h hh _).2 _ q'
theorem exists_summable_majorant_compact {L : ℕ} (hL : 0 < L) {k : ℝ} (hk : RankinSelbergTheory.nd K (ι × ι) < k) {S T : Set (AutomorphicRepresentationsGL.GA K ι)} (hS : IsCompact S)
    (hT : IsCompact T) : ∃ u : Matrix ι ι K → ℝ, Summable u ∧ ∀ g ∈ S, ∀ h ∈ T, ∀ a : Matrix ι ι K,
      wt L k (vc (adelicMatrixHom₂ g * a.map (φK K) * adelicMatrixHom₂ h)) ≤ u a := by
  obtain ⟨c, M, c1, M0, hb⟩ := mat_bd2 hS.inv hT.inv
  have k0 : 0 ≤ k := RankinSelbergTheory.zero_le_nd.trans hk.le
  refine ⟨fun a => c ^ k * wt (L * M) k (vc (a.map (φK K))), ?_, fun g hg h hh a => ?_⟩
  · have s := (RankinSelbergTheory.wt_sum (K := K) (ι := ι × ι) (Nat.mul_pos hL M0) hk).mul_left (c ^ k)
    exact s.comp_injective (i := fun (a : Matrix ι ι K) (p : ι × ι) => a p.1 p.2) fun a b e =>
      Matrix.ext fun x y => congrFun e (x, y)
  set A := a.map (φK K) with hA
  set B := adelicMatrixHom₂ g * A * adelicMatrixHom₂ h with hB
  have i1 : adelicMatrixHom₂ g⁻¹ * adelicMatrixHom₂ g = 1 := by rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]
  have i2 : adelicMatrixHom₂ h * adelicMatrixHom₂ h⁻¹ = 1 := by rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one]
  have eA : adelicMatrixHom₂ g⁻¹ * B * adelicMatrixHom₂ h⁻¹ = A := by
    have : adelicMatrixHom₂ g⁻¹ * B * adelicMatrixHom₂ h⁻¹ = (adelicMatrixHom₂ g⁻¹ * adelicMatrixHom₂ g) * A * (adelicMatrixHom₂ h * adelicMatrixHom₂ h⁻¹) := by
      rw [hB]; simp only [Matrix.mul_assoc]
    rw [this, i1, i2, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨p1, p2⟩ := hb g⁻¹ (Set.inv_mem_inv.2 hg) h⁻¹ (Set.inv_mem_inv.2 hh) B
  rw [eA] at p1 p2
  by_cases hl : Lev L (vc B)
  · have e1 : wt L k (vc B) = (1 + ‖inf (vc B)‖) ^ (-k) := by rw [RankinSelbergTheory.wt, if_pos hl]
    have e2 : wt (L * M) k (vc A) = (1 + ‖inf (vc A)‖) ^ (-k) := by rw [RankinSelbergTheory.wt, if_pos (p2 L hl)]
    show _ ≤ c ^ k * wt (L * M) k (vc A)
    rw [e1, e2]
    have c0 : 0 < c := by linarith
    have nb := norm_nonneg (inf (vc B))
    have na := norm_nonneg (inf (vc A))
    have t : 1 + ‖inf (vc A)‖ ≤ c * (1 + ‖inf (vc B)‖) := by nlinarith
    have h' := Real.rpow_le_rpow_of_nonpos (by positivity) t (neg_nonpos.2 k0)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg c0.le k, inv_mul_le_iff₀ (by positivity)] at h'
    exact h'
  · have e1 : wt L k (vc B) = 0 := by rw [RankinSelbergTheory.wt, if_neg hl]
    show _ ≤ c ^ k * wt (L * M) k (vc A)
    rw [e1]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (RankinSelbergTheory.wt_nonneg _ _ _)
theorem wt_mk_le {L : ℕ} {k : ℝ} (hk : 0 ≤ k) (A : Matrix (Fin j) (Fin j) (AdeleRingProduct K)) (r w : Fin j → AdeleRingProduct K) :
    wt L k (mk A r w : X (AdeleRingProduct K) j) ≤ wt L k (vc A) := by
  unfold RankinSelbergTheory.wt
  by_cases h : Lev L (mk A r w : X (AdeleRingProduct K) j)
  · have h' : Lev L (vc A) := fun p => h (.inl p)
    rw [if_pos h, if_pos h']
    have : ‖inf (vc A)‖ ≤ ‖inf (mk A r w : X (AdeleRingProduct K) j)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => norm_le_pi_norm (inf (mk A r w : X (AdeleRingProduct K) j)) (.inl p)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hk)
  · rw [if_neg h]; exact RankinSelbergTheory.wt_nonneg _ _ _
theorem jGi (z : G K j) : ((jG z)⁻¹).val = adelicMatrixHom₂ z⁻¹ := by rw [← _root_.map_inv]; rfl
theorem continuous_mk_of_continuous {Y : Type*} [TopologicalSpace Y] {g : Y → Matrix (Fin j) (Fin j) (AdeleRingProduct K)} {v w : Y → Fin j → AdeleRingProduct K}
    (hg : Continuous g) (hv : Continuous v) (hw : Continuous w) : Continuous fun y => (mk (g y) (v y) (w y) : X (AdeleRingProduct K) j) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨a, b⟩ | a | a
  · exact hg.matrix_elem a b
  · exact (continuous_apply a).comp hv
  · exact (continuous_apply a).comp hw
theorem continuous_act_of_continuous {Y : Type*} [TopologicalSpace Y] {g : Y → G K j} {p : Y → X (AdeleRingProduct K) j} (hg : Continuous g) (hp : Continuous p) :
    Continuous fun y => act (jG (g y)) (p y) := by
  have h1 : Continuous fun y => adelicMatrixHom₂ (g y) := LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp hg
  have h2 : Continuous fun y => adelicMatrixHom₂ (g y)⁻¹ := LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp hg.inv
  have h3 : Continuous fun y => mt (p y) := continuous_matrix fun a b => (continuous_apply (Sum.inl (a, b) : MatrixRowColumnIndex j)).comp hp
  have h4 : Continuous fun y => rw (p y) := continuous_pi fun a => (continuous_apply (Sum.inr (Sum.inl a) : MatrixRowColumnIndex j)).comp hp
  have h5 : Continuous fun y => cl (p y) := continuous_pi fun a => (continuous_apply (Sum.inr (Sum.inr a) : MatrixRowColumnIndex j)).comp hp
  have e : ∀ y, act (jG (g y)) (p y) = mk (adelicMatrixHom₂ (g y)⁻¹ * mt (p y) * adelicMatrixHom₂ (g y)) (rw (p y) ᵥ* adelicMatrixHom₂ (g y)) (adelicMatrixHom₂ (g y)⁻¹ *ᵥ cl (p y)) := fun y => by
    simp only [act, jGi]; rfl
  simp only [e]
  exact continuous_mk_of_continuous ((h2.matrix_mul h3).matrix_mul h1) (h4.matrix_vecMul h1) (h2.matrix_mulVec h5)
def ModelOrbitPoint (z : G K j) (c a : GL (Fin j) K) (n₁ n₂ : G K j) : X (AdeleRingProduct K) j :=
  act (jG z) (mk (jG (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * jG (iT (rationalToAdelicGL₄ K _ c))).val (eL _ j) (RankinSelbergTheory.rv (eL K j ᵥ* c.val)))
theorem Pt_eq (z : G K j) (c a : GL (Fin j) K) (n₁ n₂ : G K j) : ∃ r w, ModelOrbitPoint z c a n₁ n₂ =
    mk (adelicMatrixHom₂ (z⁻¹ * n₁⁻¹) * a.val.map (φK K) * adelicMatrixHom₂ (iT n₂ * iT (rationalToAdelicGL₄ K _ c) * z)) r w := by
  let q : X (AdeleRingProduct K) j := mk (jG (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * jG (iT (rationalToAdelicGL₄ K _ c))).val (eL _ j) (RankinSelbergTheory.rv (eL K j ᵥ* c.val))
  refine ⟨rw q ᵥ* (jG z).val, ((jG z)⁻¹).val *ᵥ cl q, ?_⟩
  show mk (((jG z)⁻¹).val * mt q * (jG z).val) _ _ = _
  congr 1
  have : ((jG z)⁻¹).val * mt q * (jG z).val =
      adelicMatrixHom₂ z⁻¹ * (adelicMatrixHom₂ (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * adelicMatrixHom₂ (iT (rationalToAdelicGL₄ K _ c))) * adelicMatrixHom₂ z := by
    rw [jGi]; rfl
  rw [this]
  simp only [_root_.map_mul, RankinSelbergTheory.adelicMatrix_rationalGL, Matrix.mul_assoc]
theorem summandPoint_continuous (c a : GL (Fin j) K) : Continuous fun y : G K j × G K j × G K j => ModelOrbitPoint y.1 c a y.2.1 y.2.2 := by
  refine continuous_act_of_continuous continuous_fst (continuous_mk_of_continuous ?_ continuous_const continuous_const)
  have : Continuous fun y : G K j × G K j × G K j => adelicMatrixHom₂ (y.2.1⁻¹ * rationalToAdelicGL₄ K _ a * iT y.2.2 * iT (rationalToAdelicGL₄ K _ c)) :=
    LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp (((continuous_fst.comp continuous_snd).inv.mul continuous_const).mul
      (RankinSelbergTheory.continuous_adelicInvTranspose.comp (continuous_snd.comp continuous_snd)) |>.mul continuous_const)
  refine this.congr fun y => ?_
  rw [_root_.map_mul]; rfl
theorem exists_summable_weight_majorant {L : ℕ} (hL : 0 < L) {k : ℝ} (hk : RankinSelbergTheory.nd K (Fin j × Fin j) < k) (c : GL (Fin j) K)
    {S : Set (G K j × G K j × G K j)} (hS : IsCompact S) : ∃ u : GL (Fin j) K → ℝ, Summable u ∧ (∀ a, 0 ≤ u a) ∧
      ∀ y ∈ S, ∀ a, wt L k (ModelOrbitPoint y.1 c a y.2.1 y.2.2) ≤ u a := by
  have c1 : Continuous fun y : G K j × G K j × G K j => y.1⁻¹ * y.2.1⁻¹ :=
    continuous_fst.inv.mul (continuous_fst.comp continuous_snd).inv
  have c2 : Continuous fun y : G K j × G K j × G K j => iT y.2.2 * iT (rationalToAdelicGL₄ K _ c) * y.1 :=
    ((RankinSelbergTheory.continuous_adelicInvTranspose.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst
  obtain ⟨u, hu, h⟩ := exists_summable_majorant_compact hL hk (hS.image c1) (hS.image c2)
  have k0 : 0 ≤ k := RankinSelbergTheory.zero_le_nd.trans hk.le
  have key : ∀ y ∈ S, ∀ a, wt L k (ModelOrbitPoint y.1 c a y.2.1 y.2.2) ≤ u a.val := fun y hy a => by
    obtain ⟨r, w, e⟩ := Pt_eq y.1 c a y.2.1 y.2.2
    rw [e]
    exact (wt_mk_le k0 _ _ _).trans (h _ ⟨y, hy, rfl⟩ _ ⟨y, hy, rfl⟩ _)
  by_cases hne : S.Nonempty
  · obtain ⟨y, hy⟩ := hne
    exact ⟨fun a => u a.val, hu.comp_injective Units.val_injective,
      fun a => (RankinSelbergTheory.wt_nonneg _ _ _).trans (key y hy a), key⟩
  · exact ⟨fun _ => 0, summable_zero, fun _ => le_rfl, fun y hy => (hne ⟨y, hy⟩).elim⟩
variable {Φ : X (AdeleRingProduct K) j → ℂ} {M : ℝ} {L : ℕ} {k : ℝ}
theorem exists_summable_norm_majorant (hb : ∀ p, ‖Φ p‖ ≤ M * wt L k p) (hL : 0 < L) (hk : RankinSelbergTheory.nd K (Fin j × Fin j) < k) (c : GL (Fin j) K)
    {S : Set (G K j × G K j × G K j)} (hS : IsCompact S) : ∃ u : GL (Fin j) K → ℝ, Summable u ∧
      ∀ y ∈ S, ∀ a, ‖Φ (ModelOrbitPoint y.1 c a y.2.1 y.2.2)‖ ≤ u a := by
  obtain ⟨u, hu, u0, h⟩ := exists_summable_weight_majorant hL hk c hS
  refine ⟨fun a => |M| * u a, hu.mul_left _, fun y hy a => (hb _).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_abs_self M) (RankinSelbergTheory.wt_nonneg _ _ _)).trans
    (mul_le_mul_of_nonneg_left (h y hy a) (abs_nonneg _))
theorem continuous_tsum_summandPoint (hc : Continuous Φ) (hb : ∀ p, ‖Φ p‖ ≤ M * wt L k p) (hL : 0 < L) (hk : RankinSelbergTheory.nd K (Fin j × Fin j) < k)
    (c : GL (Fin j) K) (b : GL (Fin j) K → ℂ) (b1 : ∀ a, ‖b a‖ ≤ 1) :
    Continuous fun y : G K j × G K j × G K j => ∑' a, b a * Φ (ModelOrbitPoint y.1 c a y.2.1 y.2.2) :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨S, hS, e⟩ := exists_compact_mem_nhds y
    obtain ⟨u, hu, h⟩ := exists_summable_norm_majorant hb hL hk c hS
    refine (continuousOn_tsum (fun a => (continuous_const.mul (hc.comp (summandPoint_continuous c a))).continuousOn) hu
      fun a y hy => ?_).continuousAt e
    show ‖b a * Φ (ModelOrbitPoint y.1 c a y.2.1 y.2.2)‖ ≤ u a
    rw [norm_mul]
    exact (mul_le_mul (b1 a) (h y hy a) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
end CyclicBaseChange.E.GeometricSideSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
instance gFC : FirstCountableTopology (G K j) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ AutomorphicRepresentationsGL.secondCountable_adelic_group
instance vFC : FirstCountableTopology (AdelicColumnRadical j K 1) :=
  (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal : Topology.IsInducing fun n : AdelicColumnRadical j K 1 => n.1.1).firstCountableTopology
def conjUnipotentCharacterProduct (n₁ n₂ : AdelicColumnRadical j K 1) : ℂ := conj (χK K (sA n₁.1)) * conj (χK K (sA n₂.1))
theorem conj_unipotentCharacter_continuous : Continuous fun n : AdelicColumnRadical j K 1 => conj (χK K (sA n.1)) :=
  Complex.continuous_conj.comp (psK.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val))
theorem norm_unipotentPairWeight_eq_one (n₁ n₂ : AdelicColumnRadical j K 1) : ‖conjUnipotentCharacterProduct n₁ n₂‖ = 1 := by
  simp [conjUnipotentCharacterProduct, psK.nrm]
def Gd (Φ : X (AdeleRingProduct K) j → ℂ) : Prop := Continuous Φ ∧ ∃ (M : ℝ) (L : ℕ) (k : ℝ), 0 < L ∧ RankinSelbergTheory.nd K (Fin j × Fin j) < k ∧
  ∀ p, ‖Φ p‖ ≤ M * wt L k p
theorem decay_of_isAdelicSchwartzBruhat (hS : SchwartzBruhatCalculus) {Φ : X (AdeleRingProduct K) j → ℂ} (h : IsAdelicSchwartzBruhat Φ) : Gd Φ := by
  obtain ⟨h1, -⟩ := hS
  have h2 := h1 K (MatrixRowColumnIndex j)
  obtain ⟨L, hL, hB⟩ := h2.1 Φ |>.1 h
  obtain ⟨M, hM⟩ := hB 0 (⌈RankinSelbergTheory.nd K (Fin j × Fin j)⌉₊ + 1)
  obtain ⟨c, b⟩ := h2.2.1 L 0 _ M Φ hL hM
  refine ⟨c, M, L, _, hL, ?_, b⟩
  push_cast
  exact (Nat.le_ceil _).trans_lt (by linarith)
variable {Φ Φ' : X (AdeleRingProduct K) j → ℂ} {b : GL (Fin j) K → ℂ}
def WeightedRationalSum (Φ : X (AdeleRingProduct K) j → ℂ) (b : GL (Fin j) K → ℂ) (z : G K j) (c : GL (Fin j) K) (n₁ n₂ : AdelicColumnRadical j K 1) : ℂ :=
  (∑' a, b a * Φ (ModelOrbitPoint z c a n₁.1.1 n₂.1.1)) * conjUnipotentCharacterProduct n₁ n₂
def UnipotentPairSumIntegral (Φ : X (AdeleRingProduct K) j → ℂ) (b : GL (Fin j) K → ℂ) (z : G K j) (c : GL (Fin j) K) : ℂ :=
  ∫ n₁ in ColumnRadicalFundamentalDomain j K 1, ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedRationalSum Φ b z c n₁ n₂ ∂νV j K 1 ∂νV j K 1
def UnipotentPairTermIntegral (Φ : X (AdeleRingProduct K) j → ℂ) (z : G K j) (c a : GL (Fin j) K) : ℂ :=
  ∫ n₁ in ColumnRadicalFundamentalDomain j K 1, ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, Φ (ModelOrbitPoint z c a n₁.1.1 n₂.1.1) * conjUnipotentCharacterProduct n₁ n₂ ∂νV j K 1 ∂νV j K 1
def bt (θ : K → ℂ) (c a : GL (Fin j) K) : ℂ := θ (a.val.det / c.val.det)
def bd (θ : K → ℂ) (d : K) (c a : GL (Fin j) K) : ℂ := if eL K j ⬝ᵥ a.val *ᵥ eL K j = d then θ (a.val.det / c.val.det) else 0
theorem sumTIntegrandAt_eq_unipotentPairSumIntegral (C : UnitaryIdeleCharacterPair K) (θ : K → ℂ) (Φ : X (AdeleRingProduct K) j → ℂ) (d : K) (z : G K j) (c : GL (Fin j) K) :
    TId C θ Φ d z c = C.mu z * rv1 C.χ₂ c.val.det * UnipotentPairSumIntegral Φ (bd θ d c) z c := rfl
theorem sumTIntegrand_eq_unipotentPairSumIntegral (C : UnitaryIdeleCharacterPair K) (θ : K → ℂ) (Φ : X (AdeleRingProduct K) j → ℂ) (z : G K j) (c : GL (Fin j) K) :
    SumTIntegrand C θ Φ z c = C.mu z * rv1 C.χ₂ c.val.det * UnipotentPairSumIntegral Φ (bt θ c) z c := rfl
theorem sumCoeff_norm_le_one {θ : K → ℂ} (h : ∀ t, ‖θ t‖ ≤ 1) (c a : GL (Fin j) K) : ‖bt θ c a‖ ≤ 1 := h _
theorem bd_le {θ : K → ℂ} (h : ∀ t, ‖θ t‖ ≤ 1) (d : K) (c a : GL (Fin j) K) : ‖bd θ d c a‖ ≤ 1 := by
  unfold bd; split_ifs
  · exact h _
  · simp
theorem unipotent_val_continuous : Continuous fun n : AdelicColumnRadical j K 1 => n.1.1 := continuous_subtype_val.comp continuous_subtype_val
theorem continuous_Fb (h : Gd Φ) (b1 : ∀ a, ‖b a‖ ≤ 1) (c : GL (Fin j) K) :
    Continuous fun y : G K j × AdelicColumnRadical j K 1 × AdelicColumnRadical j K 1 => WeightedRationalSum Φ b y.1 c y.2.1 y.2.2 := by
  obtain ⟨hc, M, L, k, hL, hk, hb⟩ := h
  have e := (continuous_tsum_summandPoint hc hb hL hk c b b1).comp (f := fun y : G K j × AdelicColumnRadical j K 1 × AdelicColumnRadical j K 1 => (y.1, y.2.1.1.1, y.2.2.1.1))
    (continuous_fst.prodMk ((unipotent_val_continuous.comp (continuous_fst.comp continuous_snd)).prodMk (unipotent_val_continuous.comp (continuous_snd.comp continuous_snd))))
  exact e.mul ((conj_unipotentCharacter_continuous.comp (continuous_fst.comp continuous_snd)).mul (conj_unipotentCharacter_continuous.comp (continuous_snd.comp continuous_snd)))
theorem continuous_innerIntegral (h : Gd Φ) (b1 : ∀ a, ‖b a‖ ≤ 1) (c : GL (Fin j) K) :
    Continuous fun p : G K j × AdelicColumnRadical j K 1 => ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedRationalSum Φ b p.1 c p.2 n₂ ∂νV j K 1 :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV 1) (f := fun (p : G K j × AdelicColumnRadical j K 1) n₂ => WeightedRationalSum Φ b p.1 c p.2 n₂)
    ((continuous_Fb h b1 c).comp (f := fun y : (G K j × AdelicColumnRadical j K 1) × AdelicColumnRadical j K 1 => (y.1.1, y.1.2, y.2))
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
theorem continuous_Ib (h : Gd Φ) (b1 : ∀ a, ‖b a‖ ≤ 1) (c : GL (Fin j) K) : Continuous fun z => UnipotentPairSumIntegral Φ b z c :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV 1) (f := fun (z : G K j) n₁ => ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedRationalSum Φ b z c n₁ n₂ ∂νV j K 1) (continuous_innerIntegral h b1 c)
theorem two_sum {A : Type} [Countable A] (f : A → AdelicColumnRadical j K 1 → AdelicColumnRadical j K 1 → ℂ)
    (hf : ∀ a, Continuous fun p : AdelicColumnRadical j K 1 × AdelicColumnRadical j K 1 => f a p.1 p.2) {K0 : Set (AdelicColumnRadical j K 1)}
    (h0 : ∀ᵐ x ∂(νV j K 1).restrict (ColumnRadicalFundamentalDomain j K 1), x ∈ K0) {u : A → ℝ} (hu : Summable u)
    (hb : ∀ a, ∀ x ∈ K0, ∀ y ∈ K0, ‖f a x y‖ ≤ u a) :
    HasSum (fun a => ∫ x in ColumnRadicalFundamentalDomain j K 1, ∫ y in ColumnRadicalFundamentalDomain j K 1, f a x y ∂νV j K 1 ∂νV j K 1)
      (∫ x in ColumnRadicalFundamentalDomain j K 1, ∫ y in ColumnRadicalFundamentalDomain j K 1, ∑' a, f a x y ∂νV j K 1 ∂νV j K 1) := by
  have := (qV (F := K) (n := j) 1).prob
  have cy : ∀ a x, Continuous fun y => f a x y := fun a x => (hf a).comp (continuous_const.prodMk continuous_id)
  refine hasSum_integral_of_dominated_convergence (fun a _ => u a) ?_ ?_ (ae_of_all _ fun _ => hu) (integrable_const _) ?_
  · exact fun a => (ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV 1) (f := fun x y => f a x y) (hf a)).aestronglyMeasurable
  · refine fun a => h0.mono fun x hx => ?_
    have := norm_integral_le_of_norm_le_const (μ := (νV j K 1).restrict (ColumnRadicalFundamentalDomain j K 1)) (h0.mono fun y hy => hb a x hx y hy)
    simpa using this
  · refine h0.mono fun x hx => hasSum_integral_of_dominated_convergence (fun a _ => u a)
      (fun a => (cy a x).aestronglyMeasurable) (fun a => h0.mono fun y hy => hb a x hx y hy)
      (ae_of_all _ fun _ => hu) (integrable_const _)
      (h0.mono fun y hy => (Summable.of_norm_bounded hu fun a => hb a x hx y hy).hasSum)
instance mCt : Countable (Matrix (Fin j) (Fin j) K) := inferInstanceAs (Countable (Fin j → Fin j → K))
instance countable_generalLinearGroup₂ : Countable (GL (Fin j) K) := Units.val_injective.countable
theorem K0_ex : ∃ K0 : Set (AdelicColumnRadical j K 1), IsCompact K0 ∧ ∀ᵐ x ∂(νV j K 1).restrict (ColumnRadicalFundamentalDomain j K 1), x ∈ K0 := by
  obtain ⟨K0, hK, hE⟩ := (qV (F := K) (n := j) 1).2.2.2
  exact ⟨K0, hK, (ae_restrict_mem₀ (qV 1).2.1.nullMeasurableSet).mono fun x hx => hE hx⟩
theorem hasSum_unipotentPairSumIntegral (h : Gd Φ) (b1 : ∀ a, ‖b a‖ ≤ 1) (z : G K j) (c : GL (Fin j) K) :
    HasSum (fun a => b a * UnipotentPairTermIntegral Φ z c a) (UnipotentPairSumIntegral Φ b z c) := by
  obtain ⟨hc, M, L, k, hL, hk, hb⟩ := id h
  obtain ⟨K0, hK, h0⟩ := K0_ex (K := K) (j := j)
  have hi := hK.image (unipotent_val_continuous (K := K) (j := j))
  obtain ⟨u, hu, hm⟩ := exists_summable_norm_majorant hb hL hk c ((isCompact_singleton (x := z)).prod (hi.prod hi))
  have := two_sum (fun a (x y : AdelicColumnRadical j K 1) => b a * (Φ (ModelOrbitPoint z c a x.1.1 y.1.1) * conjUnipotentCharacterProduct x y)) (fun a => ?_) h0 hu fun a x hx y hy => ?_
  · convert this using 1
    · funext a
      simp only [UnipotentPairTermIntegral, integral_const_mul]
    · simp only [UnipotentPairSumIntegral, WeightedRationalSum, ← mul_assoc, tsum_mul_right]
  · have e1 := (hc.comp (summandPoint_continuous c a)).comp (f := fun p : AdelicColumnRadical j K 1 × AdelicColumnRadical j K 1 => (z, p.1.1.1, p.2.1.1))
      (continuous_const.prodMk ((unipotent_val_continuous.comp continuous_fst).prodMk (unipotent_val_continuous.comp continuous_snd)))
    exact continuous_const.mul (e1.mul ((conj_unipotentCharacter_continuous.comp continuous_fst).mul (conj_unipotentCharacter_continuous.comp continuous_snd)))
  · rw [norm_mul, norm_mul, norm_unipotentPairWeight_eq_one, mul_one]
    exact (mul_le_mul (b1 a) (hm (z, x.1.1, y.1.1) ⟨rfl, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ a) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
theorem hasSum_d (h : Gd Φ) {θ : K → ℂ} (hθ : ∀ t, ‖θ t‖ ≤ 1) (z : G K j) (c : GL (Fin j) K) :
    HasSum (fun d => UnipotentPairSumIntegral Φ (bd θ d c) z c) (UnipotentPairSumIntegral Φ (bt θ c) z c) := by
  have hs := (hasSum_unipotentPairSumIntegral h (sumCoeff_norm_le_one hθ c) z c).tsum_fiberwise fun a : GL (Fin j) K => eL K j ⬝ᵥ a.val *ᵥ eL K j
  have e : (fun d => UnipotentPairSumIntegral Φ (bd θ d c) z c) = fun d => ∑' x : ((fun a : GL (Fin j) K => eL K j ⬝ᵥ a.val *ᵥ eL K j) ⁻¹' {d}),
      bt θ c x.1 * UnipotentPairTermIntegral Φ z c x.1 := funext fun d => by
    rw [tsum_subtype ((fun a : GL (Fin j) K => eL K j ⬝ᵥ a.val *ᵥ eL K j) ⁻¹' {d}) (fun a => bt θ c a * UnipotentPairTermIntegral Φ z c a),
      ← (hasSum_unipotentPairSumIntegral h (bd_le hθ d c) z c).tsum_eq]
    refine tsum_congr fun a => ?_
    by_cases e : eL K j ⬝ᵥ a.val *ᵥ eL K j = d
    · rw [Set.indicator_of_mem (by exact e)]; simp [bd, bt, e]
    · rw [Set.indicator_of_notMem (by exact e)]; simp [bd, e]
  rw [e]; exact hs
theorem sm (h : Gd Φ) (b1 : ∀ a, ‖b a‖ ≤ 1) (z : G K j) (c : GL (Fin j) K) (x y : G K j) :
    Summable fun a => b a * Φ (ModelOrbitPoint z c a x y) := by
  obtain ⟨hc, M, L, k, hL, hk, hb⟩ := h
  obtain ⟨u, hu, hm⟩ := exists_summable_norm_majorant hb hL hk c (isCompact_singleton (x := (z, x, y)))
  refine Summable.of_norm_bounded hu fun a => ?_
  rw [norm_mul]
  exact (mul_le_mul (b1 a) (hm _ rfl a) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
theorem Ib_smul_add (h : Gd Φ) (h' : Gd Φ') (b1 : ∀ a, ‖b a‖ ≤ 1) (t : ℂ) (z : G K j) (c : GL (Fin j) K) :
    UnipotentPairSumIntegral (t • Φ + Φ') b z c = t * UnipotentPairSumIntegral Φ b z c + UnipotentPairSumIntegral Φ' b z c := by
  have pt : ∀ n₁ n₂, WeightedRationalSum (t • Φ + Φ') b z c n₁ n₂ = t * WeightedRationalSum Φ b z c n₁ n₂ + WeightedRationalSum Φ' b z c n₁ n₂ := fun n₁ n₂ => by
    simp only [WeightedRationalSum]
    have : ∀ a, b a * (t • Φ + Φ') (ModelOrbitPoint z c a n₁.1.1 n₂.1.1) =
        t * (b a * Φ (ModelOrbitPoint z c a n₁.1.1 n₂.1.1)) + b a * Φ' (ModelOrbitPoint z c a n₁.1.1 n₂.1.1) := fun a => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this]
    rw [((sm h b1 z c _ _).mul_left t).tsum_add (sm h' b1 z c _ _), tsum_mul_left]
    ring
  have cin : ∀ {Ψ : X (AdeleRingProduct K) j → ℂ}, Gd Ψ → ∀ n₁, Continuous fun n₂ => WeightedRationalSum Ψ b z c n₁ n₂ := fun hΨ n₁ =>
    (continuous_Fb hΨ b1 c).comp (f := fun n₂ : AdelicColumnRadical j K 1 => (z, n₁, n₂)) (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have cout : ∀ {Ψ : X (AdeleRingProduct K) j → ℂ}, Gd Ψ → Continuous fun n₁ => ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedRationalSum Ψ b z c n₁ n₂ ∂νV j K 1 := fun hΨ =>
    (continuous_innerIntegral hΨ b1 c).comp (f := fun n₁ : AdelicColumnRadical j K 1 => (z, n₁)) (continuous_const.prodMk continuous_id)
  have i1 : ∀ n₁, ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedRationalSum (t • Φ + Φ') b z c n₁ n₂ ∂νV j K 1 =
      t * ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedRationalSum Φ b z c n₁ n₂ ∂νV j K 1 + ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedRationalSum Φ' b z c n₁ n₂ ∂νV j K 1 := fun n₁ => by
    simp only [pt]
    rw [integral_add (((qV 1).integrableOn (cin h n₁)).const_mul t) ((qV 1).integrableOn (cin h' n₁)), integral_const_mul]
  simp only [UnipotentPairSumIntegral, i1]
  rw [integral_add (((qV 1).integrableOn (cout h)).const_mul t) ((qV 1).integrableOn (cout h')), integral_const_mul]
end CyclicBaseChange.E.GeometricSideSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA psK rG jH jH_rG_eq_map mem_adelicColumnRadical mem_ΓL)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em rationalInverseTranspose)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
theorem eL_vecMul_of_uniT {A : Type} [CommRing A] {u : GL (Fin j) A} (h : SymplecticTransfer.UniT u) : eL A j ᵥ* u.val = eL A j := by
  funext k
  have : (eL A j ᵥ* u.val) k = (eL A j ᵥ* (1 : Matrix (Fin j) (Fin j) A)) k := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases e : i.val + 1 = j
    · rw [h i k (Fin.le_def.2 (by omega))]
    · simp [eL, e]
  rw [this, vecMul_one]
theorem act_comp {A : Type} [CommRing A] (x y : GL (Fin j) A) (p : X A j) : act y (act x p) = act (x * y) p := by
  have e1 : ∀ g v w, mt (mk g v w : X A j) = g := fun _ _ _ => rfl
  have e2 : ∀ g v w, rw (mk g v w : X A j) = v := fun _ _ _ => rfl
  have e3 : ∀ g v w, cl (mk g v w : X A j) = w := fun _ _ _ => rfl
  simp only [act, e1, e2, e3, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, vecMul_vecMul, mulVec_mulVec]
variable {θ : K → ℂ} {d : K} {c a n δ : GL (Fin j) K}
theorem bd_left (h : SymplecticTransfer.UniT δ) (a : GL (Fin j) K) : bd θ d c (δ * a) = bd θ d c a := by
  unfold bd
  have e1 : eL K j ⬝ᵥ (δ * a).val *ᵥ eL K j = eL K j ⬝ᵥ a.val *ᵥ eL K j := by
    rw [Units.val_mul, ← mulVec_mulVec, dotProduct_mulVec, eL_vecMul_of_uniT h]
  have e2 : (δ * a).val.det = a.val.det := by rw [Units.val_mul, det_mul, h.det, one_mul]
  rw [e1, e2]
theorem bd_right (h : SymplecticTransfer.UniT δ) (a : GL (Fin j) K) : bd θ d c (a * (rationalInverseTranspose δ)⁻¹) = bd θ d c a := by
  unfold bd
  have e0 : ((rationalInverseTranspose δ)⁻¹).val = δ.valᵀ := rfl
  have e1 : eL K j ⬝ᵥ (a * (rationalInverseTranspose δ)⁻¹).val *ᵥ eL K j = eL K j ⬝ᵥ a.val *ᵥ eL K j := by
    rw [Units.val_mul, e0, ← mulVec_mulVec, mulVec_transpose, eL_vecMul_of_uniT h]
  have e2 : (a * (rationalInverseTranspose δ)⁻¹).val.det = a.val.det := by rw [Units.val_mul, e0, det_mul, det_transpose, h.det, mul_one]
  rw [e1, e2]
theorem Pt_l (z : G K j) (c a δ : GL (Fin j) K) (n₁ n₂ : G K j) :
    ModelOrbitPoint z c a (rationalToAdelicGL₄ K _ δ * n₁) n₂ = ModelOrbitPoint z c (δ⁻¹ * a) n₁ n₂ := by
  have : (rationalToAdelicGL₄ K _ δ * n₁)⁻¹ * rationalToAdelicGL₄ K _ a = n₁⁻¹ * rationalToAdelicGL₄ K _ (δ⁻¹ * a) := by
    rw [_root_.map_mul, _root_.map_inv, _root_.mul_inv_rev, mul_assoc]
  unfold ModelOrbitPoint; rw [this]
theorem Pt_r (z : G K j) (c a δ : GL (Fin j) K) (n₁ n₂ : G K j) :
    ModelOrbitPoint z c a n₁ (rationalToAdelicGL₄ K _ δ * n₂) = ModelOrbitPoint z c (a * rationalInverseTranspose δ) n₁ n₂ := by
  have : n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT (rationalToAdelicGL₄ K _ δ * n₂) = n₁⁻¹ * rationalToAdelicGL₄ K _ (a * rationalInverseTranspose δ) * iT n₂ := by
    rw [RankinSelbergTheory.adelicInvTranspose_mul, RankinSelbergTheory.iT_ratG, _root_.map_mul]; simp only [mul_assoc]
  unfold ModelOrbitPoint; rw [this]
variable {Φ : X (AdeleRingProduct K) j → ℂ} {b : GL (Fin j) K → ℂ}
theorem sum_l (hb : ∀ a, b (δ * a) = b a) (z : G K j) (c : GL (Fin j) K) (n₁ n₂ : G K j) :
    ∑' a, b a * Φ (ModelOrbitPoint z c a (rationalToAdelicGL₄ K _ δ * n₁) n₂) = ∑' a, b a * Φ (ModelOrbitPoint z c a n₁ n₂) := by
  rw [← (Equiv.mulLeft δ⁻¹).tsum_eq fun a => b a * Φ (ModelOrbitPoint z c a n₁ n₂)]
  refine tsum_congr fun a => ?_
  have := hb (δ⁻¹ * a)
  rw [mul_inv_cancel_left] at this
  rw [Pt_l, this]; rfl
theorem sum_r (hb : ∀ a, b (a * (rationalInverseTranspose δ)⁻¹) = b a) (z : G K j) (c : GL (Fin j) K) (n₁ n₂ : G K j) :
    ∑' a, b a * Φ (ModelOrbitPoint z c a n₁ (rationalToAdelicGL₄ K _ δ * n₂)) = ∑' a, b a * Φ (ModelOrbitPoint z c a n₁ n₂) := by
  rw [← (Equiv.mulRight (rationalInverseTranspose δ)).tsum_eq fun a => b a * Φ (ModelOrbitPoint z c a n₁ n₂)]
  refine tsum_congr fun a => ?_
  have := hb (a * rationalInverseTranspose δ)
  rw [mul_inv_cancel_right] at this
  rw [Pt_r, this]; rfl
theorem rat_uni {δ : GL (Fin j) K} (h : rG δ ∈ AdelicColumnRadical j K 1) : SymplecticTransfer.UniT δ := fun a b e => by
  have := LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent (mem_adelicColumnRadical.1 h) a b e
  rw [jH_rG_eq_map] at this
  refine (φK K).injective (this.trans ?_)
  by_cases e' : a = b <;> simp [Matrix.one_apply, e']
def nh (n : GL (Fin j) K) (h : SymplecticTransfer.UniT n) : AdelicColumnRadical j K 1 := ⟨rG n, mem_adelicColumnRadical.2 (by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_rG_eq_map]
  intro i k hik
  have e : k ≤ i := by
    rcases hik with e | e
    · exact e
    · exact Fin.le_def.2 (by omega)
  show φK K (n.val i k) = _
  rw [h i k e]
  by_cases e' : i = k
  · simp [Matrix.one_apply, e']
  · simp [Matrix.one_apply, e', Ne.symm e'])⟩
theorem rationalUnipotent_val (n : GL (Fin j) K) (h : SymplecticTransfer.UniT n) : (nh n h).1.1 = rationalToAdelicGL₄ K _ n := rfl
theorem chi_rat (δ : GL (Fin j) K) : χK K (sA (rG δ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K j)) = 1 := by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_rat]; exact psK.rat _
theorem chi_l {γ : AdelicColumnRadical j K 1} {δ : GL (Fin j) K} (e : rG δ = γ.1) (u : AdelicColumnRadical j K 1) :
    χK K (sA (γ * u).1) = χK K (sA u.1) := by
  show χK K (sA (γ.1 * u.1)) = _
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul γ.2 u.2, AddChar.map_add_eq_mul, ← e, chi_rat, one_mul]
theorem chi_r {γ : AdelicColumnRadical j K 1} {δ : GL (Fin j) K} (e : rG δ = γ.1) (u : AdelicColumnRadical j K 1) :
    χK K (sA (u * γ).1) = χK K (sA u.1) := by
  show χK K (sA (u.1 * γ.1)) = _
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul u.2 γ.2, AddChar.map_add_eq_mul, ← e, chi_rat, mul_one]
theorem unipotent_val_mul (γ n : AdelicColumnRadical j K 1) : (γ * n).1.1 = γ.1.1 * n.1.1 := rfl
theorem rationalPoint_val (δ : GL (Fin j) K) : (rG δ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K j).1 = rationalToAdelicGL₄ K _ δ := rfl
theorem of_Γ {γ : AdelicColumnRadical j K 1} (hγ : γ.1 ∈ AutomorphicRepresentationsGL.Γ1 K (Fin j)) : ∃ δ : GL (Fin j) K, rG δ = γ.1 ∧ SymplecticTransfer.UniT δ ∧ γ.1.1 = rationalToAdelicGL₄ K _ δ := by
  obtain ⟨δ, e⟩ := mem_ΓL.1 hγ
  refine ⟨δ, e, rat_uni (by rw [e]; exact γ.2), ?_⟩
  rw [← e, rationalPoint_val]
theorem Fb_mul_left_invariant (z : G K j) (c : GL (Fin j) K) (hb : ∀ δ : GL (Fin j) K, SymplecticTransfer.UniT δ → ∀ a, b (δ * a) = b a) (γ : AdelicColumnRadical j K 1)
    (hγ : γ.1 ∈ AutomorphicRepresentationsGL.Γ1 K (Fin j)) (n₁ n₂ : AdelicColumnRadical j K 1) : WeightedRationalSum Φ b z c (γ * n₁) n₂ = WeightedRationalSum Φ b z c n₁ n₂ := by
  obtain ⟨δ, e, u, e'⟩ := of_Γ hγ
  have w : conjUnipotentCharacterProduct (γ * n₁) n₂ = conjUnipotentCharacterProduct n₁ n₂ := by unfold conjUnipotentCharacterProduct; rw [chi_l e]
  unfold WeightedRationalSum
  rw [w, unipotent_val_mul, e', sum_l (hb δ u)]
theorem Fb_mul_right_invariant (z : G K j) (c : GL (Fin j) K) (hb : ∀ δ : GL (Fin j) K, SymplecticTransfer.UniT δ → ∀ a, b (a * (rationalInverseTranspose δ)⁻¹) = b a) (γ : AdelicColumnRadical j K 1)
    (hγ : γ.1 ∈ AutomorphicRepresentationsGL.Γ1 K (Fin j)) (n₁ n₂ : AdelicColumnRadical j K 1) : WeightedRationalSum Φ b z c n₁ (γ * n₂) = WeightedRationalSum Φ b z c n₁ n₂ := by
  obtain ⟨δ, e, u, e'⟩ := of_Γ hγ
  have w : conjUnipotentCharacterProduct n₁ (γ * n₂) = conjUnipotentCharacterProduct n₁ n₂ := by unfold conjUnipotentCharacterProduct; rw [chi_l e]
  unfold WeightedRationalSum
  rw [w, unipotent_val_mul, e', sum_r (hb δ u)]
theorem Pt_T1 (h : SymplecticTransfer.UniT n) (z : G K j) (c a : GL (Fin j) K) (n₁ n₂ : G K j) :
    ModelOrbitPoint z (n * c) a n₁ n₂ = ModelOrbitPoint z c a n₁ (n₂ * rationalToAdelicGL₄ K _ n) := by
  have m : jG (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * jG (iT (rationalToAdelicGL₄ K _ (n * c))) =
      jG (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT (n₂ * rationalToAdelicGL₄ K _ n)) * jG (iT (rationalToAdelicGL₄ K _ c)) := by
    simp only [_root_.map_mul, RankinSelbergTheory.adelicInvTranspose_mul, mul_assoc]
  have v : eL K j ᵥ* (n * c).val = eL K j ᵥ* c.val := by rw [Units.val_mul, ← vecMul_vecMul, eL_vecMul_of_uniT h]
  unfold ModelOrbitPoint; rw [m, v]
def nT (n : GL (Fin j) K) : GL (Fin j) K := ⟨n.valᵀ, (n⁻¹).valᵀ, by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one], by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]⟩
theorem inverseTranspose_rationalTranspose_eq_inv (n : GL (Fin j) K) : iT (rationalToAdelicGL₄ K _ (nT n)) = (rationalToAdelicGL₄ K _ n)⁻¹ := by
  rw [RankinSelbergTheory.iT_ratG, ← _root_.map_inv]
  congr 1
theorem uni_map (h : SymplecticTransfer.UniT n) : SymplecticTransfer.UniT (jG (rationalToAdelicGL₄ K _ n)) := fun a b e => by
  show φK K (n.val a b) = _
  rw [h a b e]
  by_cases e' : a = b <;> simp [Matrix.one_apply, e']
theorem Pt_T2 (h : SymplecticTransfer.UniT n) (z : G K j) (c a : GL (Fin j) K) (n₁ n₂ : G K j) :
    ModelOrbitPoint (rationalToAdelicGL₄ K _ n * z) (c * nT n) a n₁ n₂ = ModelOrbitPoint z c a (n₁ * rationalToAdelicGL₄ K _ n) n₂ := by
  have key : act (jG (rationalToAdelicGL₄ K _ n)) (mk (jG (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * jG (iT (rationalToAdelicGL₄ K _ (c * nT n)))).val (eL _ j)
      (RankinSelbergTheory.rv (eL K j ᵥ* (c * nT n).val)) : X (AdeleRingProduct K) j) =
      mk (jG ((n₁ * rationalToAdelicGL₄ K _ n)⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * jG (iT (rationalToAdelicGL₄ K _ c))).val (eL _ j) (RankinSelbergTheory.rv (eL K j ᵥ* c.val)) := by
    show mk (((jG (rationalToAdelicGL₄ K _ n))⁻¹).val * (jG (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * jG (iT (rationalToAdelicGL₄ K _ (c * nT n)))).val * (jG (rationalToAdelicGL₄ K _ n)).val)
      (eL _ j ᵥ* (jG (rationalToAdelicGL₄ K _ n)).val) (((jG (rationalToAdelicGL₄ K _ n))⁻¹).val *ᵥ RankinSelbergTheory.rv (eL K j ᵥ* (c * nT n).val)) = _
    have m : ((jG (rationalToAdelicGL₄ K _ n))⁻¹).val * (jG (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * jG (iT (rationalToAdelicGL₄ K _ (c * nT n)))).val * (jG (rationalToAdelicGL₄ K _ n)).val =
        (jG ((n₁ * rationalToAdelicGL₄ K _ n)⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * jG (iT (rationalToAdelicGL₄ K _ c))).val := by
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      rw [_root_.map_mul (rationalToAdelicGL₄ K _) c, RankinSelbergTheory.adelicInvTranspose_mul, inverseTranspose_rationalTranspose_eq_inv, ← _root_.map_inv, ← _root_.map_mul jG, ← _root_.map_mul jG, ← _root_.map_mul jG, ← _root_.map_mul jG]
      congr 1
      simp only [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have r : eL (AdeleRingProduct K) j ᵥ* (jG (rationalToAdelicGL₄ K _ n)).val = eL _ j := eL_vecMul_of_uniT (uni_map h)
    have w : ((jG (rationalToAdelicGL₄ K _ n))⁻¹).val *ᵥ RankinSelbergTheory.rv (eL K j ᵥ* (c * nT n).val) = RankinSelbergTheory.rv (eL K j ᵥ* c.val) := by
      have e0 : ((jG (rationalToAdelicGL₄ K _ n))⁻¹).val = (n⁻¹).val.map (φK K) := by rw [jGi, ← _root_.map_inv, RankinSelbergTheory.adelicMatrix_rationalGL]
      have e1 : (n⁻¹).val *ᵥ (eL K j ᵥ* (c * nT n).val) = eL K j ᵥ* c.val := by
        have : (nT n).val = n.valᵀ := rfl
        rw [Units.val_mul, this, ← vecMul_vecMul, vecMul_transpose, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_mulVec]
      funext i
      rw [e0]
      show ((n⁻¹).val.map (φK K) *ᵥ (φK K ∘ (eL K j ᵥ* (c * nT n).val))) i = φK K ((eL K j ᵥ* c.val) i)
      rw [← RingHom.map_mulVec, e1]
    rw [m, r, w]
  unfold ModelOrbitPoint
  rw [_root_.map_mul jG, ← act_comp, key]
theorem Fb_uniT_mul_eq (h : SymplecticTransfer.UniT n) (z : G K j) (c : GL (Fin j) K) (n₁ n₂ : AdelicColumnRadical j K 1) :
    WeightedRationalSum Φ b z (n * c) n₁ n₂ = WeightedRationalSum Φ b z c n₁ (n₂ * nh n h) := by
  have w : conjUnipotentCharacterProduct n₁ (n₂ * nh n h) = conjUnipotentCharacterProduct n₁ n₂ := by unfold conjUnipotentCharacterProduct; rw [chi_r (δ := n) rfl]
  unfold WeightedRationalSum
  rw [w, unipotent_val_mul, rationalUnipotent_val]
  simp only [Pt_T1 h]
theorem Fb_ratG_mul_mul_nT (h : SymplecticTransfer.UniT n) (z : G K j) (c : GL (Fin j) K) (n₁ n₂ : AdelicColumnRadical j K 1) :
    WeightedRationalSum Φ b (rationalToAdelicGL₄ K _ n * z) (c * nT n) n₁ n₂ = WeightedRationalSum Φ b z c (n₁ * nh n h) n₂ := by
  have w : conjUnipotentCharacterProduct (n₁ * nh n h) n₂ = conjUnipotentCharacterProduct n₁ n₂ := by unfold conjUnipotentCharacterProduct; rw [chi_r (δ := n) rfl]
  unfold WeightedRationalSum
  rw [w, unipotent_val_mul, rationalUnipotent_val]
  simp only [Pt_T2 h]
theorem bd_T1 (h : SymplecticTransfer.UniT n) : bd θ d (n * c) = bd θ d c := funext fun a => by
  have e : (n * c).val.det = c.val.det := by rw [Units.val_mul, det_mul, h.det, one_mul]
  simp only [bd, e]
theorem det_T2 (h : SymplecticTransfer.UniT n) : (c * nT n).val.det = c.val.det := by
  have : (nT n).val = n.valᵀ := rfl
  rw [Units.val_mul, this, det_mul, det_transpose, h.det, mul_one]
theorem bd_T2 (h : SymplecticTransfer.UniT n) : bd θ d (c * nT n) = bd θ d c := funext fun a => by
  simp only [bd, det_T2 h]
theorem Ib_bd_uniT_mul (h : SymplecticTransfer.UniT n) (z : G K j) (c : GL (Fin j) K) : UnipotentPairSumIntegral Φ (bd θ d (n * c)) z (n * c) = UnipotentPairSumIntegral Φ (bd θ d c) z c := by
  rw [bd_T1 h]
  unfold UnipotentPairSumIntegral
  refine integral_congr_ae (.of_forall fun n₁ => ?_)
  simp only [Fb_uniT_mul_eq h]
  exact (qV 1).integral_mul_right (f := fun n₂ => WeightedRationalSum Φ (bd θ d c) z c n₁ n₂)
    (fun γ hγ u => Fb_mul_right_invariant z c (fun δ hδ a => bd_right hδ a) γ hγ n₁ u) (nh n h)
theorem Ib_bd_mul_nT (h : SymplecticTransfer.UniT n) (z : G K j) (c : GL (Fin j) K) :
    UnipotentPairSumIntegral Φ (bd θ d (c * nT n)) (rationalToAdelicGL₄ K _ n * z) (c * nT n) = UnipotentPairSumIntegral Φ (bd θ d c) z c := by
  rw [bd_T2 h]
  unfold UnipotentPairSumIntegral
  simp only [Fb_ratG_mul_mul_nT h]
  exact (qV 1).integral_mul_right (f := fun n₁ => ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedRationalSum Φ (bd θ d c) z c n₁ n₂ ∂νV j K 1)
    (fun γ hγ u => integral_congr_ae (.of_forall fun n₂ => Fb_mul_left_invariant z c (fun δ hδ a => bd_left hδ a) γ hγ u n₂)) (nh n h)
theorem characterPair_mu_continuous (C : UnitaryIdeleCharacterPair K) : Continuous (C.mu : G K j → ℂ) :=
  (Units.continuous_val.comp (C.c₁.comp AutomorphicRepresentationsGL.continuous_adelicDet)).div (Units.continuous_val.comp (C.c₂.comp AutomorphicRepresentationsGL.continuous_adelicDet))
    fun x => Units.ne_zero _
theorem mu_mul (C : UnitaryIdeleCharacterPair K) (x y : G K j) : C.mu (x * y) = C.mu x * C.mu y := by
  simp only [UnitaryIdeleCharacterPair.mu, AutomorphicRepresentationsGL.adelicDet_mul, _root_.map_mul, Units.val_mul]
  have := (C.χ₂ (adelicDet x)).ne_zero
  have := (C.χ₂ (adelicDet y)).ne_zero
  field_simp
theorem mu_uni (C : UnitaryIdeleCharacterPair K) (h : SymplecticTransfer.UniT n) (z : G K j) : C.mu (rationalToAdelicGL₄ K _ n * z) = C.mu z := by
  have e : GeneralLinearGroup.det n = 1 := Units.ext h.det
  simp only [UnitaryIdeleCharacterPair.mu, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.adelicDet_rational, e, _root_.map_one, one_mul]
end CyclicBaseChange.E.GeometricSideSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em rationalInverseTranspose)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v w : Pl K}
theorem act_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : GL (Fin j) A) (p : X A j) :
    (fun i => f (act u p i)) = act (GeneralLinearGroup.map f u) (fun i => f (p i)) := by
  have h1 : (GeneralLinearGroup.map f u).val = u.val.map f := rfl
  have h2 : ((GeneralLinearGroup.map f u)⁻¹).val = (u⁻¹).val.map f := by rw [← _root_.map_inv]; rfl
  funext i
  rcases i with ⟨a, b⟩ | a | a
  · show f (((u⁻¹).val * mt p * u.val) a b) = (((GeneralLinearGroup.map f u)⁻¹).val * mt (fun i => f (p i)) * (GeneralLinearGroup.map f u).val) a b
    have e : mt (fun i => f (p i)) = (mt p).map f := rfl
    rw [h1, h2, e, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  · show f ((rw p ᵥ* u.val) a) = (rw (fun i => f (p i)) ᵥ* (GeneralLinearGroup.map f u).val) a
    rw [h1]; exact RingHom.map_vecMul f _ _ a
  · show f (((u⁻¹).val *ᵥ cl p) a) = (((GeneralLinearGroup.map f u)⁻¹).val *ᵥ cl (fun i => f (p i))) a
    rw [h2]; exact RingHom.map_mulVec f _ _ a
theorem act_one' {A : Type} [CommRing A] (p : X A j) : act 1 p = p := by
  funext i; rcases i with ⟨a, b⟩ | a | a <;> simp [act, mk, mt, rw, cl]
def AdeleComponent (w : Pl K) : AdeleRingProduct K →+* Fv K w := (ev w).comp (RingHom.snd _ _)
theorem map_adeleComponent_toAdelicGL (w : Pl K) (X : G K j) : GeneralLinearGroup.map (AdeleComponent w) (jG X) = cp w X.2 :=
  Units.ext (Matrix.ext fun a b => rfl)
theorem localComponent_act_localEmbedding_self (x : GLv (Fin j) v) (p : X (AdeleRingProduct K) j) : cv v (act (jG (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x)) p) = act x (cv v p) := by
  have := act_map (AdeleComponent v) (jG (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x)) p
  rw [map_adeleComponent_toAdelicGL, AutomorphicRepresentationsGL.Loc.cp_jF_snd] at this
  exact this
theorem localComponent_act_localEmbedding_of_ne (h : w ≠ v) (x : GLv (Fin j) v) (p : X (AdeleRingProduct K) j) : cv w (act (jG (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x)) p) = cv w p := by
  have := act_map (AdeleComponent w) (jG (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x)) p
  rw [map_adeleComponent_toAdelicGL, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h, act_one'] at this
  exact this
theorem inf_act (x : GLv (Fin j) v) (p : X (AdeleRingProduct K) j) : inf (act (jG (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x)) p) = inf p := by
  have e : GeneralLinearGroup.map (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (jG (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x)) = 1 := Units.ext (Matrix.ext fun a b => by
    show ((fun w => ((AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x).1.1 w).val a b, fun w => ((AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x).1.2 w).val a b) : ArchimedeanCompletionProduct K) = (1 : Matrix (Fin j) (Fin j) (ArchimedeanCompletionProduct K)) a b
    rw [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]
    by_cases h : a = b
    · subst h
      simp only [Matrix.one_apply_eq]
      exact Prod.ext (funext fun w => by simp) (funext fun w => by simp)
    · rw [Matrix.one_apply_ne h]
      exact Prod.ext (funext fun w => by simp [Matrix.one_apply_ne h]) (funext fun w => by simp [Matrix.one_apply_ne h]))
  have := act_map (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (jG (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x)) p
  rw [e, act_one'] at this
  exact this
theorem away_act {Φ : X (AdeleRingProduct K) j → ℂ} (h : Away {v} Φ) (x : GLv (Fin j) v) (p : X (AdeleRingProduct K) j) :
    Φ (act (jG (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x)) p) = Φ p :=
  h.1 _ _ (inf_act x p) fun w hw => localComponent_act_localEmbedding_of_ne (by simpa using hw) x p
theorem mu_localEmbedding (C : UnitaryIdeleCharacterPair K) (x : GLv (Fin j) v) : C.mu (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) = localDetCharacterRatio C x := by
  simp only [UnitaryIdeleCharacterPair.mu, localDetCharacterRatio, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding]
theorem locConstCompactSupport_unitIndicator {ι : Type} [Fintype ι] [DecidableEq ι] (v : Pl K) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (unitBallIndicator v : (ι → Fv K v) → ℂ) := by
  have eB : {x : ι → Fv K v | ‖x‖ ≤ 1} = Set.univ.pi fun _ => {x : Fv K v | ‖x‖ ≤ 1} := by
    ext y; simp [pi_norm_le_iff_of_nonneg zero_le_one]
  have ho : IsOpen {x : ι → Fv K v | ‖x‖ ≤ 1} := by
    rw [eB]; exact isOpen_set_pi Set.finite_univ fun _ _ => SymplecticTransfer.isOpen_int v
  have hc : IsCompact {x : ι → Fv K v | ‖x‖ ≤ 1} := by
    rw [eB]; exact isCompact_univ_pi fun _ => SymplecticTransfer.isCompact_int v
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ?_, HasCompactSupport.intro hc fun x hx => if_neg hx⟩
  by_cases h : ‖x‖ ≤ 1
  · exact ⟨_, ho, h, fun y hy => by simp only [unitBallIndicator, if_pos h]; exact if_pos hy⟩
  · exact ⟨_, hc.isClosed.isOpen_compl, h, fun y hy => by simp only [unitBallIndicator, if_neg h]; exact if_neg hy⟩
variable {Φ : X (AdeleRingProduct K) j → ℂ}
theorem isAdelicSchwartzBruhat_tensor₃ (hS : SchwartzBruhatCalculus) {S : Finset (Pl K)} {g : ∀ v : Pl K, X (Fv K v) j → ℂ} (hg : ∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g v))
    (h : Away S Φ) : IsAdelicSchwartzBruhat (tn S g Φ) := (hS.1 K (MatrixRowColumnIndex j)).2.2.2.2 S g Φ hg h
theorem away_split (hS : SchwartzBruhatCalculus) {A B : Finset (Pl K)} (hd : Disjoint A B) {g : ∀ v : Pl K, X (Fv K v) j → ℂ}
    (hg : ∀ w ∈ B, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g w)) (h : Away (A ∪ B) Φ) : Away A (tn B g Φ) := by
  refine ⟨fun p q hi hc => ?_, ?_⟩
  · simp only [tn]
    rw [Finset.prod_congr rfl fun w hw => by rw [hc w (Finset.disjoint_right.1 hd hw)],
      h.1 p q hi fun w hw => hc w fun hA => hw (Finset.mem_union_left _ hA)]
  · have e : tn A unitBallIndicator (tn B g Φ) = tn (A ∪ B) (fun w => if w ∈ B then g w else unitBallIndicator w) Φ := by
      funext p
      simp only [tn]
      rw [Finset.prod_union hd, mul_assoc]
      congr 1
      · exact Finset.prod_congr rfl fun w hw => by rw [if_neg (Finset.disjoint_left.1 hd hw)]
      · congr 1; exact Finset.prod_congr rfl fun w hw => by rw [if_pos hw]
    rw [e]
    refine isAdelicSchwartzBruhat_tensor₃ hS (fun w _ => ?_) h
    by_cases hw : w ∈ B
    · simp only [if_pos hw]; exact hg w hw
    · simp only [if_neg hw]; exact locConstCompactSupport_unitIndicator w
def tq (v : Pl K) (q : X (Fv K v) j → ℂ) (Φ : X (AdeleRingProduct K) j → ℂ) (p : X (AdeleRingProduct K) j) : ℂ := q (cv v p) * Φ p
theorem sch_tq_of_lcc_of_away (hS : SchwartzBruhatCalculus) {q : X (Fv K v) j → ℂ} (hq : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ q) (h : Away {v} Φ) : IsAdelicSchwartzBruhat (tq v q Φ) := by
  have e : tq v q Φ = tn {v} (Function.update (fun w => unitBallIndicator w) v q) Φ := by
    funext p; simp [tn, tq]
  rw [e]
  refine isAdelicSchwartzBruhat_tensor₃ hS (fun w hw => ?_) h
  obtain rfl : w = v := by simpa using hw
  simpa using hq
section abs
variable {C : UnitaryIdeleCharacterPair K} {L : (X (AdeleRingProduct K) j → ℂ) → ℂ}
theorem eq_base (hS : SchwartzBruhatCalculus) (hadd : ∀ Φ Φ', IsAdelicSchwartzBruhat Φ → IsAdelicSchwartzBruhat Φ' → L (Φ + Φ') = L Φ + L Φ')
    (hsm : ∀ (c : ℂ) Φ, IsAdelicSchwartzBruhat Φ → L (c • Φ) = c * L Φ)
    (hinv : ∀ (x : G K j) Ξ, IsAdelicSchwartzBruhat Ξ → L (C.mu x • fun p => Ξ (act (jG x) p)) = L Ξ) (h : Away {v} Φ)
    {f f' : X (Fv K v) j → ℂ} (he : EqL C f f') : L (tq v f Φ) = L (tq v f' Φ) := by
  obtain ⟨l1, l2, hs⟩ := he
  have sadd := (hS.1 K (MatrixRowColumnIndex j)).2.2.1
  have ssm := (hS.1 K (MatrixRowColumnIndex j)).2.2.2.1
  have key : ∀ r ∈ Submodule.span ℂ {f : X (Fv K v) j → ℂ | ∃ x q, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ q ∧ f = fun p => localDetCharacterRatio C x * q (act x p) - q p},
      IsAdelicSchwartzBruhat (tq v r Φ) ∧ L (tq v r Φ) = 0 := fun r hr => by
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨x, q, hq, rfl⟩ := hr
      have s1 := sch_tq_of_lcc_of_away hS hq h
      have s2 := hS.2 K j (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) _ s1
      have e : tq v (fun p => localDetCharacterRatio C x * q (act x p) - q p) Φ =
          C.mu (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) • (fun p => tq v q Φ (act (jG (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x)) p)) + (-1 : ℂ) • tq v q Φ := by
        funext p
        simp only [tq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, localComponent_act_localEmbedding_self, away_act h, mu_localEmbedding]
        ring
      rw [e]
      refine ⟨sadd _ _ (ssm _ _ s2) (ssm _ _ s1), ?_⟩
      rw [hadd _ _ (ssm _ _ s2) (ssm _ _ s1), hinv _ _ s1, hsm _ _ s1]
      ring
    | zero =>
      have s := h.2
      have e : tq v (0 : X (Fv K v) j → ℂ) Φ = (0 : ℂ) • tn {v} unitBallIndicator Φ := by
        funext p; simp [tq]
      rw [e]
      exact ⟨ssm _ _ s, by rw [hsm _ _ s, zero_mul]⟩
    | add a b _ _ ha hb =>
      have e : tq v (a + b) Φ = tq v a Φ + tq v b Φ := by
        funext p; simp only [tq, Pi.add_apply]; ring
      rw [e]
      exact ⟨sadd _ _ ha.1 hb.1, by rw [hadd _ _ ha.1 hb.1, ha.2, hb.2, add_zero]⟩
    | smul c a _ ha =>
      have e : tq v (c • a) Φ = c • tq v a Φ := by
        funext p; simp only [tq, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      exact ⟨ssm _ _ ha.1, by rw [hsm _ _ ha.1, ha.2, mul_zero]⟩
  obtain ⟨k1, k2⟩ := key _ hs
  have e : tq v f Φ = tq v (f - f') Φ + tq v f' Φ := by
    funext p; simp only [tq, Pi.add_apply, Pi.sub_apply]; ring
  rw [e, hadd _ _ k1 (sch_tq_of_lcc_of_away hS l2 h), k2, zero_add]
theorem eq_abs (hS : SchwartzBruhatCalculus) (hadd : ∀ Φ Φ', IsAdelicSchwartzBruhat Φ → IsAdelicSchwartzBruhat Φ' → L (Φ + Φ') = L Φ + L Φ')
    (hsm : ∀ (c : ℂ) Φ, IsAdelicSchwartzBruhat Φ → L (c • Φ) = c * L Φ)
    (hinv : ∀ (x : G K j) Ξ, IsAdelicSchwartzBruhat Ξ → L (C.mu x • fun p => Ξ (act (jG x) p)) = L Ξ)
    (S : Finset (Pl K)) (g g' : ∀ v : Pl K, X (Fv K v) j → ℂ) : ∀ Φ : X (AdeleRingProduct K) j → ℂ, Away S Φ →
      (∀ v ∈ S, EqL C (g v) (g' v)) → L (tn S g Φ) = L (tn S g' Φ) := by
  induction S using Finset.induction_on with
  | empty =>
    intro Φ _ _
    have : tn ∅ g Φ = tn ∅ g' Φ := by funext p; simp [tn]
    rw [this]
  | insert v S hv ih =>
    intro Φ h he
    have e1 : insert v S = S ∪ {v} := by ext; simp
    have e2 : insert v S = {v} ∪ S := by ext; simp
    have a1 : Away S (tn {v} g Φ) := away_split hS (Finset.disjoint_singleton_right.2 hv)
      (fun w hw => by obtain rfl : w = v := by simpa using hw
                      exact (he w (Finset.mem_insert_self _ _)).1) (e1 ▸ h)
    have a2 : Away {v} (tn S g' Φ) := away_split hS (Finset.disjoint_singleton_left.2 hv)
      (fun w hw => (he w (Finset.mem_insert_of_mem hw)).2.1) (e2 ▸ h)
    have t1 : tn (insert v S) g Φ = tn S g (tn {v} g Φ) := by
      funext p; simp only [tn, Finset.prod_insert hv, Finset.prod_singleton]; ring
    have t2 : tn S g' (tn {v} g Φ) = tq v (g v) (tn S g' Φ) := by
      funext p; simp only [tn, tq, Finset.prod_singleton]; ring
    have t3 : tq v (g' v) (tn S g' Φ) = tn (insert v S) g' Φ := by
      funext p; simp only [tn, tq, Finset.prod_insert hv]; ring
    rw [t1, ih _ a1 fun w hw => he w (Finset.mem_insert_of_mem hw), t2,
      eq_base hS hadd hsm hinv a2 (he v (Finset.mem_insert_self _ _)), t3]
end abs
end CyclicBaseChange.E.GeometricSideSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ΓR μV μI inf ad adI lr iT Lev wt em rationalInverseTranspose)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {C : UnitaryIdeleCharacterPair K} {μ : Measure (G K j)} {θ : K → ℂ} {Φ Φ' Ξ : X (AdeleRingProduct K) j → ℂ}
theorem norm_rationalCharValue_le_one {χ : IdeleGroup₃ K →* ℂˣ} (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (a : K) : ‖rv1 χ a‖ ≤ 1 := by
  unfold rv1; split_ifs
  · simp
  · exact (hχ _).le
theorem mu_nrm (C : UnitaryIdeleCharacterPair K) (x : G K j) : ‖C.mu x‖ = 1 := by simp [UnitaryIdeleCharacterPair.mu, C.u₁, C.u₂]
theorem integrable_orbit_and_summable_Psi (hS : SchwartzBruhatCalculus) (hU : OrbitSumAbsolutelyConvergent) (hμ : μ.IsHaarMeasure) (hθ : ∀ t, ‖θ t‖ ≤ 1) (h : IsAdelicSchwartzBruhat Φ) :
    (∀ o : Orb K j, Integrable (fun x => Φ (act (jG x) (toA o.out.1)) * C.mu x) μ) ∧
      Summable fun o : Orb K j => θ (mt o.out.1).det * Psi C μ Φ o.out.1 := by
  obtain ⟨L, hL, hB⟩ := ((hS.1 K (MatrixRowColumnIndex j)).1 Φ).1 h
  obtain ⟨N, hN⟩ := hU K j μ L hμ hL
  obtain ⟨M, hM⟩ := hB 0 N
  obtain ⟨hc, hb⟩ := (hS.1 K (MatrixRowColumnIndex j)).2.1 L 0 N M Φ hL hM
  set I : Orb K j → ℝ≥0∞ := fun o => ∫⁻ x, ENNReal.ofReal (wt L N (act (jG x) (toA o.out.1))) ∂μ with hI
  have hne : ∑' o, I o ≠ ⊤ := hN.ne
  have ho : ∀ o, I o ≠ ⊤ := fun o => ENNReal.ne_top_of_tsum_ne_top hne o
  have hf : ∀ (o : Orb K j) x, ‖Φ (act (jG x) (toA o.out.1)) * C.mu x‖ₑ ≤
      ENNReal.ofReal |M| * ENNReal.ofReal (wt L N (act (jG x) (toA o.out.1))) := fun o x => by
    rw [← ofReal_norm, norm_mul, mu_nrm, mul_one, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((hb _).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (RankinSelbergTheory.wt_nonneg _ _ _)))
  have hl : ∀ o : Orb K j, ∫⁻ x, ‖Φ (act (jG x) (toA o.out.1)) * C.mu x‖ₑ ∂μ ≤ ENNReal.ofReal |M| * I o := fun o =>
    (lintegral_mono fun x => hf o x).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  have hm : ∀ o : Orb K j, AEStronglyMeasurable (fun x => Φ (act (jG x) (toA o.out.1)) * C.mu x) μ := fun o =>
    ((hc.comp (continuous_act_of_continuous continuous_id continuous_const)).mul (characterPair_mu_continuous C)).aestronglyMeasurable
  have hfin : ∀ o, ENNReal.ofReal |M| * I o ≠ ⊤ := fun o => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ho o)
  refine ⟨fun o => ⟨hm o, (hl o).trans_lt (hfin o).lt_top⟩, ?_⟩
  have hsum : ∑' o, ENNReal.ofReal |M| * I o ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne
  refine Summable.of_norm_bounded (ENNReal.summable_toReal hsum) fun o => ?_
  have e1 : ‖∫ x, Φ (act (jG x) (toA o.out.1)) * C.mu x ∂μ‖ ≤ (ENNReal.ofReal |M| * I o).toReal := by
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (hfin o) ((enorm_integral_le_lintegral_enorm _).trans (hl o))
  have t0 : 0 ≤ (ENNReal.ofReal |M| * I o).toReal := ENNReal.toReal_nonneg
  simp only [Psi, norm_mul]
  have a1 := hθ (mt o.out.1).det
  have a2 := norm_rationalCharValue_le_one C.u₁ (D1 o.out.1)
  have a3 := norm_rationalCharValue_le_one C.u₂ (D2 o.out.1)
  calc _ ≤ 1 * (1 * 1 * (ENNReal.ofReal |M| * I o).toReal) := by gcongr
    _ = _ := by ring
theorem Psi_add (p : X K j) (h : Integrable (fun x => Φ (act (jG x) (toA p)) * C.mu x) μ)
    (h' : Integrable (fun x => Φ' (act (jG x) (toA p)) * C.mu x) μ) : Psi C μ (Φ + Φ') p = Psi C μ Φ p + Psi C μ Φ' p := by
  simp only [Psi, Pi.add_apply, add_mul]
  rw [integral_add h h']; ring
theorem Psi_smul (c : ℂ) (p : X K j) : Psi C μ (c • Φ) p = c * Psi C μ Φ p := by
  simp only [Psi, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring
theorem orbitSum_add₂ (hS : SchwartzBruhatCalculus) (hU : OrbitSumAbsolutelyConvergent) (hμ : μ.IsHaarMeasure) (hθ : ∀ t, ‖θ t‖ ≤ 1) (h : IsAdelicSchwartzBruhat Φ) (h' : IsAdelicSchwartzBruhat Φ') :
    OrbitDeterminantSum C μ θ (Φ + Φ') = OrbitDeterminantSum C μ θ Φ + OrbitDeterminantSum C μ θ Φ' := by
  obtain ⟨i1, s1⟩ := integrable_orbit_and_summable_Psi (C := C) hS hU hμ hθ h
  obtain ⟨i2, s2⟩ := integrable_orbit_and_summable_Psi (C := C) hS hU hμ hθ h'
  unfold OrbitDeterminantSum
  rw [← s1.tsum_add s2]
  refine tsum_congr fun o => ?_
  rw [Psi_add _ (i1 o) (i2 o)]; ring
theorem SS_smul_eq_mul (c : ℂ) : OrbitDeterminantSum C μ θ (c • Φ) = c * OrbitDeterminantSum C μ θ Φ := by
  unfold OrbitDeterminantSum
  rw [← tsum_mul_left]
  refine tsum_congr fun o => ?_
  rw [Psi_smul]; ring
theorem act_toAdelicGL_act (x y : G K j) (p : X (AdeleRingProduct K) j) : act (jG y) (act (jG x) p) = act (jG (x * y)) p := by
  rw [act_comp, _root_.map_mul]
theorem orbitSum_smul_comp_act (hμ : μ.IsHaarMeasure) (X : G K j) : OrbitDeterminantSum C μ θ (C.mu X • fun p => Ξ (act (jG X) p)) = OrbitDeterminantSum C μ θ Ξ := by
  have := RankinSelbergTheory.L2.haar_right μ
  unfold OrbitDeterminantSum
  refine tsum_congr fun o => ?_
  congr 1
  simp only [Psi]
  congr 1
  rw [← integral_mul_right_eq_self (μ := μ) (fun x => Ξ (act (jG x) (toA o.out.1)) * C.mu x) X]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, act_toAdelicGL_act, mu_mul]
  ring
variable {D : Set (G K j)}
theorem TT_fin (hS : SchwartzBruhatCalculus) (hI : SumTAbsolutelyConvergent) (hT : TIb) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (hθ : ∀ t, ‖θ t‖ ≤ 1) (h : IsAdelicSchwartzBruhat Φ) :
    ∑' q : AuxiliarySpace₂ K j, ∫⁻ z in D, ‖SumTIntegrand C θ Φ z q.out‖ₑ ∂μ ≠ ⊤ := by
  obtain ⟨L, hL, hB⟩ := ((hS.1 K (MatrixRowColumnIndex j)).1 Φ).1 h
  obtain ⟨m, N, B, hb⟩ := hI K j μ D L hμ hD hL
  obtain ⟨M, hM⟩ := hB m N
  have b := hb C θ M Φ hθ hM
  have cT := hT K j C θ Φ hθ h
  have k : ∀ z c, ‖SumTIntegrand C θ Φ z c‖ₑ ≤ ∑' d, ‖TId C θ Φ d z c‖ₑ := fun z c => by
    rw [← (cT.2.2.1 z c).tsum_eq]; exact enorm_tsum_le_tsum_enorm
  have : ∑' q : AuxiliarySpace₂ K j, ∫⁻ z in D, ‖SumTIntegrand C θ Φ z q.out‖ₑ ∂μ ≤ ENNReal.ofReal (B * M) := by
    have hme : ∀ q : AuxiliarySpace₂ K j, AEMeasurable (fun z => ‖SumTIntegrand C θ Φ z q.out‖ₑ) (μ.restrict D) := fun q =>
      ((cT.2.1 q.out).aestronglyMeasurable).enorm
    rw [← lintegral_tsum hme]
    have l : ∫⁻ z in D, ∑' q : AuxiliarySpace₂ K j, ‖SumTIntegrand C θ Φ z q.out‖ₑ ∂μ ≤ ∫⁻ z in D, ∑' q : AuxiliarySpace₂ K j, ∑' d : K, ‖TId C θ Φ d z q.out‖ₑ ∂μ :=
      lintegral_mono fun z => ENNReal.tsum_le_tsum fun q => k z q.out
    exact l.trans b
  exact (this.trans_lt ENNReal.ofReal_lt_top).ne
theorem TT_sum (hS : SchwartzBruhatCalculus) (hI : SumTAbsolutelyConvergent) (hT : TIb) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (hθ : ∀ t, ‖θ t‖ ≤ 1) (h : IsAdelicSchwartzBruhat Φ) :
    TT C μ D θ Φ = ∑' q : AuxiliarySpace₂ K j, ∫ z in D, SumTIntegrand C θ Φ z q.out ∂μ :=
  integral_tsum (fun q => ((hT K j C θ Φ hθ h).2.1 q.out).aestronglyMeasurable) (TT_fin hS hI hT hμ hD hθ h)
theorem TT_int (hS : SchwartzBruhatCalculus) (hI : SumTAbsolutelyConvergent) (hT : TIb) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (hθ : ∀ t, ‖θ t‖ ≤ 1) (h : IsAdelicSchwartzBruhat Φ)
    (q : AuxiliarySpace₂ K j) : Integrable (fun z => SumTIntegrand C θ Φ z q.out) (μ.restrict D) :=
  ⟨((hT K j C θ Φ hθ h).2.1 q.out).aestronglyMeasurable,
    (ENNReal.ne_top_of_tsum_ne_top (TT_fin hS hI hT hμ hD hθ h) q).lt_top⟩
theorem summable_setIntegral_TI (hS : SchwartzBruhatCalculus) (hI : SumTAbsolutelyConvergent) (hT : TIb) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (hθ : ∀ t, ‖θ t‖ ≤ 1) (h : IsAdelicSchwartzBruhat Φ) :
    Summable fun q : AuxiliarySpace₂ K j => ∫ z in D, SumTIntegrand C θ Φ z q.out ∂μ := by
  have H := TT_fin (C := C) hS hI hT hμ hD hθ h
  refine Summable.of_norm_bounded (ENNReal.summable_toReal H) fun q => ?_
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top H q) (enorm_integral_le_lintegral_enorm _)
theorem TT_add (hS : SchwartzBruhatCalculus) (hI : SumTAbsolutelyConvergent) (hT : TIb) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (hθ : ∀ t, ‖θ t‖ ≤ 1) (h : IsAdelicSchwartzBruhat Φ)
    (h' : IsAdelicSchwartzBruhat Φ') : TT C μ D θ (Φ + Φ') = TT C μ D θ Φ + TT C μ D θ Φ' := by
  have hs := (hS.1 K (MatrixRowColumnIndex j)).2.2.1 _ _ h h'
  rw [TT_sum hS hI hT hμ hD hθ hs, TT_sum hS hI hT hμ hD hθ h, TT_sum hS hI hT hμ hD hθ h',
    ← (summable_setIntegral_TI hS hI hT hμ hD hθ h).tsum_add (summable_setIntegral_TI hS hI hT hμ hD hθ h')]
  refine tsum_congr fun q => ?_
  rw [← integral_add (TT_int hS hI hT hμ hD hθ h q) (TT_int hS hI hT hμ hD hθ h' q)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have := (hT K j C θ Φ hθ h).2.2.2.2 Φ' h' 1 z q.out
  simpa only [one_smul, one_mul] using this
theorem Ib_smul_eq_mul (c : ℂ) (b : GL (Fin j) K → ℂ) (z : G K j) (e : GL (Fin j) K) : UnipotentPairSumIntegral (c • Φ) b z e = c * UnipotentPairSumIntegral Φ b z e := by
  have : ∀ n₁ n₂, WeightedRationalSum (c • Φ) b z e n₁ n₂ = c * WeightedRationalSum Φ b z e n₁ n₂ := fun n₁ n₂ => by
    simp only [WeightedRationalSum, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun a => by ring
  simp only [UnipotentPairSumIntegral, this, integral_const_mul]
theorem TT_smul (c : ℂ) : TT C μ D θ (c • Φ) = c * TT C μ D θ Φ := by
  have : ∀ z e, SumTIntegrand C θ (c • Φ) z e = c * SumTIntegrand C θ Φ z e := fun z e => by
    rw [sumTIntegrand_eq_unipotentPairSumIntegral, sumTIntegrand_eq_unipotentPairSumIntegral, Ib_smul_eq_mul]; ring
  simp only [TT, this, tsum_mul_left, integral_const_mul]
theorem summandPoint_mul_right (X z : G K j) (c a : GL (Fin j) K) (n₁ n₂ : G K j) : ModelOrbitPoint (z * X) c a n₁ n₂ = act (jG X) (ModelOrbitPoint z c a n₁ n₂) := by
  unfold ModelOrbitPoint; rw [act_toAdelicGL_act]
theorem Ib_comp_act_jG (X : G K j) (b : GL (Fin j) K → ℂ) (z : G K j) (e : GL (Fin j) K) :
    UnipotentPairSumIntegral (fun p => Ξ (act (jG X) p)) b z e = UnipotentPairSumIntegral Ξ b (z * X) e := by
  simp only [UnipotentPairSumIntegral, WeightedRationalSum, summandPoint_mul_right]
theorem TI_mu_smul_comp_act (X z : G K j) (e : GL (Fin j) K) :
    SumTIntegrand C θ (C.mu X • fun p => Ξ (act (jG X) p)) z e = SumTIntegrand C θ Ξ (z * X) e := by
  rw [sumTIntegrand_eq_unipotentPairSumIntegral, sumTIntegrand_eq_unipotentPairSumIntegral, Ib_smul_eq_mul, Ib_comp_act_jG, mu_mul]; ring
theorem mem_uni {n : GL (Fin j) K} (h : n ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K) : SymplecticTransfer.UniT n := fun a b e => by
  have := h a b (Nat.zero_le _) (Fin.le_def.1 e)
  rw [this]; simp [Matrix.one_apply, eq_comm]
def rho (g : GL (Fin j) K) : AuxiliarySpace₂ K j → AuxiliarySpace₂ K j := Quotient.map' (· * g) fun a b hab => by
  refine QuotientGroup.rightRel_apply.2 ?_
  have : b * g * (a * g)⁻¹ = b * a⁻¹ := by group
  rw [this]; exact QuotientGroup.rightRel_apply.1 hab
theorem rho_mk (g c : GL (Fin j) K) : rho g (Quotient.mk'' c) = Quotient.mk'' (c * g) := rfl
def cosetTranslationEquiv (g : GL (Fin j) K) : AuxiliarySpace₂ K j ≃ AuxiliarySpace₂ K j where
  toFun := rho g
  invFun := rho g⁻¹
  left_inv q := by
    induction q using Quotient.inductionOn' with
    | h c => rw [rho_mk, rho_mk, mul_inv_cancel_right]
  right_inv q := by
    induction q using Quotient.inductionOn' with
    | h c => rw [rho_mk, rho_mk, inv_mul_cancel_right]
theorem out_inv {f : GL (Fin j) K → ℂ} (hf : ∀ n c, SymplecticTransfer.UniT n → f (n * c) = f c) (c : GL (Fin j) K) :
    f (Quotient.mk'' c : AuxiliarySpace₂ K j).out = f c := by
  have r : (QuotientGroup.rightRel (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K)) (Quotient.mk'' c : AuxiliarySpace₂ K j).out c := Quotient.exact (Quotient.out_eq _)
  have m := QuotientGroup.rightRel_apply.1 r
  have := hf _ (Quotient.mk'' c : AuxiliarySpace₂ K j).out (mem_uni m)
  rw [inv_mul_cancel_right] at this
  exact this.symm
theorem h_inv (hT : TIb) (hθ : ∀ t, ‖θ t‖ ≤ 1) (h : IsAdelicSchwartzBruhat Ξ) (γ : G K j) (hγ : γ ∈ ΓR K j 0) (z : G K j) :
    ∑' q : AuxiliarySpace₂ K j, SumTIntegrand C θ Ξ (γ * z) q.out = ∑' q : AuxiliarySpace₂ K j, SumTIntegrand C θ Ξ z q.out := by
  obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.1 hγ
  have u := mem_uni hn
  have cT := hT K j C θ Ξ hθ h
  have A : ∀ z n c, SymplecticTransfer.UniT n → SumTIntegrand C θ Ξ z (n * c) = SumTIntegrand C θ Ξ z c := fun z n c hn => by
    rw [← (cT.2.2.1 z c).tsum_eq, ← (cT.2.2.1 z (n * c)).tsum_eq]
    exact tsum_congr fun d => (cT.2.2.2.1 d z c n hn).1
  have B : ∀ z c, SumTIntegrand C θ Ξ (rationalToAdelicGL₄ K _ n * z) (c * nT n) = SumTIntegrand C θ Ξ z c := fun z c => by
    rw [← (cT.2.2.1 z c).tsum_eq, ← (cT.2.2.1 (rationalToAdelicGL₄ K _ n * z) (c * nT n)).tsum_eq]
    exact tsum_congr fun d => (cT.2.2.2.1 d z c n u).2
  rw [← (cosetTranslationEquiv (nT n)⁻¹).tsum_eq fun q => SumTIntegrand C θ Ξ z q.out]
  refine tsum_congr fun q => ?_
  have e : (cosetTranslationEquiv (nT n)⁻¹) q = Quotient.mk'' (q.out * (nT n)⁻¹) := by
    show rho _ q = _
    conv_lhs => rw [← Quotient.out_eq' q]
    rfl
  have key := B z (q.out * (nT n)⁻¹)
  rw [inv_mul_cancel_right] at key
  rw [e, out_inv (f := fun c => SumTIntegrand C θ Ξ z c) (fun n c hn => A z n c hn)]
  exact key
theorem fd_rt' [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (hD : IsRationalFundamentalDomain 0 μ D) {h : G K j → ℂ}
    (hl : ∀ γ ∈ ΓR K j 0, ∀ x, h (γ * x) = h x) (y : G K j) : ∫ x in D, h (x * y) ∂μ = ∫ x in D, h x ∂μ := by
  have mp : MeasurePreserving (· * y) μ μ := measurePreserving_mul_right μ y
  have : SMulInvariantMeasure (ΓR K j 0) (G K j) μ := ⟨fun c s hs => by
    simp [Subgroup.smul_def]⟩
  have hD' : IsFundamentalDomain (ΓR K j 0) ((· * y⁻¹) ⁻¹' D) μ :=
    hD.preimage_of_equiv (measurePreserving_mul_right μ y⁻¹).quasiMeasurePreserving (e := id) Function.bijective_id
      (fun g x => by show g.1 * x * y⁻¹ = g.1 * (x * y⁻¹); rw [mul_assoc])
  have e0 : (· * y) ⁻¹' ((· * y⁻¹) ⁻¹' D) = D := by ext x; simp
  have e1 : ∫ x in D, h (x * y) ∂μ = ∫ x in (· * y⁻¹) ⁻¹' D, h x ∂μ := by
    have := mp.setIntegral_preimage_emb (measurableEmbedding_mulRight y) h ((· * y⁻¹) ⁻¹' D)
    rw [e0] at this; exact this
  rw [e1, hD'.setIntegral_eq hD fun γ x => hl γ.1 γ.2 x]
theorem TT_inv (hT : TIb) (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain 0 μ D) (hθ : ∀ t, ‖θ t‖ ≤ 1) (h : IsAdelicSchwartzBruhat Ξ) (X : G K j) :
    TT C μ D θ (C.mu X • fun p => Ξ (act (jG X) p)) = TT C μ D θ Ξ := by
  have := RankinSelbergTheory.L2.haar_right μ
  simp only [TT, TI_mu_smul_comp_act]
  exact fd_rt' hD (h := fun z => ∑' q : AuxiliarySpace₂ K j, SumTIntegrand C θ Ξ z q.out) (fun γ hγ x => h_inv hT hθ h γ hγ x) X
end CyclicBaseChange.E.GeometricSideSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
open CyclicBaseChange.E.GeometricSideSumBound
theorem tIb (hS : SchwartzBruhatCalculus) : TIb := by
  intro K _ _ j C θ Φ hθ hΦ
  have g := decay_of_isAdelicSchwartzBruhat hS hΦ
  have pc : ∀ c : GL (Fin j) K, Continuous fun z : RankinSelbergTheory.G K j => C.mu z * rv1 C.χ₂ c.val.det := fun c =>
    (characterPair_mu_continuous C).mul continuous_const
  refine ⟨fun d c => (pc c).mul (continuous_Ib g (bd_le hθ d c) c), fun c => (pc c).mul (continuous_Ib g (sumCoeff_norm_le_one hθ c) c),
    fun z c => (hasSum_d g hθ z c).mul_left _, fun d z c n hn => ⟨?_, ?_⟩, fun Φ' h' t z c => ?_⟩
  · have e : (n * c).val.det = c.val.det := by rw [Units.val_mul, det_mul, hn.det, one_mul]
    rw [sumTIntegrandAt_eq_unipotentPairSumIntegral, sumTIntegrandAt_eq_unipotentPairSumIntegral, Ib_bd_uniT_mul hn, e]
  · show TId C θ Φ d (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ n * z) (c * nT n) = _
    rw [sumTIntegrandAt_eq_unipotentPairSumIntegral, sumTIntegrandAt_eq_unipotentPairSumIntegral, Ib_bd_mul_nT hn, det_T2 hn, mu_uni C hn]
  · rw [sumTIntegrand_eq_unipotentPairSumIntegral, sumTIntegrand_eq_unipotentPairSumIntegral, sumTIntegrand_eq_unipotentPairSumIntegral, Ib_smul_add g (decay_of_isAdelicSchwartzBruhat hS h') (sumCoeff_norm_le_one hθ c)]
    ring
theorem eqG (hS : SchwartzBruhatCalculus) (hU : OrbitSumAbsolutelyConvergent) (hI : SumTAbsolutelyConvergent) (hT : TIb) : EqG := by
  intro K _ _ j C μ D θ S g g' Φ hμ hD hθ hA hE
  exact ⟨eq_abs (L := OrbitDeterminantSum C μ θ) hS (fun _ _ h h' => orbitSum_add₂ hS hU hμ hθ h h') (fun c _ _ => SS_smul_eq_mul c)
      (fun x _ _ => orbitSum_smul_comp_act hμ x) S g g' Φ hA hE,
    eq_abs (L := TT C μ D θ) hS (fun _ _ h h' => TT_add hS hI hT hμ hD hθ h h') (fun c _ _ => TT_smul c)
      (fun x _ h => TT_inv hT hμ hD hθ h x) S g g' Φ hA hE⟩
end CyclicBaseChange.E
end
end
