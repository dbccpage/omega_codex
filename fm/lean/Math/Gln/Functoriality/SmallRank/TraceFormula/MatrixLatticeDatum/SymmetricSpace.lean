import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.Statement
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
def entryMultiset {N : ℕ} (v : Fin N → ℂ) : Multiset ℂ := Multiset.map v Finset.univ.val
abbrev singleTerm₂ {I : Type} [DecidableEq I] {N : ℕ} (i : I) : GL (Fin N) ℂ →* (I → GL (Fin N) ℂ) :=
  MonoidHom.mulSingle (fun _ => GL (Fin N) ℂ) i
def kFiniteCoefficientSpan {N : ℕ} (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) (u₀ : Y.E) : Submodule ℂ (GL (Fin N) ℂ → ℂ) :=
  Submodule.span ℂ {f | ∃ u, Y.IsKFiniteVector (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) u ∧ f = Y.co u u₀}
def OccursAlongFactor₂ {I : Type} [DecidableEq I] {N : ℕ} (X : SymplecticTransfer.URep (I → GL (Fin N) ℂ)) (i : I) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) :
    Prop := ∃ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners Y (LocalHarmonicAnalysis.ur X) (singleTerm₂ i), T ≠ 0
structure GeneralLinearSymmetricSpaceData {N : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ} (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ)
    {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] (S : Sym (I → GL (Fin N) ℂ) A' ι κ)
    (w : S.CoefficientSystem δ) : Prop where
  K : ∀ k, k ∈ S.K ↔ ∀ i, (k i).valᴴ * (k i).val = 1
  θ : ∀ x i, (S.θ x i).val = ((x i)⁻¹).valᴴ
  s : S.s = -1
  ell : ∀ k ∈ S.K, (∀ i, (k i * k i).val.charpoly.Separable) → S.Ell k
  tr : ∀ x, (w.I * w.W x).trace = ∏ i, (ξ i (S.θ x i * x i)).trace
  II : w.I * w.I = 1
  r : ∃ L : (I → Fin N → Fin N → ℂ) → A', ContDiff ℝ (⊤ : ℕ∞) L ∧ ∀ x, S.r x = L fun i a b => (x i).val a b
structure ArchimedeanWeightProperties {N : ℕ} {I : Type} [Fintype I] [DecidableEq I] (a : I → Fin N → ℤ) {A' ι κ δ : Type} [NormedRing A']
    [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ]
    [DecidableEq δ] (S : Sym (I → GL (Fin N) ℂ) A' ι κ) (w : S.CoefficientSystem δ) : Prop where
  wt : ∀ X : SymplecticTransfer.URep (I → GL (Fin N) ℂ), w.RelativeLieCochains (LocalHarmonicAnalysis.ur X) ≠ ⊥ →
    (∀ c ∈ w.RelativeLieCochains (LocalHarmonicAnalysis.ur X), (∀ p, S.SmV (LocalHarmonicAnalysis.ur X) (c p)) → w.d (LocalHarmonicAnalysis.ur X) c = 0) →
    ∀ i Y, OccursAlongFactor₂ X i Y → ∀ u₀ ≠ 0, ∀ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ →
      AutomorphicRepresentationsGL.pz φ = entryMultiset (fun j => -((a i j : ℂ) + AutomorphicRepresentationsGL.rhoB N j)) ∧ AutomorphicRepresentationsGL.antiholomorphicExponents φ = entryMultiset (fun j => (a i j : ℂ) + AutomorphicRepresentationsGL.rhoB N j)
  bd : (∀ i, a i = 0) → ∀ X : SymplecticTransfer.URep (I → GL (Fin N) ℂ),
    (∀ c ∈ w.RelativeLieCochains (LocalHarmonicAnalysis.ur X), (∀ p, S.SmV (LocalHarmonicAnalysis.ur X) (c p)) → w.d (LocalHarmonicAnalysis.ur X) c = 0) →
    (∀ i, ∃ Y, OccursAlongFactor₂ X i Y ∧ ∃ u₀, u₀ ≠ 0 ∧ ∃ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ) →
    (∀ i Y, OccursAlongFactor₂ X i Y → ∀ u₀ ≠ 0, ∀ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ → ∀ p ∈ φ, |p.2.re| < 1 / 2) →
    FiniteDimensional ℂ (w.RelativeLieCochains (LocalHarmonicAnalysis.ur X)) ∧ Module.finrank ℂ (w.RelativeLieCochains (LocalHarmonicAnalysis.ur X)) ≤ 2 ^ (N * Fintype.card I)
def ExistsGeneralLinearSymmetricSpace (N : ℕ) : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (d : I → ℕ) (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ)
  (a : I → Fin N → ℤ), (∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a i) (ξ i)) →
  ∃ (A' ι κ δ : Type) (_ : NormedRing A') (_ : NormedAlgebra ℝ A') (_ : FiniteDimensional ℝ A') (_ : Fintype ι)
    (_ : LinearOrder ι) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Fintype δ) (_ : DecidableEq δ)
    (S : Sym (I → GL (Fin N) ℂ) A' ι κ) (w : S.CoefficientSystem δ), GeneralLinearSymmetricSpaceData ξ S w ∧ ArchimedeanWeightProperties a S w
end UnitaryBaseChange
end
end
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.HaarMeasureScaling
open SimpleTraceFormula
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
theorem unimodularHaar_smul [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ] (c : ℝ≥0) (hc : c ≠ 0) : IsTwoSidedHaarMeasure ((c : ℝ≥0∞) • μ) := by
  have h1 : ((c : ℝ≥0∞) • μ).IsHaarMeasure := Measure.IsHaarMeasure.smul μ (by simpa using hc) ENNReal.coe_ne_top
  have h2 : ((c : ℝ≥0∞) • μ).IsInvInvariant := ⟨by rw [Measure.inv_def, Measure.map_smul, ← Measure.inv_def, Measure.inv_eq_self]
                                                   all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)⟩
  exact { toIsHaarMeasure := h1, toIsMulRightInvariant := inferInstance, toIsInvInvariant := h2 }
theorem isOp_smul (μ : Measure G) (ρ : AutomorphicComparison.Rp G) (f : G → ℂ) (A : Module.End ℂ ρ.Y) (h : IsOp μ ρ f A) (c : ℝ≥0) :
    IsOp ((c : ℝ≥0∞) • μ) ρ f ((c : ℂ) • A) := by
  intro l y
  rw [LinearMap.smul_apply, map_smul, h l y, integral_smul_measure]
  simp [smul_eq_mul]
theorem convolutionOperator_smul_measure [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ] (hG : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (ρ : AutomorphicComparison.Rp G) (hs : SymplecticTransfer.Smooth ρ.π) (f : G → ℂ)
    (hf : IsLocallyConstantCompactSupport₂ f) (c : ℝ≥0) (hc : c ≠ 0) : opR ((c : ℝ≥0∞) • μ) ρ f = (c : ℂ) • opR μ ρ f := by
  haveI := unimodularHaar_smul μ c hc
  have h1 := ((operatorDatum G ((c : ℝ≥0∞) • μ) hG).2 ρ hs).2.1
  have h0 := ((operatorDatum G μ hG).2 ρ hs).1 f hf
  exact (h1 f _ hf (isOp_smul μ ρ f _ h0 c)).symm
end UnitaryBaseChange.HaarMeasureScaling
namespace UnitaryBaseChange.HaarMeasureScaling
theorem qm_smul_measure {T G : Type} [Group T] [MeasurableSpace T] [Group G] [MeasurableSpace G] (i : T →* G) (ν : Measure T)
    (μ : Measure G) (c : ℝ≥0∞) : SimpleTraceFormula.qm i ν (c • μ) = c • SimpleTraceFormula.qm i ν μ := by
  simp only [SimpleTraceFormula.qm, withDensity_smul_measure]
end UnitaryBaseChange.HaarMeasureScaling
namespace UnitaryBaseChange
open UnitaryBaseChange.HaarMeasureScaling
variable {E : Type} [Field E] [NumberField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
theorem quotientIntegral_smul_measure {X : Type} [Group X] [MeasurableSpace X] (T : Subgroup X) (μ : Measure X) (F : X → ℂ) (c : ℝ≥0) :
    discreteQuotientIntegral T ((c : ℝ≥0∞) • μ) F = (c : ℂ) * discreteQuotientIntegral T μ F := by
  unfold discreteQuotientIntegral
  rw [qm_smul_measure, integral_smul_measure]
  simp [Complex.real_smul]
variable [IsCMField E] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
theorem twistedOrbitalSum_smul_measure (μ : Measure (FiniteAdelicUnits₃ E 𝔅)) (χ : Polynomial E → ℂ) (φ : FiniteAdelicUnits₃ E 𝔅 → ℂ) (c : ℝ≥0) :
    A.TwistedGeometricSum ((c : ℝ≥0∞) • μ) χ φ = (c : ℂ) * A.TwistedGeometricSum μ χ φ := by
  simp only [Arc.TwistedGeometricSum, quotientIntegral_smul_measure]
  rw [mul_comm, finsum_mul]
  congr 1; ext q; split_ifs <;> ring
end UnitaryBaseChange
end
end
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open SimpleTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} (Z : Fr E n 𝔅)
def TestFunctionsCuspidal (g : Glob A.ArchimedeanGLProduct (FiniteAdelicUnits₃ E 𝔅)) : Prop := ∀ a : A.ArchimedeanGLProduct → ℂ, Continuous a → HasCompactSupport a →
  ∀ (W : UnitaryTraceComparison.Half E) u c (L : FrameLevel₂ Z) (τ : LevelTestFunction L W), okT u c L τ → c.Nonempty → CuspFn g.𝒩 (g.tensorTestFunction₂ a τ.φ)
theorem haar_eq [LG (FiniteAdelicUnits₃ E 𝔅)] (ν μ : Measure (FiniteAdelicUnits₃ E 𝔅)) [IsTwoSidedHaarMeasure ν] [μ.IsHaarMeasure] :
    ∃ r : ℝ≥0, r ≠ 0 ∧ μ = (r : ℝ≥0∞) • ν := by
  refine ⟨Measure.haarScalarFactor μ ν, ?_, Measure.isMulLeftInvariant_eq_smul μ ν⟩
  intro h
  have e := Measure.isMulLeftInvariant_eq_smul μ ν
  rw [h] at e
  simp at e
  exact (Measure.IsHaarMeasure.toIsOpenPosMeasure (μ := μ)).open_pos Set.univ isOpen_univ Set.univ_nonempty (by simp [e])
theorem finiteTrace_smul_of_ne_zero {V : Type} [AddCommGroup V] [Module ℂ V] (B : Module.End ℂ V) (c : ℂ) (hc : c ≠ 0) :
    finiteRankTrace₃ (c • B) = c * finiteRankTrace₃ B := by
  unfold finiteRankTrace₃
  have h := LinearMap.range_smul B c hc
  rw [← LinearMap.trace_conj' _ (LinearEquiv.ofEq _ _ h), ← smul_eq_mul, ← map_smul]
  congr 1
theorem eulerPoincare_continuous_hasCompactSupport {G A' ι κ δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A'] [NormedAlgebra ℝ A']
    [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
    {S : Sym G A' ι κ} (w : S.CoefficientSystem δ) {μ : Measure G} {Φ} (h : EulerPoincareKernel S μ Φ) (s : G) :
    Continuous (fun x => w.φ Φ (s * x)) ∧ HasCompactSupport (fun x => w.φ Φ (s * x)) := by
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Finset ι) (Finset ι) ℝ, C = exteriorParityMatrix ℝ * Lam (S.s • (1 : Matrix ι ι ℝ)) := ⟨_, rfl⟩
  have e : S.sc Φ = fun x => ∑ P, ∑ Q, C P Q * Φ x Q P := funext fun x => by
    show (exteriorParityMatrix ℝ * Lam (S.s • (1 : Matrix ι ι ℝ)) * Φ x).trace = _
    rw [← hC]
    simp [Matrix.trace, Matrix.mul_apply]
  have c1 : Continuous (S.sc Φ) := by
    rw [e]
    exact continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun Q _ => continuous_const.mul (h.cont Q P)
  have c2 : Continuous fun x => (w.I * w.W x).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun Q _ => continuous_const.mul ?_
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨F, hF, e⟩ := w.sm Q P x
    exact (ContinuousAt.congr ((hF.continuous.comp S.emb.continuous).continuousAt) (e.mono fun y hy => hy.symm))
  have c3 : HasCompactSupport (S.sc Φ) := by
    let Kc : Set G := ⋃ P : Finset ι, ⋃ Q : Finset ι, tsupport fun x => Φ x Q P
    have hK : IsCompact Kc := isCompact_iUnion fun P => isCompact_iUnion fun Q => h.cs Q P
    refine HasCompactSupport.intro hK fun x hx => ?_
    rw [e]
    refine Finset.sum_eq_zero fun P _ => Finset.sum_eq_zero fun Q _ => ?_
    have : x ∉ tsupport fun x => Φ x Q P := fun m => hx (Set.mem_iUnion.2 ⟨P, Set.mem_iUnion.2 ⟨Q, m⟩⟩)
    have h0 : (fun x => Φ x Q P) x = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => Φ x Q P) this
    rw [show Φ x Q P = 0 from h0, mul_zero]
  have e2 : w.φ Φ = (fun x => ((S.sc Φ x : ℝ) : ℂ)) * fun x => (w.I * w.W x).trace := funext fun x => rfl
  have c5 : Continuous (w.φ Φ) := by
    rw [e2]; exact (Complex.continuous_ofReal.comp c1).mul c2
  have c4 : HasCompactSupport (w.φ Φ) := by
    rw [e2]; exact (c3.comp_left (g := fun t : ℝ => (t : ℂ)) rfl).mul_right
  have h1 : Continuous fun x : G => s * x := continuous_const.mul continuous_id
  have h2 : (fun x => w.φ Φ (s * x)) = (w.φ Φ) ∘ (Homeomorph.mulLeft s) := rfl
  rw [h2]
  exact ⟨c5.comp (Homeomorph.mulLeft s).continuous, c4.comp_homeomorph _⟩
theorem twisted_traceIdentity_of_kernel_trace (hGeo : Geo) (hlef : EulerPoincareLefschetz) (hSoft : Soft) (hEllipticOrbitsProper : EllipticOrbitsProper) (hREG : RegularVanishing) (hAM : AdelicMatchingOfLocalMatching) (hLM : InertPointwiseMatching)
    (hSCO : SimpleTraceFormula.SupercuspidalCoefficients) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) [LG A.ArchimedeanGLProduct] [LG A.ArchimedeanUnitaryProduct] (l : AlgebraicWeight A) (q : MatFr A Z) (c : Finset (AdelicSymplecticBasics.Pl E))
    (hc : Case Z A c) (g : Glob A.ArchimedeanGLProduct (FiniteAdelicUnits₃ E 𝔅)) {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A']
    [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
    (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) (s₀ : A.ArchimedeanGLProduct) (hset : TwistedSetting A g S w s₀ fun i x => (l.ξ i x).trace)
    (hcusp : TestFunctionsCuspidal Z g) (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E 𝔅)) (I : Module.End ℂ M.Y) (hM : IsSmoothAdmissibleUnitarisable M) (II : I * I = 1)
    (hint : ∀ x, I * M.π x = M.π (star x)⁻¹ * I)
    (htr : ∀ V, IsOpen V → (S.K : Set A.ArchimedeanGLProduct) ⊆ V → ∃ Φ, EulerPoincareKernel S g.μG Φ ∧ (∀ x ∉ V, Φ x = 0) ∧ ∀ f, IsLocallyConstantCompactSupport₂ f →
      CuspFn g.𝒩 (g.tensorTestFunction₂ (fun x => w.φ Φ (s₀⁻¹ * x)) f) →
      ∫ x in g.D, AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => w.φ Φ (s₀⁻¹ * x)) f) (g.θ x) x ∂g.μ = finiteRankTrace₃ (I * opR g.μf M f)) :
    TrH Z l c M I := by
  have hN : 0 < 2 * n + 1 := by omega
  obtain ⟨-, -, lgH, lgG, tdH, -, -, -, -, -⟩ := hSoft E 𝔅 (2 * n + 1) A hN
  have hcne : c.Nonempty := by
    rcases hc with ⟨-, h⟩ | ⟨-, h, -⟩
    · exact h
    · rw [q.SB] at h; exact absurd h (by simp)
  haveI := g.hf
  refine ⟨hM, II, hint, fun μ hμ => ?_⟩
  obtain ⟨r, hr, rfl⟩ := haar_eq g.μf μ
  refine ⟨inferInstance, fun W u L τ hok => ?_⟩
  have hlcc : IsLocallyConstantCompactSupport₂ τ.φ := (hAM hLM hSoft E n 𝔅 A Z hE hn L W τ).2.2.2.2.1
  obtain ⟨reg, -, van, -⟩ := hREG hSoft hAM hLM hEllipticOrbitsProper hSCO E n 𝔅 A Z hE hn W u c L τ hok hc
  obtain ⟨prp, fin⟩ := hEllipticOrbitsProper hSoft E n 𝔅 A Z hE hn (Or.inl ⟨q⟩)
  obtain ⟨V, hV, hKV, hgeo⟩ := (hGeo hlef hSoft E 𝔅 (2 * n + 1) A hN prp fin A' ι κ δ).1 g S w s₀ _ hset τ.φ hlcc reg
    (fun b hb he hg => van g.μf inferInstance inferInstance b hb he hg)
  obtain ⟨Φ, hΦ, hsupp, hid⟩ := htr V hV hKV
  have pk := eulerPoincare_continuous_hasCompactSupport w hΦ s₀⁻¹
  have key := (hid τ.φ hlcc (hcusp _ pk.1 pk.2 W u c L τ hok hcne)).symm.trans (hgeo Φ hΦ hsupp)
  rw [HaarMeasureScaling.convolutionOperator_smul_measure g.μf tdH M hM.1 τ.φ hlcc r hr, mul_smul_comm, finiteTrace_smul_of_ne_zero _ _ (by exact_mod_cast hr), key,
    twistedOrbitalSum_smul_measure]
  simp only [AlgebraicWeight.χ]
  ring
end UnitaryBaseChange
end
end
