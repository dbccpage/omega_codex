import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CasimirTensors
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.SymmetricSpace
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
section
open scoped NumberField Matrix.Norms.Operator
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
def W3S : Prop := W1 → ∀ (N d : ℕ) (a : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (hξ : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)),
  (∃ x ∈ SmoothVectorEstimates.SmoothInvariantCochains (LocalHarmonicAnalysis.ur Y) (generalLinearCoefficientSystem hξ), x ≠ 0) → (∀ x ∈ SmoothVectorEstimates.SmoothInvariantCochains (LocalHarmonicAnalysis.ur Y) (generalLinearCoefficientSystem hξ), SmoothVectorEstimates.dd (LocalHarmonicAnalysis.ur Y) (generalLinearCoefficientSystem hξ) x = 0) →
  ∀ u₀ ≠ 0, ∀ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ →
    AutomorphicRepresentationsGL.pz φ = entryMultiset (fun j => -((a j : ℂ) + AutomorphicRepresentationsGL.rhoB N j)) ∧ AutomorphicRepresentationsGL.antiholomorphicExponents φ = entryMultiset (fun j => (a j : ℂ) + AutomorphicRepresentationsGL.rhoB N j)
def W4S : Prop := W1 → ∀ (N d : ℕ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (hξ : DefiniteUnitaryGroup.IsHighestWeightRep 0 ξ) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)),
  (∀ x ∈ SmoothVectorEstimates.SmoothInvariantCochains (LocalHarmonicAnalysis.ur Y) (generalLinearCoefficientSystem hξ), SmoothVectorEstimates.dd (LocalHarmonicAnalysis.ur Y) (generalLinearCoefficientSystem hξ) x = 0) →
  ∀ u₀ ≠ 0, ∀ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ → (∀ p ∈ φ, |p.2.re| < 1 / 2) →
    FiniteDimensional ℂ (SmoothVectorEstimates.SmoothInvariantCochains (LocalHarmonicAnalysis.ur Y) (generalLinearCoefficientSystem hξ)) ∧ Module.finrank ℂ (SmoothVectorEstimates.SmoothInvariantCochains (LocalHarmonicAnalysis.ur Y) (generalLinearCoefficientSystem hξ)) ≤ 2 ^ N
def W5 : Prop := SimpleTraceFormula.UnitaryComponentDeterminesModule → RankinSelbergTheory.H2 → SimpleTraceFormula.ForallAdelicL2Setting fun K _ _ n c _ _ _ _ _ hD => IsTotallyComplex K →
  ∀ (X X' : SymplecticTransfer.URep (GL (Fin n) ℂ)) (π π' : AutomorphicRepresentationsGL.Cusp K (Fin n)) (w : AutomorphicRepresentationsGL.CP K) (κ : GL (Fin n) ℂ →* GL (Fin n) ℂ)
    (a : (K →+* ℂ) → Fin n → ℤ), SimpleTraceFormula.Triv c π → SimpleTraceFormula.Triv c π' → π.Unitary → π'.Unitary →
  (κ = MonoidHom.id _ ∨ κ = Matrix.GeneralLinearGroup.map (starRingEnd ℂ)) → π.Wt a → π'.Wt a →
  (∃ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X (SimpleTraceFormula.LC (SimpleTraceFormula.AdelicUnipotentRadicals K n) hD) ((AutomorphicRepresentationsGL.jC w).comp κ), T ≠ 0 ∧ ∀ u, T u ∈ LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) π.1) →
  (∃ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X' (SimpleTraceFormula.LC (SimpleTraceFormula.AdelicUnipotentRadicals K n) hD) ((AutomorphicRepresentationsGL.jC w).comp κ), T ≠ 0 ∧ ∀ u, T u ∈ LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) π'.1) →
  LocalHarmonicAnalysis.UEq X X'
end UnitaryBaseChange.Wt
end
end
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open SimpleTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} (Z : Fr E n 𝔅)
section br
variable {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
def EmbedsInCochains₃ (g : Glob A.ArchimedeanGLProduct (FiniteAdelicUnits₃ E 𝔅)) (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E 𝔅)) (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (N : Submodule ℂ M.Y)
    (Zs : Submodule ℂ g.π.E) : Prop :=
  ∃ e : Module.End ℂ M.Y, ∀ y ∈ N, e y ∈ part g i Zs ∧ (e y = 0 → y = 0) ∧ ∀ x, e (M.π x y) = M.π x (e y)
structure CuspidalSpectrumCorrespondence (g : Glob A.ArchimedeanGLProduct (FiniteAdelicUnits₃ E 𝔅)) (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E 𝔅)) (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E))
    (cor : Submodule ℂ g.π.E → Cusp E (Fin (2 * n + 1)) → Prop) : Prop where
  ex : ∀ Zs, g.π.IrrSub Zs → ∃ Pi, cor Zs Pi
  irr : ∀ Zs Pi, cor Zs Pi → g.π.IrrSub Zs ∧ Pi.Unitary
  fn : ∀ Zs Pi Pi', cor Zs Pi → cor Zs Pi' → Pi = Pi'
  inj : ∀ Zs Zs' Pi, cor Zs Pi → cor Zs' Pi → Zs = Zs'
  surj : ∀ Pi : Cusp E (Fin (2 * n + 1)), Pi.Unitary → IsConjugateSelfDual₂ Pi → ∃ Zs, cor Zs Pi
  loc : ∀ Zs Pi, cor Zs Pi → ∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Zs → HasCuspFormFiniteComponents Z M N Pi
  smo : ∀ Zs Zs', g.π.IrrSub Zs → g.π.IrrSub Zs' → ∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Zs → EmbedsInCochains₃ g M i N Zs' → Zs = Zs'
  inf : ∀ Zs Pi, cor Zs Pi → ∀ X : SymplecticTransfer.URep A.ArchimedeanGLProduct, IsArchComponent g X Zs → ∀ j Y, OccursAlongFactor₂ X j Y → ∀ u₀ ≠ 0, ∀ φ,
    AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ → Pi.inf (A.φ j) = AutomorphicRepresentationsGL.pz φ ∧
      Pi.inf (ComplexEmbedding.conjugate (A.φ j)) = AutomorphicRepresentationsGL.antiholomorphicExponents φ ∧ ∀ p ∈ φ, |p.2.re| < 1 / 2
  same : ∀ Zs Zs' Pi Pi' (a : EmbeddingWeights E n), cor Zs Pi → cor Zs' Pi' → Pi.Wt a → Pi'.Wt a → ∀ X, IsArchComponent g X Zs → IsArchComponent g X Zs'
  occ : ∀ Zs Pi, cor Zs Pi → ∀ X : SymplecticTransfer.URep A.ArchimedeanGLProduct, IsArchComponent g X Zs → ∀ j, ∃ Y, OccursAlongFactor₂ X j Y ∧ ∃ u₀, u₀ ≠ 0 ∧
    ∃ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ
  orth : ∀ Zs Zs', g.π.IrrSub Zs → g.π.IrrSub Zs' → Zs ≠ Zs' → Zs ⟂ Zs'
  rel : ∀ Zs Pi, cor Zs Pi → ∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Zs → ∀ Pi' : Cusp E (Fin (2 * n + 1)), Pi'.Unitary →
    HasCuspFormFiniteComponents Z M N Pi' → Pi' = Pi
  θ : ∀ I₀, IsCompositionOperator g.𝒩 g.hD g.θ I₀ → ∀ Zs Pi, cor Zs Pi → ((∀ z ∈ Zs, I₀ z ∈ Zs) ↔ IsConjugateSelfDual₂ Pi)
structure GlobalLatticeDatum (l : AlgebraicWeight A) (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) (g : Glob A.ArchimedeanGLProduct (FiniteAdelicUnits₃ E 𝔅)) (s₀ : A.ArchimedeanGLProduct) : Prop where
  set : TwistedSetting A g S w s₀ fun i x => (l.ξ i x).trace
  latticeSmoothnessCondition : g.SmoothedCuspFormsBounded₃ S
  cusp : TestFunctionsCuspidal Z g
  existsSpectrumCorrespondence : ∀ M i I, IsHarm g w s₀ M i I → ∃ cor, CuspidalSpectrumCorrespondence Z g M i cor
end br
def GeneralLinearLatticeDatum : Prop := Soft → SimpleTraceFormula.AdelicGroupProperties → SimpleTraceFormula.SmoothedCuspFormsBounded₂ → SimpleTraceFormula.CuspidalModelComparison → SimpleTraceFormula.UnitaryComponentDeterminesModule → SimpleTraceFormula.AdelicToriProperties → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → BaseChangeAndInduction.Glob → RankinSelbergTheory.ArchimedeanComponentProperty → RankinSelbergTheory.H2 → Wt.W5 →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (l : AlgebraicWeight A),
    MatFr A Z → UnitaryLift.Unr E → 1 ≤ n → LG A.ArchimedeanGLProduct ∧ LG A.ArchimedeanUnitaryProduct ∧
    ∀ (A' ι κ δ : Type) [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
      [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ), GeneralLinearSymmetricSpaceData l.ξ S w →
      ∃ g s₀, GlobalLatticeDatum Z l S w g s₀
def ArchimedeanComponentReduction : Prop := Soft → FiniteLevelHarmonicStatement →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (l : AlgebraicWeight A),
    MatFr A Z → UnitaryLift.Unr E → 1 ≤ n → [LG A.ArchimedeanGLProduct] →
    ∀ (A' ι κ δ : Type) [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
      [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) g s₀,
      GeneralLinearSymmetricSpaceData l.ξ S w → ArchimedeanWeightProperties (fun i => l.a (A.φ i)) S w → GlobalLatticeDatum Z l S w g s₀ → ∀ M i I, IsHarm g w s₀ M i I →
      I * I = 1 → (∀ x, I * M.π x = M.π (star x)⁻¹ * I) → ∀ cor, CuspidalSpectrumCorrespondence Z g M i cor →
      ∃ m s, UnitsSideCuspidalDecomposition Z l.a M I m s ∧ (l.a = 0 → m ≤ 2 ^ ((2 * n + 1) * Fintype.card A.I))
end UnitaryBaseChange
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open SimpleTraceFormula
theorem hpM (hAUT : HarmonicModuleStatement) (hex : EulerPoincareExists) (hspec : EulerPoincareCasimirEigenvalue) (hid : EulerPoincareHomotopicToIdentity) (hdec : EulerPoincareDecomposition) (hlef : EulerPoincareLefschetz) (hGeo : Geo)
    (hEllipticOrbitsProper : EllipticOrbitsProper) (hREG : RegularVanishing) (hFLA : FiniteLevelHarmonicStatement) (hSoft : Soft) (hAM : AdelicMatchingOfLocalMatching) (hLM : InertPointwiseMatching) (hTS : SimpleTraceFormula.AdelicGroupProperties) (secondHypothesis : SimpleTraceFormula.SmoothedCuspFormsBounded₂)
    (hBRG : SimpleTraceFormula.CuspidalModelComparison) (hARC : SimpleTraceFormula.UnitaryComponentDeterminesModule) (hAP : SimpleTraceFormula.AdelicToriProperties) (hSCO : SimpleTraceFormula.SupercuspidalCoefficients) (hSMO : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (hSG : BaseChangeAndInduction.Glob) (hMS : RankinSelbergTheory.ArchimedeanComponentProperty)
    (hH2 : RankinSelbergTheory.H2) (hW5 : Wt.W5) (hSY : ∀ N, ExistsGeneralLinearSymmetricSpace N) (hGM : GeneralLinearLatticeDatum) (hHK : ArchimedeanComponentReduction)
    {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (l : AlgebraicWeight A)
    (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (q : MatFr A Z) :
    ∃ M I m s, UnitsSideCuspidalDecomposition Z l.a M I m s ∧ (l.a = 0 → m ≤ 2 ^ ((2 * n + 1) * Fintype.card A.I)) ∧
      ∀ c, Case Z A c → TrH Z l c M I := by
  obtain ⟨A', ι, κ, δ, _, _, _, _, _, _, _, _, _, S, w, hA, hW⟩ :=
    hSY (2 * n + 1) A.I l.d l.ξ (fun i => l.a (A.φ i)) fun i => l.hw i
  obtain ⟨lgH, lgG, hg⟩ := hGM hSoft hTS secondHypothesis hBRG hARC hAP hSMO hSG hMS hH2 hW5 E n 𝔅 A Z l q hE hn
  obtain ⟨g, s₀, hG⟩ := hg A' ι κ δ S w hA
  obtain ⟨-, -, lgHF, -, tdH, -, -, -, -, -⟩ := hSoft E 𝔅 (2 * n + 1) A (by omega)
  obtain ⟨M, i, I, hH, II, hint, htr⟩ := hAUT hex hspec hid hdec A.ArchimedeanGLProduct A' ι κ (FiniteAdelicUnits₃ E 𝔅) δ g S w tdH hG.latticeSmoothnessCondition hA.II s₀ _
    hG.set.th
  obtain ⟨cor, hbr⟩ := hG.existsSpectrumCorrespondence M i I hH
  obtain ⟨m, s, hP, hb⟩ := hHK hSoft hFLA E n 𝔅 A Z l q hE hn A' ι κ δ S w g s₀ hA hW hG M i I hH II hint cor hbr
  exact ⟨M, I, m, s, hP, hb, fun c hc => twisted_traceIdentity_of_kernel_trace Z hGeo hlef hSoft hEllipticOrbitsProper hREG hAM hLM hSCO hE hn l q c hc g S w s₀
    hG.set hG.cusp M I hH.hm II hint htr⟩
end UnitaryBaseChange
end
end
