import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.TwistingAutomorphism
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.Statements
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AutomorphicRepresentationsGL (GA Cusp)
open SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.MatrixLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (d : LatticeDatumChoices₂ A Z)
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
abbrev LatticeDatumChoices₂.Zs (Pi : Cusp E (Fin (2 * n + 1))) : Submodule ℂ d.g.π.E := LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (d.hD d.μ)) Pi.1
def LatticeDatumChoices₂.cor (Zs : Submodule ℂ d.g.π.E) (Pi : Cusp E (Fin (2 * n + 1))) : Prop := Triv (Real.log 2) Pi ∧ Zs = d.Zs Pi
def HasBoundedSmoothedCuspForms (S : Sym A.ArchimedeanGLProduct A' ι κ) : Prop :=
  (∃ L : (A.I → Fin (2 * n + 1) → Fin (2 * n + 1) → ℂ) → A', ContDiff ℝ (⊤ : ℕ∞) L ∧ ∀ x, S.r x = L fun i a b => (x i).val a b) →
  d.g.SmoothedCuspFormsBounded₃ S
def ClCusp : Prop := TestFunctionsCuspidal Z d.g
def ClTriv : Prop := ∀ Pi : Cusp E (Fin (2 * n + 1)), Pi.Unitary → IsConjugateSelfDual₂ Pi → Triv (Real.log 2) Pi
def ClTh : Prop := SimpleTraceFormula.CuspidalModelComparison → ∀ I₀, IsCompositionOperator d.g.𝒩 d.g.hD d.g.θ I₀ → ∀ Pi, Triv (Real.log 2) Pi →
  ((∀ z ∈ d.Zs Pi, I₀ z ∈ d.Zs Pi) ↔ IsConjugateSelfDual₂ Pi)
section harm
variable {S : Sym A.ArchimedeanGLProduct A' ι κ} (w : S.CoefficientSystem δ) {s₀ : A.ArchimedeanGLProduct} {M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E 𝔅)}
  {i : M.Y →ₗ[ℂ] (Finset ι × δ → d.g.π.E)} {I : Module.End ℂ M.Y}
def ClLoc (hM : IsHarm d.g w s₀ M i I) : Prop := SimpleTraceFormula.CuspidalModelComparison → BaseChangeAndInduction.Glob → ∀ Pi, Triv (Real.log 2) Pi → ∀ N, IsIrreducibleSubrepresentation M N →
  EmbedsInCochains₃ d.g M i N (d.Zs Pi) → HasCuspFormFiniteComponents Z M N Pi
def ClRel (hM : IsHarm d.g w s₀ M i I) : Prop := ∀ Pi Pi' : Cusp E (Fin (2 * n + 1)), ∀ N, IsIrreducibleSubrepresentation M N → HasCuspFormFiniteComponents Z M N Pi → HasCuspFormFiniteComponents Z M N Pi' →
  ∀ v, AutomorphicRepresentationsGL.IsIsomorphicRep (Pi.loc v) (Pi'.loc v)
end harm
def ClInf : Prop := SimpleTraceFormula.CuspidalModelComparison → SimpleTraceFormula.UnitaryComponentDeterminesModule → RankinSelbergTheory.ArchimedeanComponentProperty → ∀ Pi, Triv (Real.log 2) Pi → ∀ X : SymplecticTransfer.URep A.ArchimedeanGLProduct, IsArchComponent d.g X (d.Zs Pi) → ∀ j Y, OccursAlongFactor₂ X j Y →
  ∀ u₀ ≠ 0, ∀ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ → Pi.inf (A.φ j) = AutomorphicRepresentationsGL.pz φ ∧
    Pi.inf (ComplexEmbedding.conjugate (A.φ j)) = AutomorphicRepresentationsGL.antiholomorphicExponents φ ∧ ∀ p ∈ φ, |p.2.re| < 1 / 2
def ArchFactorHasLanglandsParameters : Prop := SimpleTraceFormula.CuspidalModelComparison → SimpleTraceFormula.UnitaryComponentDeterminesModule → ∀ Pi, Triv (Real.log 2) Pi → ∀ X : SymplecticTransfer.URep A.ArchimedeanGLProduct, IsArchComponent d.g X (d.Zs Pi) → ∀ j, ∃ Y, OccursAlongFactor₂ X j Y ∧
  ∃ u₀, u₀ ≠ 0 ∧ ∃ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ
def ClSame : Prop := SimpleTraceFormula.CuspidalModelComparison → SimpleTraceFormula.UnitaryComponentDeterminesModule → RankinSelbergTheory.H2 → Wt.W5 → ∀ Pi Pi' (a : EmbeddingWeights E n), Triv (Real.log 2) Pi → Triv (Real.log 2) Pi' → Pi.Wt a →
  Pi'.Wt a → ∀ X, IsArchComponent d.g X (d.Zs Pi) → IsArchComponent d.g X (d.Zs Pi')
end UnitaryBaseChange.MatrixLatticeDatum
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AutomorphicRepresentationsGL (GA Cusp)
open SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.MatrixLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (d : LatticeDatumChoices₂ A Z)
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
theorem twistedSetting_of_generalLinearSymmetricSpace (l : AlgebraicWeight A) (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) (hA : GeneralLinearSymmetricSpaceData l.ξ S w) :
    TwistedSetting A d.g S w (s0 A) fun i x => (l.ξ i x).trace where
  mem x := mem_G d.q (Nat.succ_pos _) x
  s i := rfl
  th := by
    refine ⟨fun x => Prod.ext (funext fun i => ?_) (twistingAut_finite d.q d.hS x), (hA.K _).2 fun i => ?_, funext fun i => ?_⟩
    · have h : S.θ (eI A d.q.gi x.1) i = (star (eI A d.q.gi x.1 i))⁻¹ := Units.ext (hA.θ _ i)
      show eI A d.q.gi (thH d.q x).1 i = s0 A i * S.θ (eI A d.q.gi x.1) i * (s0 A i)⁻¹
      rw [twistingAut_infinite, h]
    · have := congrArg Units.val (s0_star A i)
      have e : (s0 A i).valᴴ = (s0 A i).val := this
      rw [e]; exact (s0 A i).val_inv
    · exact Units.ext (s0 A i).val_inv
  K := hA.K
  θ := hA.θ
  ell := hA.ell
  cls i x y := by simp only [map_mul]; exact Matrix.trace_mul_comm _ _
  tr := hA.tr
end UnitaryBaseChange.MatrixLatticeDatum
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AutomorphicRepresentationsGL (GA Cusp)
open SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.MatrixLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅}
theorem locallyCompact_archLinearGroup (A : Arc (E := E) 𝔅 (2 * n + 1)) : LG A.ArchimedeanGLProduct := { toBorelSpace := ⟨rfl⟩ }
theorem locallyCompact_archUnitaryGroup (A : Arc (E := E) 𝔅 (2 * n + 1)) : LG A.ArchimedeanUnitaryProduct :=
  haveI : ∀ i, LocallyCompactSpace (UnitaryWhittaker.UC (A.S i)) := fun i => IsClosed.locallyCompactSpace
    (isClosed_eq ((Units.continuous_val.mul continuous_const).mul Units.continuous_val.matrix_conjTranspose) continuous_const)
  { toBorelSpace := ⟨rfl⟩ }
theorem nonempty_latticeDatum_of_matrixFrame (hSoft : Soft) (hT : SimpleTraceFormula.AdelicGroupProperties) (hM : SimpleTraceFormula.SmoothedCuspFormsBounded₂) (q : MatFr A Z) : Nonempty (LatticeDatumChoices₂ A Z) := by
  have hS := hT E (2 * n + 1)
  obtain ⟨-, -, lgF, -, -, -, -, -, -, -⟩ := hSoft E 𝔅 (2 * n + 1) A (Nat.succ_pos _)
  have lgH := locallyCompact_archLinearGroup A
  have lgI := hS.lgI
  have hI := hS.uhI Measure.haar inferInstance
  have lgGF := hS.lgF
  let ν : Measure (SimpleTraceFormula.GF E (2 * n + 1)) := Measure.haar
  have hν : IsTwoSidedHaarMeasure ν := hS.uhF ν inferInstance
  let μ0 : Measure (GA E (Fin (2 * n + 1))) := Measure.haar
  obtain ⟨D, hD, -⟩ := Soft.fd_fin (Nat.succ_pos (2 * n)) _ LatticeDatumChoices₂.two_pos μ0
  exact ⟨{ q := q, hS := hS, secondHypothesis := hM, lgH := lgH, lgF := lgF, μG := (Measure.haar : Measure (ArchimedeanGL₄ E (2 * n + 1))).map (eI A q.gi), μf := ν.map q.e.symm, hG := unimodularHaar_map _ _,
           hf := unimodularHaar_map q.e.symm ν, D := D, hD := hD }⟩
section br
variable (d : LatticeDatumChoices₂ A Z) {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] {S : Sym A.ArchimedeanGLProduct A' ι κ} (w : S.CoefficientSystem δ) {s₀ : A.ArchimedeanGLProduct} {M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E 𝔅)}
  {i : M.Y →ₗ[ℂ] (Finset ι × δ → d.g.π.E)} {I : Module.End ℂ M.Y}
theorem matrixLatticeDatum_of_pieces (hB : SimpleTraceFormula.CuspidalModelComparison) (hA : SimpleTraceFormula.UnitaryComponentDeterminesModule) (hG : BaseChangeAndInduction.Glob) (hMS : RankinSelbergTheory.ArchimedeanComponentProperty) (hH : RankinSelbergTheory.H2) (h5 : Wt.W5)
    (hs : ∀ Pi Pi' : Cusp E (Fin (2 * n + 1)), Pi.Unitary → Pi'.Unitary → (∀ v, AutomorphicRepresentationsGL.IsIsomorphicRep (Pi.loc v) (Pi'.loc v)) → Pi = Pi')
    (c1 : ClTriv (n := n) (E := E)) (c2 : ClTh d) (hM : IsHarm d.g w s₀ M i I)
    (c3 : ClLoc d w hM) (c4 : ClRel d w hM) (c5 : ClInf d) (c6 : ArchFactorHasLanglandsParameters d) (c7 : ClSame d) : CuspidalSpectrumCorrespondence Z d.g M i d.cor := by
  have b := hB E (2 * n + 1) (Real.log 2) d.μ d.D (d.hD _) (Nat.succ_pos _) LatticeDatumChoices₂.two_pos
  obtain ⟨-, b2, b3, b4, -, b6, -, -, -⟩ := b
  have un : ∀ Zs Pi, d.cor Zs Pi → Pi.Unitary := fun Zs Pi h => b2 Pi h.1
  have ex : ∀ Zs, d.g.π.IrrSub Zs → ∃ Pi, d.cor Zs Pi := fun Zs h => (b3 Zs).1 h
  refine { ex := ex, irr := ?_, fn := ?_, inj := ?_, surj := ?_, loc := ?_, smo := ?_, inf := ?_, same := ?_, occ := ?_, orth := b6,
           rel := ?_, θ := ?_ }
  · exact fun Zs Pi h => ⟨(b3 Zs).2 ⟨Pi, h⟩, un _ _ h⟩
  · rintro Zs Pi Pi' ⟨t, rfl⟩ ⟨t', e⟩
    exact b4 _ _ t t' e
  · rintro Zs Zs' Pi ⟨t, rfl⟩ ⟨t', rfl⟩
    rfl
  · exact fun Pi u c => ⟨d.Zs Pi, c1 Pi u c, rfl⟩
  · rintro Zs Pi ⟨t, rfl⟩ N hN hE
    exact c3 hB hG Pi t N hN hE
  · intro Zs Zs' h h' N hN hE hE'
    obtain ⟨Pi, t, rfl⟩ := ex _ h
    obtain ⟨Pi', t', rfl⟩ := ex _ h'
    have r := c3 hB hG Pi t N hN hE
    have r' := c3 hB hG Pi' t' N hN hE'
    rw [hs Pi Pi' (b2 Pi t) (b2 Pi' t') (c4 Pi Pi' N hN r r')]
  · rintro Zs Pi ⟨t, rfl⟩ X hX j Y hY u₀ hu φ hφ
    exact c5 hB hA hMS Pi t X hX j Y hY u₀ hu φ hφ
  · rintro Zs Zs' Pi Pi' a ⟨t, rfl⟩ ⟨t', rfl⟩ hw hw' X hX
    exact c7 hB hA hH h5 Pi Pi' a t t' hw hw' X hX
  · rintro Zs Pi ⟨t, rfl⟩ X hX j
    exact c6 hB hA Pi t X hX j
  · rintro Zs Pi ⟨t, rfl⟩ N hN hE Pi' u' r
    exact (hs Pi Pi' (b2 Pi t) u' (c4 Pi Pi' N hN (c3 hB hG Pi t N hN hE) r)).symm
  · rintro I₀ hI Zs Pi ⟨t, rfl⟩
    exact c2 hB I₀ hI Pi t
theorem latticeDatum_of_weight (l : AlgebraicWeight A) (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) (hA : GeneralLinearSymmetricSpaceData l.ξ S w) (hsm : d.g.SmoothedCuspFormsBounded₃ S) (hcu : TestFunctionsCuspidal Z d.g)
    (hbr : ∀ M i I, IsHarm d.g w (s0 A) M i I → ∃ cor, CuspidalSpectrumCorrespondence Z d.g M i cor) : GlobalLatticeDatum Z l S w d.g (s0 A) :=
  ⟨twistedSetting_of_generalLinearSymmetricSpace d l S w hA, hsm, hcu, hbr⟩
end br
end UnitaryBaseChange.MatrixLatticeDatum
end
end
