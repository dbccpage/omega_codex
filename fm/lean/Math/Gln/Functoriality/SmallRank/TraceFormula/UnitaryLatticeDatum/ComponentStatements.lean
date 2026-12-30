import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.HaarSplitting
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory
open UnitaryLift (OddFormMatrix)
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open LocalHarmonicAnalysis SimpleTraceFormula
def IsotypicAlongFactors : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1))
  [LG A.ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))] (ι κ : Type) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  (S : Sym A.ArchimedeanUnitaryProduct (A.I → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) ι κ) (g : Glob A.ArchimedeanUnitaryProduct (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))),
  (∀ x i, S.r x i = (x i).1.val) → g.SmoothedCuspFormsBounded₃ S → HasCompactOpenSubgroupBasis (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E)) →
  ∀ Zs (X : SymplecticTransfer.URep A.ArchimedeanUnitaryProduct), g.π.IrrSub Zs → IsArchComponent g X Zs → ∀ j, ∃ Y, IsIrreducibleUnitaryRep Y ∧ IsIsotypicOnFactor X j Y
def TestFunctionsCuspidalAlongRadicals : Prop := Soft → SimpleTraceFormula.AdelicGroupProperties → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
  (A : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1)) (Z : Fr E n (MatrixAlgebraWithInvolution₂ n E)) (q : MatFr A Z) (c : A.I → GL (Fin (2 * n + 1)) ℂ)
  (hc : ∀ i, (c i).valᴴ * (c i).val = 1) (hS : ∀ i, A.S i = (c i).val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((c i)⁻¹).val)
  [LG A.ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E))] (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumG E n)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumG E n)),
  UnitaryLift.Unr E → 1 ≤ n → (∀ v hv x, (Z.pr v hv x).val.m = (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val).map (UnitaryLift.prf v)) →
  UnitaryTraceIdentity.UnitaryTestFunctionsCuspidal Z (LatticeDatumSpectrum.gU c hc hS m hM hDc)
end UnitaryBaseChange
