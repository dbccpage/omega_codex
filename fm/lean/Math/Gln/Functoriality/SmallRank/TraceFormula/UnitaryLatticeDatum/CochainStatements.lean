import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.TraceIdentity
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.Statements
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.Products
open scoped Matrix Topology Matrix.Norms.Operator
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open LocalHarmonicAnalysis
def KugaInequality : Prop := ∀ (G A ι κ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ) (δ : Type)
  [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ) (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar π c →
  (∃ x ∈ w.RelativeLieCochains π, x ≠ 0 ∧ ∀ p, S.SmV π (x p)) → c ≤ w.cas
def IsotypicCasimirEigenvalue : Prop := ∀ (G A ι κ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)
  (Y : SymplecticTransfer.URep G) (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar (ur Y) c →
  (⨆ T ∈ BoundedIntertwiners Y π (MonoidHom.id _), LinearMap.range T.toLinearMap).topologicalClosure = ⊤ → S.CasimirActsByScalar π c
def ProductCochainNonvanishing : Prop := ∀ (I : Type) [Fintype I] [LinearOrder I] (G A ι κ : I → Type) [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)] [∀ i, NormedRing (A i)]
  [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)] [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)]
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [MeasurableSpace (∀ i, G i)] [BorelSpace (∀ i, G i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hS : ∀ i, (S i).s = s)
  (δ : I → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (S i).CoefficientSystem (δ i)) (X : SymplecticTransfer.URep (∀ i, G i))
  (Y : ∀ i, SymplecticTransfer.URep (G i)), (ur X).IrrSub ⊤ → (∀ i, (ur (Y i)).IrrSub ⊤) →
  (∀ i, (⨆ T ∈ BoundedIntertwiners (Y i) ((ur X).comp (MonoidHom.mulSingle G i) (continuous_mulSingle (A := G) i)) (MonoidHom.id _),
    LinearMap.range T.toLinearMap).topologicalClosure = ⊤) →
  (∀ i, ∃ x ∈ (w i).RelativeLieCochains (ur (Y i)), x ≠ 0 ∧ ∀ p, (S i).SmV (ur (Y i)) (x p)) →
  ∃ x ∈ (Sym.CoefficientSystem.pi S s hs hS w).RelativeLieCochains (ur X), x ≠ 0 ∧ ∀ p, (Sym.pi S s hs hS).SmV (ur X) (x p)
end UnitaryBaseChange
