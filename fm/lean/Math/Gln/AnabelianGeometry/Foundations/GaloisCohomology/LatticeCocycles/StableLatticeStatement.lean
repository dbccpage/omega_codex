import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def ExistsStableLattice : Prop := ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (m : Type) [Fintype m] [DecidableEq m] (W : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)),
  (∀ i k, Continuous fun g => (W g).val i k) →
  (∃ L : IntermediateField ℚ_[l] (EllAdicAlgClosure l), FiniteDimensional ℚ_[l] L ∧ ∀ g i k, (W g).val i k ∈ L) →
  ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : Algebra ℤ_[l] O)
    (_ : Module.Finite ℤ_[l] O) (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)),
    Function.Injective j ∧ (∀ (o : O) (c : ℕ), o ∈ Ideal.span {(l : O) ^ c} ↔ ‖j o‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c) ∧
    (∀ g i k, ∃ o : O, (P⁻¹ * W g * P).val i k = j o) ∧
    ∀ c : ℕ, ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ u ∈ U, ∀ i k, ∃ o ∈ Ideal.span {(l : O) ^ c},
      ((P⁻¹ * W u * P).val - 1) i k = j o

def LatticeFormVector {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (j : O →+* EllAdicAlgClosure l) {m : Type} [Fintype m] [DecidableEq m]
    (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (f : Module.Dual O (m → O)) : m → EllAdicAlgClosure l :=
  P.val.mulVec fun i => j (f (Pi.single i 1))

def CocycleTraceComparison : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (a : ℕ), X.IsAdmissibleCurve p a →
  ∀ (L : Type) (_ : Field L) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L (HE.Cl K))
    (S : Set (HPlace (kF (K := K) p) L)) (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)),
    GeometricFunctionFieldClauses p l X L S rs → TowerTopologyClause p l X L S rs →
  ∀ (m : Type) [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)), Rp p l X W →
  ∀ [FiniteDimensional (EllAdicAlgClosure l) (GeometricCocycles p l X W)]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (j : O →+* EllAdicAlgClosure l) (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)),
    Function.Injective j → (∀ (o : O) (c : ℕ), o ∈ Ideal.span {(l : O) ^ c} ↔ ‖j o‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c) →
  ∀ ρ : Representation O (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S) (m → O),
    (∀ (g : X.G) (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S), g.1 ∈ HE.barPart (K := K) p X.G → (∀ t, rs g t = σ t) →
      ∀ f, LatticeFormVector j P (CurveTraceFormula.dualRep ρ σ f) = (W g).val.mulVec (LatticeFormVector j P f)) →
  ∀ (g₀ : X.G) (Φ : (m → O) ≃ₗ[O] (m → O)), (∀ f, LatticeFormVector j P ((Φ.symm : (m → O) →ₗ[O] (m → O)).dualMap f) = (W g₀).val.mulVec (LatticeFormVector j P f)) →
  ∀ (T' : GeometricCocycles p l X W →ₗ[EllAdicAlgClosure l] GeometricCocycles p l X W), IsCocycleConjugation p l X W g₀ T' →
  ∀ [Module.Free O (CurveTraceFormula.Z1 ρ)] [Module.Finite O (CurveTraceFormula.Z1 ρ)] (TR : CurveTraceFormula.Z1 ρ →ₗ[O] CurveTraceFormula.Z1 ρ),
    (∀ z g g', twIsConj (rs g₀) g g' → (TR z).1 g' = (Φ.symm : (m → O) →ₗ[O] (m → O)).dualMap (z.1 g)) →
    LinearMap.trace (EllAdicAlgClosure l) _ T' = j (LinearMap.trace O _ TR)

def TraceFormulaOfLatticeComparison : Prop := GeometricFunctionFieldTowerExists → ExistsStableLattice → CocycleTraceComparison → TraceFormulaAsLSeries

end AffineCurveCorrespondences
end G
end PadicSections
