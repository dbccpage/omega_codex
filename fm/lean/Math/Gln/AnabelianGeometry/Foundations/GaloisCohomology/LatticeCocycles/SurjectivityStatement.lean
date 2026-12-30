import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.StableLatticeStatement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def CocycleComparisonOnto : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (a : ℕ), X.IsAdmissibleCurve p a →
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
  ∀ y ∈ GeometricCocycles p l X W, ∃ (n : ℕ) (c : Fin n → EllAdicAlgClosure l) (z : Fin n → CurveTraceFormula.Z1 ρ),
    ∀ (g : X.G) (σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S), g.1 ∈ HE.barPart (K := K) p X.G → (∀ t, rs g t = σ t) →
      y g = ∑ i, c i • LatticeFormVector j P ((z i).1 σ)

def CocycleTraceComparisonOfOnto : Prop := CocycleComparisonOnto → CocycleTraceComparison

end AffineCurveCorrespondences
end G
end PadicSections
