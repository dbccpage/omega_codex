import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]

section TowerPlacesTopology

def GeometricFunctionFieldClauses (X : Cv K) (L : Type) [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
    (S : Set (HPlace (kF (K := K) p) L)) (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)) : Prop :=
  (∀ c : kF (K := K) p, algebraMap L (HE.Cl K) (algebraMap _ L c) = (c : HE.Cl K)) ∧
  (algebraMap L (HE.Cl K)).fieldRange = Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) ∧ IsFunField (kF (K := K) p) L ∧
  Algebra.IsAlgebraic L (HE.Cl K) ∧ S.Finite ∧ (∀ (w : ValuationSubring (HE.Cl K)) (V : HPlace (kF (K := K) p) L),
    w.comap (algebraMap L (HE.Cl K)) = V.1 → (V ∈ S ↔ ¬ Gd X.F X.S w)) ∧ (∀ g t, ((rs g t : twT _ L (HE.Cl K) l S) : HE.Cl K) = g.1 t) ∧
  (∀ g : X.G, rs g = 1 ↔ g.1 ∈ GeometricProLKernelSet p l X) ∧ (∀ σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S, ∃ g, ∀ t, rs g t = σ t) ∧
  (∀ (g : X.G) (n : ℕ), 1 ≤ n → (∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ n) → twFrob (p ^ n) (rs g)) ∧
  ∀ a : ℕ, X.IsAdmissibleCurve p a → twHypS S ∧ (∃ g : X.G, ∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ a) ∧ ∀ dg g₀, AreDegreesAndFrobeniusElements p X a dg g₀ → ∀ (g : X.G) (n : ℕ) (v : X.I), 1 ≤ n →
    (∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ (a * n)) → {V : HPlace (kF (K := K) p) L | CurveTraceFormula.phFix (rs g) V ∧ ∃ w : ValuationSubring (HE.Cl K),
      w.comap (algebraMap L (HE.Cl K)) = V.1 ∧ w.comap (algebraMap X.F (HE.Cl K)) = v.1}.ncard = if dg v ∣ n then dg v else 0

def TowerPlacesClause (X : Cv K) (L : Type) [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
    (S : Set (HPlace (kF (K := K) p) L)) (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)) : Prop :=
  ∀ a : ℕ, 1 ≤ a → (∀ c ∈ HE.kSet (K := K) p, c ∈ X.F ↔ c ^ p ^ a = c) →
  ∀ (v : ValuationSubring X.F) (d : ℕ), v ≠ ⊤ → Nat.card (IsLocalRing.ResidueField v) = p ^ (a * d) →
  ∀ (g : X.G) (n : ℕ), 1 ≤ n → (∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ (a * n)) →
    {V : HPlace (kF (K := K) p) L | CurveTraceFormula.phFix (rs g) V ∧ ∃ w : ValuationSubring (HE.Cl K),
      w.comap (algebraMap L (HE.Cl K)) = V.1 ∧ w.comap (algebraMap X.F (HE.Cl K)) = v}.ncard = if d ∣ n then d else 0

def TowerTopologyClause (X : Cv K) (L : Type) [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
    (S : Set (HPlace (kF (K := K) p) L)) (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)) : Prop :=
  (∀ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) →
    IsOpen {σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S | ∃ g : X.G, g.1 ∈ U ∧ g.1 ∈ HE.barPart p X.G ∧ ∀ t, rs g t = σ t}) ∧
  ∀ V : Subgroup (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S), IsOpen (V : Set (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S)) →
    ∃ U : Set (HE.GK K), IsOpen U ∧ ∀ g : X.G, g.1 ∈ HE.barPart p X.G →
      ((∃ σ ∈ V, ∀ t, rs g t = σ t) ↔ g.1 ∈ U)

end TowerPlacesTopology

def GeometricFunctionFieldTowerExists : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite →
  ∃ (L : Type) (_ : Field L) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L (HE.Cl K))
    (S : Set (HPlace (kF (K := K) p) L)) (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)),
    GeometricFunctionFieldClauses p l X L S rs ∧ TowerPlacesClause p l X L S rs ∧ TowerTopologyClause p l X L S rs

def TowerComparisonOfRefined : Prop := GeometricFunctionFieldTowerExists → Br

end AffineCurveCorrespondences
end G
end PadicSections
