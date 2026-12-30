import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure

noncomputable section

namespace PadicSections
namespace G
namespace ConstantCompositumTower

open B HR AffineCurveCorrespondences

variable {K : Type} [Field K] (p l : ℕ)

def CompositumWithConstants₂ (F : IntermediateField K (HE.Cl K)) : Subfield (HE.Cl K) :=
  Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)

theorem constantField_le_compositum (F : IntermediateField K (HE.Cl K)) : kF (K := K) p ≤ CompositumWithConstants₂ p F :=
  Subfield.closure_mono Set.subset_union_right

instance algebra_constants_compositum (F : IntermediateField K (HE.Cl K)) : Algebra (kF (K := K) p) (CompositumWithConstants₂ p F) :=
  (Subfield.inclusion (constantField_le_compositum p F)).toAlgebra

def PlacesOverExcludedSet (X : Cv K) : Set (HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F)) :=
  {V | ∃ w : ValuationSubring (HE.Cl K), w.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)) = V.1 ∧
    w.comap (algebraMap X.F (HE.Cl K)) ∈ X.S}

abbrev ProLTowerField (X : Cv K) : IntermediateField (CompositumWithConstants₂ p X.F) (HE.Cl K) :=
  twT (kF (K := K) p) (CompositumWithConstants₂ p X.F) (HE.Cl K) l (PlacesOverExcludedSet p X)

def Stab (X : Cv K) : Prop := ∀ g : X.G, ∀ t ∈ ProLTowerField p l X, g.1 t ∈ ProLTowerField p l X

def act (X : Cv K) (h : Stab p l X) (g : X.G) : RingAut (ProLTowerField p l X) where
  toFun t := ⟨g.1 t, h g t t.2⟩
  invFun t := ⟨g.1⁻¹ t, h g⁻¹ t t.2⟩
  left_inv t := Subtype.ext (by simp)
  right_inv t := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

def rs (X : Cv K) (h : Stab p l X) : X.G →* RingAut (ProLTowerField p l X) where
  toFun := act p l X h
  map_one' := by ext t; rfl
  map_mul' a b := by ext t; rfl

theorem coe_towerRestriction_apply (X : Cv K) (h : Stab p l X) (g : X.G) (t : ProLTowerField p l X) :
    ((rs p l X h g t : ProLTowerField p l X) : HE.Cl K) = g.1 t := rfl

end ConstantCompositumTower
end G
end PadicSections

namespace PadicSections
namespace G
namespace ConstantCompositumTower

open B HR AffineCurveCorrespondences

def TowerStable : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite → Stab p l X

def PFun : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F →
  IsFunField (kF (K := K) p) (CompositumWithConstants₂ p X.F)

def PlacesOverExcludedFinite : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite → (PlacesOverExcludedSet p X).Finite

def TowerRestrictionKernel₃ : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite →
  ∀ (h : Stab p l X) (g : X.G), rs p l X h g = 1 ↔ g.1 ∈ GeometricProLKernelSet p l X

def TowerRestrictionSurjective₂ : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite →
  ∀ (h : Stab p l X) (σ : towerGaloisGroup₂ (kF (K := K) p) (CompositumWithConstants₂ p X.F) (HE.Cl K) l (PlacesOverExcludedSet p X)), ∃ g, ∀ t, rs p l X h g t = σ t

def TowerFrobeniusElements : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite →
  ∀ (h : Stab p l X) (g : X.G) (n : ℕ), 1 ≤ n → (∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ n) →
    twFrob (p ^ n) (rs p l X h g)

def TowerExcludedSetHypothesis : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (a : ℕ), X.IsAdmissibleCurve p a → twHypS (PlacesOverExcludedSet p X)

def PLift : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (a : ℕ), X.IsAdmissibleCurve p a →
  ∃ g : X.G, ∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ a

def PCount : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (a : ℕ), X.IsAdmissibleCurve p a → ∀ (h : Stab p l X) dg g₀, AreDegreesAndFrobeniusElements p X a dg g₀ →
  ∀ (g : X.G) (n : ℕ) (v : X.I), 1 ≤ n → (∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ (a * n)) →
    {V : HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F) | CurveTraceFormula.phFix (rs p l X h g) V ∧ ∃ w : ValuationSubring (HE.Cl K),
      w.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)) = V.1 ∧ w.comap (algebraMap X.F (HE.Cl K)) = v.1}.ncard =
      if dg v ∣ n then dg v else 0

end ConstantCompositumTower
end G
end PadicSections
