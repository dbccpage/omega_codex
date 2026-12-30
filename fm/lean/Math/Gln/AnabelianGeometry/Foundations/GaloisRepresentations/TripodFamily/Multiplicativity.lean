import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Conditions

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums
open RationalSubfieldSection

def LiftsActMultiplicatively : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a b x₁ x₂ : ℕ) (y : HE.Cl K) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l),
  Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → Function.Injective θ → l ^ b ∣ p ^ a - 1 → ¬ l ^ b ∣ x₁ → ¬ l ^ b ∣ x₂ →
  ∀ (D : FourCuspKummerTowerData l Y) (ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)), IsFourCuspKummerTower l Y y (l ^ b) D →
  (∀ w, Gd Y.F Y.S w → FourCuspLineGoodReduction l D w) →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (ι : O →+* EllAdicAlgClosure l) (χ : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range D.S) →* Oˣ)
    (A : Y.G → Module.End O (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)))
    (e : (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)) →ₗ[O] (Fin 2 → O)) (κ : Y.G → EllAdicAlgClosure l),
    TripodFamilyTraceConditions p l Y θ x₁ x₂ D ρ O ι χ A e κ →
    ∀ (g h : Y.G) v, e (A (g * h) v) = e (A g (A h v))

def InertiaTrivialOnCohomologyModTorsion : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a b x₁ x₂ : ℕ) (y : HE.Cl K) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l),
  Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → Function.Injective θ → l ^ b ∣ p ^ a - 1 → ¬ l ^ b ∣ x₁ → ¬ l ^ b ∣ x₂ →
  ∀ (D : FourCuspKummerTowerData l Y) (ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)), IsFourCuspKummerTower l Y y (l ^ b) D →
  (∀ w, Gd Y.F Y.S w → FourCuspLineGoodReduction l D w) →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (ι : O →+* EllAdicAlgClosure l) (χ : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range D.S) →* Oˣ)
    (A : Y.G → Module.End O (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)))
    (e : (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)) →ₗ[O] (Fin 2 → O)) (κ : Y.G → EllAdicAlgClosure l),
    TripodFamilyTraceConditions p l Y θ x₁ x₂ D ρ O ι χ A e κ →
    ∀ w, Gd Y.F Y.S w → ∀ i : Y.G, HE.InertAt i.1 w → ∀ v, e (A i v) = e v

def ExistsFrobeniusAtGoodPlace : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ), Y.IsAdmissibleCurve p a →
  ∀ w, Gd Y.F Y.S w → ∃ (g : Y.G) (n : ℕ), HE.Fr p g.1 w n

def ScaledCohomologyTraceEqNegCharSum : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a b x₁ x₂ : ℕ) (y : HE.Cl K) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l),
  Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → Function.Injective θ → l ^ b ∣ p ^ a - 1 → ¬ l ^ b ∣ x₁ → ¬ l ^ b ∣ x₂ →
  ∀ (D : FourCuspKummerTowerData l Y) (ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)), IsFourCuspKummerTower l Y y (l ^ b) D →
  (∀ w, Gd Y.F Y.S w → FourCuspLineGoodReduction l D w) →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (ι : O →+* EllAdicAlgClosure l) (χ : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range D.S) →* Oˣ)
    (A : Y.G → Module.End O (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)))
    (e : (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)) →ₗ[O] (Fin 2 → O)) (κ : Y.G → EllAdicAlgClosure l),
    TripodFamilyTraceConditions p l Y θ x₁ x₂ D ρ O ι χ A e κ →
    ∀ w (g : Y.G) (n : ℕ) (y₀ : kF (K := K) p), Gd Y.F Y.S w → HE.Fr p g.1 w n →
      w.valuation (y - (y₀ : HE.Cl K)) < 1 →
    ∀ M : Matrix (Fin 2) (Fin 2) O, (∀ v, M.mulVec (e v) = e (A g v)) →
      (p : EllAdicAlgClosure l) ^ n * ι M.trace =
        -∑ᶠ z ∈ {z : kF (K := K) p | z ^ p ^ n = z}, θ (z ^ x₁ * ((z - 1) / (z - y₀)) ^ x₂) ^ ((p ^ n - 1) / l ^ b)

end AffineCurveCorrespondences
end G
end PadicSections
