import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.FrobeniusTraceStatement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums
open RationalSubfieldSection

variable {K : Type} [Field K] (p l : ℕ) [Fact l.Prime]

def TripodFamilyTraceConditions (Y : Cv K) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (x₁ x₂ : ℕ) (D : FourCuspKummerTowerData l Y)
    (ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l))
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
    [Module.Finite ℤ_[l] O] (ι : O →+* EllAdicAlgClosure l)
    (χ : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range D.S) →* Oˣ)
    (A : Y.G → Module.End O (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)))
    (e : (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)) →ₗ[O] (Fin 2 → O)) (κ : Y.G → EllAdicAlgClosure l) : Prop :=
  Function.Injective ι ∧
    (∀ d (ζ₁ ζ₂ : kF (K := K) p), d D.α = R1c l (ζ₁ : HE.Cl K) * D.α → d D.β = R1c l (ζ₂ : HE.Cl K) * D.β →
      ι (χ d : O) * (θ ζ₁ ^ x₁ * θ ζ₂ ^ x₂) = 1) ∧
    Function.Surjective e ∧ LinearMap.ker e = Submodule.torsion O _ ∧
      (∀ g z, ∃ z' : CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ), A g (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' ∧
          ∀ d d', twIsConj (D.s g) d d' → z'.1 d' = z.1 d) ∧
      (∀ w (g : Y.G) n, Gd Y.F Y.S w → HE.Fr p g.1 w n → κ g = (p : EllAdicAlgClosure l) ^ n) ∧
      ∀ g v, (ρ g).val.mulVec (fun i => ι (e v i)) = κ g • fun i => ι (e (A g v) i)

theorem tripodFamilyTraceConditions_of {Y : Cv K} {θ : kF (K := K) p →*₀ EllAdicAlgClosure l} {x₁ x₂ : ℕ} {D : FourCuspKummerTowerData l Y}
    {ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)} (h : R1H p l Y θ x₁ x₂ D ρ) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : Algebra ℤ_[l] O)
      (_ : Module.Finite ℤ_[l] O) (ι : O →+* EllAdicAlgClosure l)
      (χ : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range D.S) →* Oˣ)
      (A : Y.G → Module.End O (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)))
      (e : (CurveTraceFormula.Z1 (CharacterRankOneRepresentation χ) ⧸ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ)) →ₗ[O] (Fin 2 → O)) (κ : Y.G → EllAdicAlgClosure l),
      TripodFamilyTraceConditions p l Y θ x₁ x₂ D ρ O ι χ A e κ := by
  obtain ⟨O, i1, i2, i3, i4, i5, ι, χ, hι, hχ, A, e, κ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨O, i1, i2, i3, i4, i5, ι, χ, A, e, κ, hι, hχ, h1, h2, h3, h4, h5⟩

end AffineCurveCorrespondences
end G
end PadicSections
