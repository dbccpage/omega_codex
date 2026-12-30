import Gln.AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.Defs

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
def Cu.tl {k : Type} [Field k] {n : ℕ} (X : Cu k (n + 1)) : Cu k n := { L := X.L, A := X.A, S := Fin.tail X.S }
end
end LabelledCurveModuli
namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section
def HurwitzSetFiniteUnion : Prop := ∀ (l n : ℕ) (τ : TestDatum l n), l.Prime → ∃ (ι : Type) (_ : Fintype ι) (τ' : ι → TestDatum l (n + 1)), (∀ ν, (τ' ν).b = τ.b ∧ (τ' ν).r ≤ τ.r) ∧
  ∀ p g : ℕ, p.Prime → p ≠ l → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p], PadicSections.V.IsAlgebraicOverFiniteField k → ∀ X : Cu k (n + 1),
  IsHyperbolicCurveData k X.L X.A g X.S → ∀ d φ ζ, 1 ≤ d → X.IsFrobeniusOfExponent₂ (p ^ d) φ → IsPrimitiveRoot ζ (l ^ τ.b) → ζ ^ p ^ d = ζ →
    cnt X.tl τ ζ φ = ∑ ν, cnt X (τ' ν) ζ φ ∧ ∀ ω z, ω ^ l ^ τ.b = 1 → IsHurwitzOrbitEulerProduct X.tl τ ζ ω φ z →
      ∃ z' : ι → PowerSeries k, (∀ ν, IsHurwitzOrbitEulerProduct X (τ' ν) ζ ω φ (z' ν)) ∧ z = ∏ ν, z' ν
def Fgt : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
  IsFunField ka K → ∀ (Β : BadPlacesBaseData p K) (X : ValuationSubring K → Cu (kF (K := K) p) (n + 1)) ph, Β.OKd l → Loc Β X ph g →
    (A0 Β X ph l → A0 Β (fun v => (X v).tl) ph l) ∧ (Mod Β X ph l → Mod Β (fun v => (X v).tl) ph l)
def HasNoAutomorphisms {k : Type} [Field k] {n : ℕ} (X : Cu k n) : Prop := ∀ θ : X.L ≃+* X.L, IsLabelledHomOver X X (RingHom.id k) θ → θ = RingEquiv.refl _
def RigidCurveDescent : Prop := ForAllMarkedCurveSystems fun _ l g _ _ _ Β X ph => (∀ v ∉ Β.S₀, HasNoAutomorphisms (X v)) → ExistsCurveWithGoodReductions Β X l g → ExistsReducingCurve Β X ph l g
def ActionAndFrobeniusStatement : Prop := ForAllMarkedCurveSystems fun _ l g n K _ Β X ph => ∀ (Y : Cu (HE.Cl K) n) mA, IsHyperbolicCurveData _ Y.L Y.A g Y.S → CurveWithGaloisAction.IsCompatibleGaloisAction Y.S mA →
  Red Β X ph l g True Y mA → A0 Β X ph l ∧ Mod Β X ph l

end
end AdditionalMarkingTuples
end G
end PadicSections
