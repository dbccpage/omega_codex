import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.PicardTorsion
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def IsKloostermanGenericCurve {F : Type} [Field F] [Fintype F] (c d : F) {Y : Type} [Field Y]
    [Algebra (RatFuncClosure F) Y] (z y : Y) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)) (io : Y ≃ₐ[RatFuncClosure F] Y) : Prop :=
  IsFunField (RatFuncClosure F) Y ∧ (∃ g : ℕ, IsGenus (RatFuncClosure F) Y g) ∧ z ≠ 0 ∧
  y ^ 2 + y = z ^ 21 + (algebraMap (RatFuncClosure F) Y
    (algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F)) / z) ^ 21 ∧
  (∀ a : Y, a ∈ IntermediateField.adjoin (RatFuncClosure F) ({z, y} : Set Y)) ∧
  (∀ g c', σ g (algebraMap (RatFuncClosure F) Y c') = algebraMap (RatFuncClosure F) Y (g c')) ∧
  (∀ g, σ g z = z ∧ σ g y = y) ∧
  (∀ g h x, σ g (κ h x) = κ h (σ g x)) ∧ (∀ g x, σ g (io x) = io (σ g x)) ∧
  (∀ h : ShiftScaleGroup 2 F, κ h z = algebraMap (RatFuncClosure F) Y (algebraMap F (RatFuncClosure F) ((h.2 : F) ^ 3)) * z ∧
    κ h y = y + ((Multiplicative.toAdd h.1).val : Y)) ∧
  (∀ h x, io (κ h x) = κ (h.1, h.2⁻¹) (io x)) ∧
  io z = algebraMap (RatFuncClosure F) Y
    (algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F)) / z ∧ io y = y

def IsKloostermanFibre {F : Type} [Field F] [Fintype F] (a₀ : F) {Y : Type} [Field Y]
    [Algebra (AlgebraicClosure F) Y] (z y : Y)
    (κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[AlgebraicClosure F] Y)) : Prop :=
  IsFunField (AlgebraicClosure F) Y ∧ (∃ g : ℕ, IsGenus (AlgebraicClosure F) Y g) ∧ z ≠ 0 ∧
  y ^ 2 + y = z ^ 21 + (algebraMap (AlgebraicClosure F) Y (algebraMap F _ a₀) / z) ^ 21 ∧
  (∀ a : Y, a ∈ IntermediateField.adjoin (AlgebraicClosure F) ({z, y} : Set Y)) ∧
  ∀ h : ShiftScaleGroup 2 F,
    κ h z = algebraMap (AlgebraicClosure F) Y (algebraMap F _ ((h.2 : F) ^ 3)) * z ∧
    κ h y = y + ((Multiplicative.toAdd h.1).val : Y)

def KloostermanGenericCurveExists : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 → ∀ c d : F, d ≠ 0 →
  ∃ (Y : Type) (_ : Field Y) (_ : Algebra (RatFuncClosure F) Y) (z y : Y)
    (σ : HE.GK (RatFunc F) →* RingAut Y) (κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y))
    (io : Y ≃ₐ[RatFuncClosure F] Y), IsKloostermanGenericCurve c d z y σ κ io

theorem isKloostermanGenericCurve_sig {F : Type} [Field F] [Fintype F] {c d : F} {Y : Type} [Field Y]
    [Algebra (RatFuncClosure F) Y] {z y : Y} {σ : HE.GK (RatFunc F) →* RingAut Y}
    {κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)} {io : Y ≃ₐ[RatFuncClosure F] Y}
    (hG : IsKloostermanGenericCurve c d z y σ κ io) :
    ∀ g c', σ g (algebraMap (RatFuncClosure F) Y c') = algebraMap (RatFuncClosure F) Y (g c') :=
  hG.2.2.2.2.2.1

def KloostermanGoodReduction : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 → ∀ c d : F, d ≠ 0 →
  ∀ (Y : Type) [Field Y] [Algebra (RatFuncClosure F) Y] (z y : Y) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)) (io : Y ≃ₐ[RatFuncClosure F] Y)
    (hG : IsKloostermanGenericCurve c d z y σ κ io), ∀ t₀ : F, c + d * t₀ ≠ 0 →
  ∃ (Y₀ : Type) (_ : Field Y₀) (_ : Algebra (AlgebraicClosure F) Y₀) (z₀ y₀ : Y₀)
    (κ₀ : ShiftScaleGroup 2 F →* (Y₀ ≃ₐ[AlgebraicClosure F] Y₀)), IsKloostermanFibre (c + d * t₀) z₀ y₀ κ₀ ∧
  (∃ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ ∧
    w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1) ∧
  ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
    w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
    ∀ n : ℕ, 1 ≤ n → ∃ φ : Pic0Tors (RatFuncClosure F) Y (l ^ n) ≃+ Pic0Tors (AlgebraicClosure F) Y₀ (l ^ n),
      (∀ h x, φ (Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ h)) (l ^ n) x) =
        Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ₀ h)) (l ^ n) (φ x)) ∧
      ∀ g, HE.FrobAt g w → ∃ s : ConstantPreservingAut₃ (AlgebraicClosure F) Y₀, IsFibreFrobenius z₀ y₀ s ∧
        ∀ x, φ (Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) (l ^ n) x) =
          Pic0Tors.push placeDegreeAutInvariant_holds.{0} s (l ^ n) (φ x)

def KloostermanInertiaFixesTrace : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 → ∀ c d : F, d ≠ 0 →
  ∀ (Y : Type) [Field Y] [Algebra (RatFuncClosure F) Y] (z y : Y) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)) (io : Y ≃ₐ[RatFuncClosure F] Y)
    (hG : IsKloostermanGenericCurve c d z y σ κ io),
  ∀ n : ℕ, ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
    ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) → ∀ g, HE.InertAt g w → ∀ x : Pic0Tors (RatFuncClosure F) Y (l ^ n),
      Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) (l ^ n)
          (x + Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv io) (l ^ n) x) =
        x + Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv io) (l ^ n) x

def KloostermanOpenStabilizer : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 → ∀ c d : F, d ≠ 0 →
  ∀ (Y : Type) [Field Y] [Algebra (RatFuncClosure F) Y] (z y : Y) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)) (io : Y ≃ₐ[RatFuncClosure F] Y)
    (hG : IsKloostermanGenericCurve c d z y σ κ io),
  ∀ n : ℕ, ∀ x : Pic0Tors (RatFuncClosure F) Y (l ^ n), IsOpen {g : HE.GK (RatFunc F) |
      Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) (l ^ n) x = x}

def KloostermanFixedPlaces : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 → ∀ a₀ : F, a₀ ≠ 0 →
  ∀ (Y₀ : Type) [Field Y₀] [Algebra (AlgebraicClosure F) Y₀] (z₀ y₀ : Y₀)
    (κ₀ : ShiftScaleGroup 2 F →* (Y₀ ≃ₐ[AlgebraicClosure F] Y₀)), IsKloostermanFibre a₀ z₀ y₀ κ₀ →
  ∀ s : ConstantPreservingAut₃ (AlgebraicClosure F) Y₀, IsFibreFrobenius z₀ y₀ s → ∀ m : ℕ, 1 ≤ m → ∀ h : ShiftScaleGroup 2 F,
    (∀ x : Y₀, {y | ∃ k : ℕ, (⇑(ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))).σ)^[k] x = y}.Finite) ∧
    {V : HPlace (AlgebraicClosure F) Y₀ |
      HPlace.push (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) V = V}.Finite ∧
    Nat.card {V : HPlace (AlgebraicClosure F) Y₀ //
      HPlace.push (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) V = V} = KloostermanFixedPointCount a₀ m h + 2

def KloostermanJacobianTorsionOfParts : Prop :=
  FrobeniusTraceFormula.TraceFormulaModPrimePower → TorsionDivisibleOfCard → KloostermanGenericCurveExists → KloostermanGoodReduction → KloostermanInertiaFixesTrace → KloostermanOpenStabilizer → KloostermanFixedPlaces →
    KloostermanJacobianTorsionExists

end G
end PadicSections
