import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.TorsionSystem
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Statement
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TorsionWeilPairing
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

abbrev RatFuncClosure (F : Type) [Field F] : Type := HE.Cl (RatFunc F)

def GenericCurveGaloisAut {F : Type} [Field F] {Y : Type} [Field Y] [Algebra (RatFuncClosure F) Y]
    (σ : HE.GK (RatFunc F) →* RingAut Y)
    (hσ : ∀ g c, σ g (algebraMap (RatFuncClosure F) Y c) = algebraMap (RatFuncClosure F) Y (g c))
    (g : HE.GK (RatFunc F)) : ConstantPreservingAut₃ (RatFuncClosure F) Y where
  σ := σ g
  keep c := ⟨g c, hσ g c⟩
  keep_symm c := ⟨g⁻¹ c, by
    rw [RingEquiv.symm_apply_eq]
    change algebraMap (RatFuncClosure F) Y c = (σ g) (algebraMap (RatFuncClosure F) Y (g⁻¹ c))
    rw [hσ]
    congr 1
    exact (AlgEquiv.apply_symm_apply g c).symm⟩

def ConstAutOfAlgEquiv {k Y : Type} [Field k] [Field Y] [Algebra k Y] (a : Y ≃ₐ[k] Y) : ConstantPreservingAut₃ k Y where
  σ := a.toRingEquiv
  keep c := ⟨c, a.commutes c⟩
  keep_symm c := ⟨c, a.symm.commutes c⟩

def IsGenericArtinSchreierCurve (p : ℕ) {F : Type} [Field F] [Fintype F] {Y : Type} [Field Y]
    [Algebra (RatFuncClosure F) Y] (z y : Y) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (κ : ShiftScaleGroup p F →* (Y ≃ₐ[RatFuncClosure F] Y)) : Prop :=
  IsFunField (RatFuncClosure F) Y ∧ (∃ g : ℕ, IsGenus (RatFuncClosure F) Y g) ∧
  y ^ p - y = z ^ (2 * (Fintype.card F - 1)) +
    algebraMap (RatFuncClosure F) Y (HE.ratFuncVariableInClosure (F := F)) * z ^ (Fintype.card F - 1) ∧
  (∀ a : Y, a ∈ IntermediateField.adjoin (RatFuncClosure F) ({z, y} : Set Y)) ∧
  (∀ g c, σ g (algebraMap (RatFuncClosure F) Y c) = algebraMap (RatFuncClosure F) Y (g c)) ∧
  (∀ g, σ g z = z ∧ σ g y = y) ∧
  (∀ g h x, σ g (κ h x) = κ h (σ g x)) ∧
  ∀ h : ShiftScaleGroup p F, κ h z = algebraMap (RatFuncClosure F) Y (algebraMap F (RatFuncClosure F) (h.2 : F)) * z ∧
    κ h y = y + ((Multiplicative.toAdd h.1).val : Y)

def IsArtinSchreierFibreAtRationalPoint (p : ℕ) {F : Type} [Field F] [Fintype F] (t₀ : F) {Y : Type} [Field Y]
    [Algebra (AlgebraicClosure F) Y] (z y : Y)
    (κ : ShiftScaleGroup p F →* (Y ≃ₐ[AlgebraicClosure F] Y)) : Prop :=
  IsFunField (AlgebraicClosure F) Y ∧ (∃ g : ℕ, IsGenus (AlgebraicClosure F) Y g) ∧
  y ^ p - y = z ^ (2 * (Fintype.card F - 1)) +
    algebraMap (AlgebraicClosure F) Y (algebraMap F _ t₀) * z ^ (Fintype.card F - 1) ∧
  (∀ a : Y, a ∈ IntermediateField.adjoin (AlgebraicClosure F) ({z, y} : Set Y)) ∧
  ∀ h : ShiftScaleGroup p F,
    κ h z = algebraMap (AlgebraicClosure F) Y (algebraMap F _ (h.2 : F)) * z ∧
    κ h y = y + ((Multiplicative.toAdd h.1).val : Y)

def IsFibreFrobenius {F : Type} [Field F] [Fintype F] {Y : Type} [Field Y]
    [Algebra (AlgebraicClosure F) Y] (z y : Y) (s : ConstantPreservingAut₃ (AlgebraicClosure F) Y) : Prop :=
  (∀ a : AlgebraicClosure F, s.σ (algebraMap _ Y a) = algebraMap _ Y (a ^ Fintype.card F)) ∧
    s.σ z = z ∧ s.σ y = y

def GenericArtinSchreierCurveExists : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∃ (Y : Type) (_ : Field Y) (_ : Algebra (RatFuncClosure F) Y) (z y : Y)
    (σ : HE.GK (RatFunc F) →* RingAut Y) (κ : ShiftScaleGroup p F →* (Y ≃ₐ[RatFuncClosure F] Y)),
    IsGenericArtinSchreierCurve p z y σ κ

def PicTorsionGoodReduction : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → p ≠ 2 → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ (Y : Type) [Field Y] [Algebra (RatFuncClosure F) Y] (z y : Y) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (κ : ShiftScaleGroup p F →* (Y ≃ₐ[RatFuncClosure F] Y)) (hG : IsGenericArtinSchreierCurve p z y σ κ), ∀ t₀ : F,
  ∃ (Y₀ : Type) (_ : Field Y₀) (_ : Algebra (AlgebraicClosure F) Y₀) (z₀ y₀ : Y₀)
    (κ₀ : ShiftScaleGroup p F →* (Y₀ ≃ₐ[AlgebraicClosure F] Y₀)), IsArtinSchreierFibreAtRationalPoint p t₀ z₀ y₀ κ₀ ∧
  (∃ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ ∧
    w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1) ∧
  ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
    w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
    ∀ c : ℕ, 1 ≤ c → ∃ φ : Pic0Tors (RatFuncClosure F) Y (l ^ c) ≃+ Pic0Tors (AlgebraicClosure F) Y₀ (l ^ c),
      (∀ h x, φ (Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ h)) (l ^ c) x) =
        Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv (κ₀ h)) (l ^ c) (φ x)) ∧
      ∀ g, HE.FrobAt g w → ∃ s : ConstantPreservingAut₃ (AlgebraicClosure F) Y₀, IsFibreFrobenius z₀ y₀ s ∧
        ∀ x, φ (Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ hG.2.2.2.2.1 g) (l ^ c) x) =
          Pic0Tors.push placeDegreeAutInvariant_holds.{0} s (l ^ c) (φ x)

def PicTorsionUnramifiedOffInfinity : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → p ≠ 2 → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ (Y : Type) [Field Y] [Algebra (RatFuncClosure F) Y] (z y : Y) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (κ : ShiftScaleGroup p F →* (Y ≃ₐ[RatFuncClosure F] Y)) (hG : IsGenericArtinSchreierCurve p z y σ κ),
  ∀ c : ℕ, ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
    ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) → ∀ g, HE.InertAt g w → ∀ x,
      Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ hG.2.2.2.2.1 g) (l ^ c) x = x

def PicTorsionOpenStabilizer : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → p ≠ 2 → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ (Y : Type) [Field Y] [Algebra (RatFuncClosure F) Y] (z y : Y) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (κ : ShiftScaleGroup p F →* (Y ≃ₐ[RatFuncClosure F] Y)) (hG : IsGenericArtinSchreierCurve p z y σ κ),
  ∀ c : ℕ, ∀ x : Pic0Tors (RatFuncClosure F) Y (l ^ c), IsOpen {g : HE.GK (RatFunc F) |
      Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ hG.2.2.2.2.1 g) (l ^ c) x = x}

def OddCharTwistedFrobeniusFixedPlaces : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 → ∀ t₀ : F,
  ∀ (Y₀ : Type) [Field Y₀] [Algebra (AlgebraicClosure F) Y₀] (z₀ y₀ : Y₀)
    (κ₀ : ShiftScaleGroup p F →* (Y₀ ≃ₐ[AlgebraicClosure F] Y₀)), IsArtinSchreierFibreAtRationalPoint p t₀ z₀ y₀ κ₀ →
  ∀ s : ConstantPreservingAut₃ (AlgebraicClosure F) Y₀, IsFibreFrobenius z₀ y₀ s → ∀ m : ℕ, 1 ≤ m → ∀ h : ShiftScaleGroup p F,
    (∀ x : Y₀, {y | ∃ n : ℕ, (⇑(ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))).σ)^[n] x = y}.Finite) ∧
    {V : HPlace (AlgebraicClosure F) Y₀ |
      HPlace.push (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) V = V}.Finite ∧
    Nat.card {V : HPlace (AlgebraicClosure F) Y₀ //
      HPlace.push (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) V = V} = QuadraticFixedPointCount p t₀ m h + 1

def TorsionDivisibleOfCard : Prop :=
  ∀ (A : Type) [AddCommGroup A] (l r : ℕ), l.Prime →
    (∀ c : ℕ, Finite {x : A // l ^ c • x = 0} ∧ Nat.card {x : A // l ^ c • x = 0} = l ^ (r * c)) →
    ∀ (c : ℕ) (x : A), l ^ c • x = 0 → ∃ y : A, l • y = x ∧ l ^ (c + 1) • y = 0

end G
end PadicSections
