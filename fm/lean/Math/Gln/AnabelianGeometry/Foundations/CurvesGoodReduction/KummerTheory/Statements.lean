import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs

noncomputable section

namespace PadicSections
namespace V

def KummerRootMemTower : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → ∀ (k : ℕ) (h : F) (D : B.HDiv (AlgebraicClosure L) F), h ≠ 0 →
      B.IsDivOf (AlgebraicClosure L) F h ((p ^ k) • D) →
      ∀ w : E, w ^ (p ^ k) = algebraMap F E h → w ∈ TowerField₂ L F E p

def KummerRootFixedIffPrincipal₂ : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → ∀ (k : ℕ) (h : F) (D : B.HDiv (AlgebraicClosure L) F)
      (w : TowerField₂ L F E p), h ≠ 0 → B.IsDivOf (AlgebraicClosure L) F h ((p ^ k) • D) →
      w ^ (p ^ k) = algebraMap F (TowerField₂ L F E p) h →
      ((∀ σ : TowGrp L F E p, σ w = w) ↔ D ∈ B.Prin (AlgebraicClosure L) F)

def ContinuousCharacterIsKummerCharacter : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → ∀ (k : ℕ) (ζ : AlgebraicClosure L), IsPrimitiveRoot ζ (p ^ k) →
    ∀ φ : TowGrp L F E p →* Multiplicative (ZMod (p ^ k)),
      IsOpen (φ.ker : Set (TowGrp L F E p)) →
      ∃ (h : F) (D : B.HDiv (AlgebraicClosure L) F) (w : TowerField₂ L F E p), h ≠ 0 ∧
        B.IsDivOf (AlgebraicClosure L) F h ((p ^ k) • D) ∧
        w ^ (p ^ k) = algebraMap F (TowerField₂ L F E p) h ∧
        ∀ σ : TowGrp L F E p, σ w = ConstantInTowerField (F := F) (E := E) p (ζ ^ (Multiplicative.toAdd (φ σ)).val) * w

end V
end PadicSections

end
