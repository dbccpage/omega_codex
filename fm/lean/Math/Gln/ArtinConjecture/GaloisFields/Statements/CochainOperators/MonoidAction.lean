import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.DoubleCosetRepresentatives
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
def dgK {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) (k : ℕ) (x : w.adicCompletion D.K) : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K) :=
  Matrix.diagonal fun j' : Fin D.N => if j'.val < k then (if Str D w then x else x⁻¹) else 1
def LocEx : Prop := ∀ (B : Base) (D : Datum B) (w : RamanujanSelberg.Pl D.K) (a : GL (Fin D.N) (w.adicCompletion D.K)), ∃ t : FiniteAdelicGL₁₁ D, IsLocAt D w a.val t
def MonoidActionMultiplicative : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
  (w : RamanujanSelberg.Pl D.K), OpHyp D c W0 n 𝔞 cc → D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
  (∀ u : LevelSubgroup D n cc, positiveMonoidAction D c W0 n 𝔞 u.1 = coefficientModuleRep D c W0 n 𝔞 cc u) ∧
  ∀ (j : Fin D.r) (n' : ℕ), PlaceLiesAbove w (D.q j n') → ∀ e : (D.q j n').adicCompletion D.F →+* w.adicCompletion D.K,
    (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) → ∀ k k' : ℕ, k ≤ D.N → k' ≤ D.N → ∀ t t' : FiniteAdelicGL₁₁ D,
    IsLocAt D w (dgK D w k (e (D.unif j n'))) t → IsLocAt D w (dgK D w k' (e (D.unif j n'))) t' →
    ∀ x y, (∃ u ∈ LevelSubgroup D n cc, ∃ u' ∈ LevelSubgroup D n cc, x = u * t * u') → (∃ u ∈ LevelSubgroup D n cc, ∃ u' ∈ LevelSubgroup D n cc, y = u * t' * u') →
      positiveMonoidAction D c W0 n 𝔞 (x * y) = positiveMonoidAction D c W0 n 𝔞 x ∘ₗ positiveMonoidAction D c W0 n 𝔞 y
def PosSym : Prop := ∀ (B : Base) (D : Datum B) (n cc : ℕ) (w : RamanujanSelberg.Pl D.K), 1 ≤ cc → D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
  ∀ (j : Fin D.r) (n' : ℕ), PlaceLiesAbove w (D.q j n') → ∀ e : (D.q j n').adicCompletion D.F →+* w.adicCompletion D.K,
    (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) → ∀ k k' : ℕ, k ≤ D.N → k' ≤ D.N → ∀ t t' : FiniteAdelicGL₁₁ D,
    IsLocAt D w (dgK D w k (e (D.unif j n'))) t → IsLocAt D w (dgK D w k' (e (D.unif j n'))) t' →
    ∀ Rs Rs', IsReps D (LevelSubgroup D n cc) t Rs → IsReps D (LevelSubgroup D n cc) t' Rs' → ∀ g : FiniteAdelicGL₁₁ D,
      ((Rs ×ˢ Rs').filter fun q => (q.1 * q.2)⁻¹ * g ∈ LevelSubgroup D n cc).card =
        ((Rs' ×ˢ Rs).filter fun q => (q.1 * q.2)⁻¹ * g ∈ LevelSubgroup D n cc).card
def PosSymJ : Prop := LeviSphericalHeckeCommutative → LevelSubgroupOpenCompactAllBases → PosSym
def PositiveCommuteOfMultiplicative : Prop := RepsEx → LevelSubgroupOpenCompactAllBases → EUnif → LocEx → MonoidActionMultiplicative → PosSym → PositiveOperatorsCommute
end ArtinGalois.Fam
