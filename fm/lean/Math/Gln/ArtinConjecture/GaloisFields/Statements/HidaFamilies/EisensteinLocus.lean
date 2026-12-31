import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B}

def IsEisensteinPolynomial (n : ℕ) (Q : MvPolynomial ℕ ℤ) : Prop := ∀ (R : Type) [CommRing R] (α : Fin n → R),
  MvPolynomial.aeval (fun i => (∏ j, (1 - C (α j) * X) : R[X]).coeff i) Q = ProperSubsetEulerProduct α
def ExistsEisensteinPolynomial : Prop := ∀ n, ∃ Q, IsEisensteinPolynomial n Q
def Eof (n : ℕ) {R : Type} [CommRing R] (H : R[X]) : R :=
  MvPolynomial.aeval (fun i => H.coeff i) (Classical.epsilon (IsEisensteinPolynomial n))
def levelPointPolynomialSystem (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (w : RamanujanSelberg.Pl D.K) : (Ql B.p)[X] :=
  if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then (LevelHeckePolynomial D c n ⟨w, h⟩).map f else 1
def Null_ex : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K],
  (∀ (ρ : Rep p 1) (w : ℕ → RamanujanSelberg.Pl K) (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat), DworkFamily.St.IsRep K ρ → NullSeq w →
    (∀ m, Lies (P m) (w m) ∧ IsFrob K (P m) (f m)) → Tendsto (fun m => (ρ (f m)⁻¹).val 0 0) atTop (𝓝 1)) ∧
  ∀ a ∈ Gal K, ∀ b ∈ Gal K, ∃ (w : ℕ → RamanujanSelberg.Pl K) (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat), NullSeq w ∧
    (∀ m, Lies (P m) (w m) ∧ IsFrob K (P m) (f m)) ∧ Tendsto (fun m => (f m)⁻¹) atTop (𝓝 (a * b * a⁻¹ * b⁻¹))
def L7a : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), χ.Lev n → IsOfFinOrder χ.μ →
    EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) → C.OccursInDegree D.β (f.comp (prT D c n)) →
    NonAbS D.N (levelPointPolynomialSystem n f) → ¬ EisSys n f
def L7s : Prop := ∀ (B : Base) (D : Datum B) (S : RamanujanSelberg.RealIsobaricSum D.K) (H : RamanujanSelberg.Pl D.K → (Ql B.p)[X]), 2 ≤ S.r → S.rank = D.N →
  AlgCen S → (∀ᶠ w in cofinite, (∃ a, S.HasIsobaricSatakeParameters w a ∧ H w = hp B a) ∧ ∀ i, ‖(H w).coeff i‖ ≤ 1) → ¬ NonAbS D.N H
def L7b : Prop := ∀ (p : ℕ) [Fact p.Prime] (K K' : Fld) [NumberField K] [NumberField K'] (n : ℕ)
  (H : RamanujanSelberg.Pl K → (Ql p)[X]) (H' : RamanujanSelberg.Pl K' → (Ql p)[X]), K ≤ K' →
  (∀ᶠ w' in cofinite, ∀ w, LiesOverWithResidueDegree w' w 1 → H' w' = H w) → NonAbS n H' → NonAbS n H
def L7c : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (y : bT D c →+* Ql B.p), IsOfFinOrder χ.μ → IsOldFormLimitPoint χ y φ → NonAb B φ → ¬ C.InE y
def F0.Rot (A : F0 D) (K1 : Fld) : Prop := D.kF ≤ K1 ∧ ∃ σ ∈ Gal K1, A.cc σ = 1 ∧ A.ω σ = 1
def L8a : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), IsOfFinOrder η →
  ∀ (K1 : Fld) [NumberField K1], A.Rot K1 → ∀ H : RamanujanSelberg.Pl K1 → (Ql B.p)[X],
    (∀ᶠ w in cofinite, ∀ P f, Lies P w → IsFrob K1 P f →
      H w = (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val.charpolyRev) → NonAbS B.p H
def L8b : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B), A.ValIn c →
  ∀ (K1 : Fld) [NumberField K1], A.Rot K1 →
    ∃ (w : ℕ → RamanujanSelberg.Pl K1) (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat) (e : A.AxisIwasawaAlgebra c), NullSeq w ∧
      (∀ m, Lies (P m) (w m) ∧ IsFrob K1 (P m) (f m)) ∧ e ∉ (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical ∧
      IsIwasawaUltralimit B.p (fun m => Eof B.p (A.InducedAxisMatrix c (f m)⁻¹).charpolyRev) e
end ArtinGalois.Fam
