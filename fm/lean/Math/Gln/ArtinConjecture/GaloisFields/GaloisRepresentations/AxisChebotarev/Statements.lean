import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.F10_gal
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open ArtinGalois.Fam

def ChebotarevAtLevel₂ : Prop := ∀ (B : Base) (D : Datum B) (U : Subgroup AbsGaloisRat), IsOpen (U : Set AbsGaloisRat) → U ≤ Gal D.K →
  ∀ g ∈ Gal D.K, ∀ Z : Set (RamanujanSelberg.Pl D.F), Z.Finite →
  ∃ (w : RamanujanSelberg.Pl D.K) (P : Ideal Zb) (f : AbsGaloisRat), ¬ D.LiesAbovePlaceSet₂ Z w ∧ Lies P w ∧ IsFrob D.K P f ∧ (B.p : Zb) ∉ P ∧
    Ine P ≤ U ∧ g⁻¹ * f ∈ U

def TrSeq : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B), A.ValIn c →
  ∃ V : ℕ → Subgroup AbsGaloisRat, (∀ n, IsOpen (V n : Set AbsGaloisRat)) ∧
    ∀ (g f : ℕ → AbsGaloisRat) (τ : A.AxisIwasawaAlgebra c), (∀ n, g n ∈ Gal D.K) → (∀ n, (g n)⁻¹ * f n ∈ V n) →
      IsIwasawaUltralimit B.p (fun n => (A.InducedAxisMatrix c (g n)⁻¹).trace) τ → IsIwasawaUltralimit B.p (fun n => (A.InducedAxisMatrix c (f n)⁻¹).trace) τ

def Core : Prop := ∀ [CanP], AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → AxisWeightMapUnique → AxisGaloisImageOpen →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B), A.ValIn c → ∀ (L1 L2 : ℕ → Fld) (l : ℕ), l.Prime →
  IsLimField B.p L2 → (∀ᶠ n in NatHyperfilter₂, D.K ≤ L1 n ∧ ArtinGalois.Data.CycExt l (L1 n) (L2 n) ∧ A.Rot (L2 n)) → ∀ s : Bool,
  ∃ (g : ℕ → AbsGaloisRat) (τ : A.AxisIwasawaAlgebra c), (∀ᶠ n in NatHyperfilter₂, g n ∈ Gal (L1 n) ∧ g n ∉ Gal (L2 n)) ∧
    IsIwasawaUltralimit B.p (fun n => (A.InducedAxisMatrix c (g n)⁻¹).trace) τ ∧
    if s then ArtinSoluble.Iwasawa.aug _ _ τ ≠ 0 else τ ∉ (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical

def N_join : Prop := TrSeq → Core → AxisGaloisImplication
end ArtinGalois.Fam.F10_gal
