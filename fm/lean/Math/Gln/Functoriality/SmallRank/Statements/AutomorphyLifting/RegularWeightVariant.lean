import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open scoped NumberField NNReal
open Polynomial NumberField IsDedekindDomain Filter DworkFamily.St
noncomputable section
namespace AutomorphyLiftingTheorems
variable {l n : ℕ} [Fact l.Prime]
abbrev PadicAlgClosureIntegerRing (l : ℕ) [Fact l.Prime] : Type := (Valued.v : Valuation (Ql l) ℝ≥0).valuationSubring
abbrev PadicAlgClosureResidueField (l : ℕ) [Fact l.Prime] : Type := IsLocalRing.ResidueField (PadicAlgClosureIntegerRing l)
abbrev IntegralGaloisRep (l n : ℕ) [Fact l.Prime] : Type := AbsGaloisRat → GL (Fin n) (PadicAlgClosureIntegerRing l)
def gen (r : IntegralGaloisRep l n) : Rep l n := fun g => Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgClosureIntegerRing l) (Ql l)) (r g)
def red (r : IntegralGaloisRep l n) (g : AbsGaloisRat) : GL (Fin n) (PadicAlgClosureResidueField l) :=
  Matrix.GeneralLinearGroup.map (IsLocalRing.residue (PadicAlgClosureIntegerRing l)) (r g)
def Adequate (H : Subgroup (GL (Fin n) (PadicAlgClosureResidueField l))) : Prop :=
  (∀ χ : H → PadicAlgClosureResidueField l, (∀ a b, χ (a * b) = χ a + χ b) → ∀ a, χ a = 0) ∧
  (∀ c : H → Matrix (Fin n) (Fin n) (PadicAlgClosureResidueField l),
    (∀ a b : H, ∃ t : PadicAlgClosureResidueField l, c (a * b) = c a + a.1.val * c b * (a.1⁻¹).val + t • 1) →
    ∃ m : Matrix (Fin n) (Fin n) (PadicAlgClosureResidueField l), ∀ a : H, ∃ t : PadicAlgClosureResidueField l,
      c a = a.1.val * m * (a.1⁻¹).val - m + t • 1) ∧
  Submodule.span (PadicAlgClosureResidueField l) {M : Matrix (Fin n) (Fin n) (PadicAlgClosureResidueField l) |
    ∃ h ∈ H, (orderOf h).Coprime l ∧ M = h.val} = ⊤
def heckeP (n : ℕ) {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) : ℂ[X] :=
  (a.map fun α => X - C ((√(RamanujanSelberg.q v) : ℂ) ^ (n - 1) * α)).prod
def Polar (F : Fld) [NumberField F] [IsCMField F] (ρ : Rep l n) : Prop :=
  ∀ s : AbsGaloisRat, (∀ x : F, s (x : Qb) = ((IsCMField.complexConj F x : F) : Qb)) → ∃ Y : GL (Fin n) (Ql l),
    ∀ g ∈ Gal F, (ρ (s * g * s⁻¹)).val =
      (eps l g)⁻¹ ^ (n - 1) • (Y.val * ((ρ g)⁻¹).val.transpose * Y⁻¹.val)
def UnrAE (F : Fld) [NumberField F] (ρ : Rep l n) : Prop :=
  ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ P : Ideal Zb, P.IsMaximal → v.asIdeal = P.under (𝓞 F) →
    ∀ g ∈ Ine P ⊓ Gal F, ρ g = 1
def Congr (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (f : RamanujanSelberg.Form F) (ρ : Rep l n) : Prop :=
  ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ ∀ P : Ideal Zb, P.IsMaximal → v.asIdeal = P.under (𝓞 F) →
    ∀ g, IsFrob F P g → ∀ i, ‖(ρ g⁻¹).val.charpoly.coeff i - ι.symm ((heckeP n v a).coeff i)‖ < 1
def Setting (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (f : RamanujanSelberg.Form F) (r : IntegralGaloisRep l n)
    (μ : (Qb →+* Ql l) → Multiset ℤ) : Prop :=
  f.n = n ∧ UnitaryTraceFormula.RegAlg f ∧ UnitaryTraceFormula.ConjSelfDual f ∧ IsRep F (gen r) ∧ Polar F (gen r) ∧ UnrAE F (gen r) ∧
  Congr F ι f (gen r) ∧ Adequate (Subgroup.closure (red r '' (Gal (F ⊔ cyc l) : Set AbsGaloisRat))) ∧
  ∀ j, (μ j).card = n ∧ (μ j).Nodup
def IsPotentiallyCrystalline₃ (F : Fld) (ρ : Rep l n) (μ : (Qb →+* Ql l) → Multiset ℤ) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ j : Qb →+* Ql l, Ind j P →
    (∃ H ≤ localGaloisSubgroup j F P, IsCrystallineRep H (pullbackToLocalGalois j ρ)) ∧ IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧
      HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) 1 (μ j)
def Automorphic (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (ρ : Rep l n)
    (μ : (Qb →+* Ql l) → Multiset ℤ) : Prop :=
  ∃ φ : RamanujanSelberg.Form F, φ.n = n ∧ UnitaryTraceFormula.RegAlg φ ∧ UnitaryTraceFormula.ConjSelfDual φ ∧
    (∀ j : Qb →+* Ql l, RamanujanSelberg.HasInfinitesimalCharacter ((ι.toRingHom.comp j).comp (algebraMap F Qb)) φ.φ
      ((μ j).map fun x : ℤ => ((n : ℂ) - 1) / 2 - x)) ∧
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∃ a, RamanujanSelberg.Sat v φ.φ a ∧ ∀ P : Ideal Zb, P.IsMaximal → v.asIdeal = P.under (𝓞 F) →
      ∀ g, IsFrob F P g → (ρ g⁻¹).val.charpoly = (heckeP n v a).map ι.symm.toRingHom
def LiftW : Prop := ∀ (n l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ)
  (f : RamanujanSelberg.Form F) (r : IntegralGaloisRep l n) (μ : (Qb →+* Ql l) → Multiset ℤ), 2 ≤ n → ¬ l ∣ 2 * n → Setting F ι f r μ →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (gen r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) →
  IsPotentiallyCrystalline₃ F (gen r) μ → Automorphic F ι (gen r) μ
def LiftM : Prop := ∀ n : ℕ, 2 ≤ n → ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (f : RamanujanSelberg.Form F) (r : IntegralGaloisRep l n) (μ : (Qb →+* Ql l) → Multiset ℤ), C < l →
  n ^ 2 < Module.finrank F (IntermediateField.adjoin F {z : Qb | z ^ l = 1}) → Setting F ι f r μ →
  IsPotentiallyCrystalline₃ F (gen r) μ → Automorphic F ι (gen r) μ
end AutomorphyLiftingTheorems
