import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St

noncomputable section
namespace AutomorphyLifting.LiftingStatements
variable {l n : ℕ} [Fact l.Prime]
def IsPotentiallyCrystallineOfWeights (F : Fld) (μ : (Qb →+* Ql l) → Multiset ℤ) (ρ : Rep l n) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    (∃ F' : Fld, F ≤ F' ∧ FiniteDimensional ℚ F' ∧ ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j ρ)) ∧
    ∀ j, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) 1 (μ j) ∧
      (μ j).Nodup ∧ (μ j).card = n
def IsAutomorphicOfRegularWeight (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (μ : (Qb →+* Ql l) → Multiset ℤ) (ρ : Rep l n) :
    Prop := ∃ (hn : 0 < n) (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.IsCuspForm φ), UnitaryTraceFormula.RegAlg ⟨n, hn, φ, h⟩ ∧
  UnitaryTraceFormula.ConjSelfDual ⟨n, hn, φ, h⟩ ∧
  (∀ j : Qb →+* Ql l, RamanujanSelberg.HasInfinitesimalCharacter (ι.toRingHom.comp (j.comp (algebraMap F Qb))) φ
    ((μ j).map fun x : ℤ => ((n : ℂ) - 1) / 2 - x)) ∧ Match ι φ ρ Eq

def AutomorphyLiftingRegularWeight : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ)
  (f : RamanujanSelberg.Form F) (r : AbsGaloisRat → GL (Fin f.n) (LadicAlgClValuationRing l)) (μ : (Qb →+* Ql l) → Multiset ℤ), 1 < f.n → ¬ l ∣ 2 * f.n →
  Hyp F ι f r →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) →
  IsPotentiallyCrystallineOfWeights F μ (gen r) → IsAutomorphicOfRegularWeight F ι μ (gen r)

def AutomorphyLiftingWithMonodromy : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (f : RamanujanSelberg.Form F) (r : AbsGaloisRat → GL (Fin f.n) (LadicAlgClValuationRing l)) (μ : (Qb →+* Ql l) → Multiset ℤ), f.n = n → 1 < n →
  C < l → n ^ 2 < IntermediateField.relfinrank F (F ⊔ cyc l) → Hyp F ι f r → IsPotentiallyCrystallineOfWeights F μ (gen r) →
  IsAutomorphicOfRegularWeight F ι μ (gen r)

def AutomorphyLiftingWeightAndMonodromy : Prop := AutomorphyLiftingRegularWeight ∧ AutomorphyLiftingWithMonodromy
end AutomorphyLifting.LiftingStatements
