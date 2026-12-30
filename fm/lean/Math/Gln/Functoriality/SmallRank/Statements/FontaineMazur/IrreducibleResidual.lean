import Gln.Functoriality.SmallRank.Statements.FontaineMazur.AllRanks

open scoped NumberField Matrix
open NumberField AutomorphyLifting.LiftingStatements

noncomputable section
namespace DworkFamily.St
variable {p n : ℕ} [Fact p.Prime]
def IrrRes (F : Fld) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)) : Prop :=
  ∀ V : Submodule (ladicResidueField p) (Fin n → ladicResidueField p), (∀ g ∈ Gal F ⊓ Gal (cyc p), ∀ v ∈ V, (red r g).val *ᵥ v ∈ V) →
    V = ⊥ ∨ V = ⊤
structure ResiduallyIrreducibleHypotheses (F : Fld) [NumberField F] [IsCMField F] (μ : (Qb →+* Ql p) → Multiset ℤ)
    (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)) : Prop where
  rep : IsRep F (gen r)
  pol : ∀ s : AbsGaloisRat, (∀ x : F, s (x : Qb) = ((IsCMField.complexConj F x : F) : Qb)) → ∃ X : GL (Fin n) (Ql p),
    (Even n → s * s = 1 → X.val.transpose = X.val) ∧
    ∀ g ∈ Gal F, (gen r (s * g * s⁻¹)).val = (eps p g)⁻¹ ^ (n - 1) • (X.val * (gen r g)⁻¹.val.transpose * X⁻¹.val)
  unr : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
    (∃ F' : Fld, F ≤ F' ∧ FiniteDimensional ℚ F' ∧ ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j (gen r))) ∧
    ∀ j, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) 1 (μ j)
  reg : ∀ j, (μ j).Nodup ∧ (μ j).card = n
  irr : IrrRes F r
def FontaineMazurOddPrimeRankResIrred : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), C < p →
  n * n < (Gal (cyc p)).relIndex (Gal F) → ResiduallyIrreducibleHypotheses F μ r → IsAutomorphicOfWeight₂ F ι μ (gen r)
def FontaineMazurOddRankResIrred : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), C < p →
  4 * (n * n) < (Gal (cyc p)).relIndex (Gal F) → ResiduallyIrreducibleHypotheses F μ r → IsAutomorphicOfWeight₂ F ι μ (gen r)
def FontaineMazurConsecutiveResIrred : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), C < p →
  ResiduallyIrreducibleHypotheses F (fun _ => (Multiset.range n).map fun k : ℕ => (k : ℤ)) r →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) →
  IsAutomorphicOfWeight₂ F ι (fun _ => (Multiset.range n).map fun k : ℕ => (k : ℤ)) (gen r)
end DworkFamily.St
