import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain AutomorphyLifting.LiftingStatements

noncomputable section
namespace DworkFamily.St
variable {p n : ℕ} [Fact p.Prime]
structure PolarisedRegularWeightHypotheses (F : Fld) [NumberField F] [IsCMField F] (μ : (Qb →+* Ql p) → Multiset ℤ)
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
  adequate₂ : Adequate (red r '' (Gal F ⊓ Gal (cyc p) : Subgroup AbsGaloisRat))
def IsAutomorphicOfWeight₂ (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ)
    (ρ : Rep p n) : Prop :=
  ∃ (hn : 0 < n) (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.IsCuspForm φ), UnitaryTraceFormula.ConjSelfDual ⟨n, hn, φ, h⟩ ∧
    (∀ (τ : F →+* ℂ) (j : Qb →+* Ql p), (∀ x : F, ι (j (x : Qb)) = τ x) →
      RamanujanSelberg.HasInfinitesimalCharacter τ φ ((μ j).map fun m : ℤ => ((n : ℂ) - 1) / 2 - m)) ∧
    Match ι φ ρ Eq
def FontaineMazurRegularWeights : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), C < p →
  n * n < (Gal (cyc p)).relIndex (Gal F) → PolarisedRegularWeightHypotheses F μ r → IsAutomorphicOfWeight₂ F ι μ (gen r)
def FontaineMazurRankAtLeastThree : Prop := ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), C < p →
  PolarisedRegularWeightHypotheses F μ r → IsAutomorphicOfWeight₂ F ι μ (gen r)
def FontaineMazurConsecutiveWeights : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), C < p →
  PolarisedRegularWeightHypotheses F (fun _ => (Multiset.range n).map fun k : ℕ => (k : ℤ)) r →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) →
  IsAutomorphicOfWeight₂ F ι (fun _ => (Multiset.range n).map fun k : ℕ => (k : ℤ)) (gen r)
end DworkFamily.St
