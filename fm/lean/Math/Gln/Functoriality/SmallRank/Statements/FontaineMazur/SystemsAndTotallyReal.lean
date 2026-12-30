import Gln.Functoriality.SmallRank.Statements.FontaineMazur.IrreducibleResidual

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain AutomorphyLifting.LiftingStatements

noncomputable section
namespace DworkFamily.St
def FontaineMazurCompatibleSystem : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F]
  (φ₀ : Qb →+* ℂ) (r : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep l n) (H : Ideal Zb → Qb[X]) (B : Finset ℕ)
  (p : ℕ) [Fact p.Prime] (ιp : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (rp : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)),
  (∀ (l : ℕ) [Fact l.Prime] ι, IsRep F (r l ι)) →
  (∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → Off B P → (l : Zb) ∉ P →
    (∀ g ∈ Ine P ⊓ Gal F, r l ι g = 1) ∧
      ∀ f, IsFrob F P f → (r l ι f⁻¹).val.charpoly.map ι.toRingHom = (H P).map φ₀) →
  C < p → n * n < (Gal (cyc p)).relIndex (Gal F) → (∀ g ∈ Gal F, gen rp g = r p ιp g) → ResiduallyIrreducibleHypotheses F μ rp →
  ∃ (hn : 0 < n) (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.IsCuspForm φ), UnitaryTraceFormula.ConjSelfDual ⟨n, hn, φ, h⟩ ∧
    (∀ (τ : F →+* ℂ) (j : Qb →+* Ql p), (∀ x : F, ιp (j (x : Qb)) = τ x) →
      RamanujanSelberg.HasInfinitesimalCharacter τ φ ((μ j).map fun m : ℤ => ((n : ℂ) - 1) / 2 - m)) ∧
    ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), Match ι φ (r l ι) Eq
def twistedHeckePolynomial {F : Fld} [NumberField F] (k : ℤ) (v : HeightOneSpectrum (𝓞 F)) (a : Multiset ℂ) : ℂ[X] :=
  (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ k * z)).prod
def FontaineMazurTotallyRealResIrred : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsTotallyReal F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), C < p →
  n * n < (Gal (cyc p)).relIndex (Gal F) → IsRep F (gen r) →
  (∃ X : GL (Fin n) (Ql p), ∀ g ∈ Gal F,
    (gen r g).val = (eps p g)⁻¹ ^ (n - 1) • (X.val * (gen r g)⁻¹.val.transpose * X⁻¹.val)) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
    (∃ F' : Fld, F ≤ F' ∧ FiniteDimensional ℚ F' ∧ ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j (gen r))) ∧
    ∀ j, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) 1 (μ j)) →
  (∀ j, (μ j).Nodup ∧ (μ j).card = n) → IrrRes F r →
  ∃ (φ : RamanujanSelberg.G F n → ℂ) (k : ℤ), RamanujanSelberg.IsCuspForm φ ∧ ∃ B' : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)),
    P.IsMaximal → Off B' P → v.asIdeal = P.under (𝓞 F) → ∃ a : Multiset ℂ, RamanujanSelberg.Sat v φ a ∧ ∀ f, IsFrob F P f →
      (gen r f⁻¹).val.charpoly = (twistedHeckePolynomial k v a).map ι.symm.toRingHom
def FontaineMazurOddSmallPrime : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), ¬ p ∣ 2 * n →
  ¬ (p - 1) ∣ (n - 1) → PolarisedRegularWeightHypotheses F μ r →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) →
  IsAutomorphicOfWeight₂ F ι μ (gen r)
def FontaineMazurOddRankAdequate : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), ¬ p ∣ 2 * n →
  PolarisedRegularWeightHypotheses F μ r → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) →
  IsAutomorphicOfWeight₂ F ι μ (gen r)
end DworkFamily.St
