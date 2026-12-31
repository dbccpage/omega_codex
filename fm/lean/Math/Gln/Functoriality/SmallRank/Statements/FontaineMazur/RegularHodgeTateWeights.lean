import Gln.Functoriality.SmallRank.Statements.FontaineMazur.ParallelEvenWeight
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.RegularWeightMonodromy
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements
noncomputable section
namespace TotallyRealModularity.G.FontaineMazurStatements
variable {p : ℕ} [Fact p.Prime]
structure IsGeometricOfWeights (w : ℤ) (μ : (Qb →+* Ql p) → Multiset ℤ) (F : Fld) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) : Prop where
  rep : IsRep F (gen r)
  unr : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1
  odd : ∀ c, IsComplexConjugation₂ c → (gen r c).val.det = -1
  det : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ Gal F, ((gen r g).val.det * eps p g ^ w) ^ n = 1
  pcr : IsPotentiallyCrystallineOfWeights F μ (gen r)
  sum : ∀ j, (μ j).sum = w
def IsModularOfWeight (w : ℤ) (μ : (Qb →+* Ql p) → Multiset ℤ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (ρ : Rep p 2) : Prop :=
  ∃ φ : RamanujanSelberg.G F 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    (∀ j : Qb →+* Ql p, RamanujanSelberg.HasInfinitesimalCharacter (ι.toRingHom.comp (j.comp (algebraMap F Qb))) φ ((μ j).map fun x : ℤ => (w : ℂ) / 2 - x)) ∧
    ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B P → v.asIdeal = P.under (𝓞 F) →
      ∃ a : Multiset ℂ, RamanujanSelberg.Sat v φ a ∧ ∀ s, IsFrob F P s → (ρ s⁻¹).val.charpoly.map ι.toRingHom =
        (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ w * z)).prod
def FontaineMazurGL2FiniteInertia₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (w : ℤ) (μ : (Qb →+* Ql p) → Multiset ℤ) (F : Fld) [NumberField F]
  [IsTotallyReal F] (ι : Ql p ≃+* ℂ) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), 7 ≤ p → IsGeometricOfWeights w μ F r → HasLargeImageOverPrimeField F (red r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) → IsModularOfWeight w μ F ι (gen r)
def FontaineMazurGL2LargePrime : Prop := ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (w : ℤ) (μ : (Qb →+* Ql p) → Multiset ℤ) (F : Fld) [NumberField F]
  [IsTotallyReal F] (ι : Ql p ≃+* ℂ) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), C < p → IsGeometricOfWeights w μ F r → HasLargeImageOverPrimeField F (red r) →
  (∃ g ∈ Gal F, ‖eps p g * (gen r g).val.det - 1‖ < 1 ∧ ∀ m : ℕ, 0 < m → m ≤ 4 → ¬ ‖eps p g ^ m - 1‖ < 1) →
  IsModularOfWeight w μ F ι (gen r)
end TotallyRealModularity.G.FontaineMazurStatements
