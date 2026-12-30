import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements
noncomputable section
namespace TotallyRealModularity.G.FontaineMazurStatements
variable {p : ℕ} [Fact p.Prime]
def IsComplexConjugation₂ (c : AbsGaloisRat) : Prop := ∃ φ : Qb →+* ℂ, ∀ z, φ (c z) = (starRingEnd ℂ) (φ z)
def HasLargeImageOverPrimeField (F : Fld) (rb : AbsGaloisRat → GL (Fin 2) (ladicResidueField p)) : Prop := ∃ Y : GL (Fin 2) (ladicResidueField p),
  (∀ g ∈ Gal F, ∀ i j, (Y⁻¹ * rb g * Y).val i j ∈ (⊥ : Subfield (ladicResidueField p))) ∧
  ∀ s : GL (Fin 2) (ladicResidueField p), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (ladicResidueField p))) → ∃ g ∈ Gal F, Y⁻¹ * rb g * Y = s
structure IsGeometricParallelWeight (u : ℕ) (F : Fld) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) : Prop where
  rep : IsRep F (gen r)
  unr : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1
  odd : ∀ c, IsComplexConjugation₂ c → (gen r c).val.det = -1
  det : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ Gal F, ((gen r g).val.det * eps p g ^ u) ^ n = 1
  fin : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
    (∃ F' : Fld, F ≤ F' ∧ FiniteDimensional ℚ F' ∧ ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j (gen r))) ∧
    ∀ j, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) 1 {0, (u : ℤ)}
def Modular (u : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (ρ : Rep p 2) : Prop :=
  ∃ φ : RamanujanSelberg.G F 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧ (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {(u : ℂ) / 2, -(u : ℂ) / 2}) ∧
    ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B P → v.asIdeal = P.under (𝓞 F) →
      ∃ a : Multiset ℂ, RamanujanSelberg.Sat v φ a ∧ ∀ s, IsFrob F P s → (ρ s⁻¹).val.charpoly.map ι.toRingHom =
        (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ u * z)).prod
def FontaineMazurParallelWeight : Prop := ∀ (p u : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsTotallyReal F] (ι : Ql p ≃+* ℂ)
  (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), 7 ≤ p → Odd u → ¬ p ∣ u → IsGeometricParallelWeight u F r → HasLargeImageOverPrimeField F (red r) → Modular u F ι (gen r)
end TotallyRealModularity.G.FontaineMazurStatements
