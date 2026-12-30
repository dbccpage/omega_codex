import Gln.Functoriality.SmallRank.Statements.FontaineMazur.CrystallineCompatibleSystems
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace DerivedPatching.CompatibleSystemModularity
variable (F : Fld) [NumberField F] (t : Ideal Zb → ℂ)
def CuspFor : Prop := ∃ φ : RamanujanSelberg.G F 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧ (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {1 / 2, -1 / 2}) ∧
  ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B P → v.asIdeal = P.under (𝓞 F) →
    ∃ α β : ℂ, RamanujanSelberg.Sat v φ {α, β} ∧ α * β = 1 ∧ (Real.sqrt (RamanujanSelberg.q v) : ℂ) * (α + β) = t P
def CharsFor : Prop := ∃ φ φ' : RamanujanSelberg.G F 1 → ℂ, RamanujanSelberg.IsCuspForm φ ∧ RamanujanSelberg.IsCuspForm φ' ∧
  (∀ τ : F →+* ℂ, ∃ x y : ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {x} ∧ RamanujanSelberg.HasInfinitesimalCharacter τ φ' {y} ∧ ({x, y} : Multiset ℂ) = {1 / 2, -1 / 2}) ∧
  ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B P → v.asIdeal = P.under (𝓞 F) →
    ∃ α β : ℂ, RamanujanSelberg.Sat v φ {α} ∧ RamanujanSelberg.Sat v φ' {β} ∧ α * β = 1 ∧ (Real.sqrt (RamanujanSelberg.q v) : ℂ) * (α + β) = t P
def RankTwoCompatibleSystemModularityCM : Prop := ∀ (F M N : Fld) [NumberField F] [IsCMField F] [NumberField M] [NumberField N]
  (a : Ideal Zb → M) (B : Finset ℕ) (b : ℕ), (∀ P, IsIntegral ℤ (a P)) →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ (a P) * α + (qN F P : ℂ) = 0 →
    ‖α‖ = Real.sqrt (qN F P)) →
  (¬ ∃ K : Fld, F ≤ K ∧ F.relfinrank K = 2 ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P →
    ¬ DecompositionGroupAt P ⊓ Gal F ≤ Gal K → a P = 0) →
  (∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → DecompositionGroupAt P ≤ Gal N) →
    ∃ r : AbsGaloisRat → GL (Fin 2) ℤ_[l], IsRep F (TotallyRealModularity.G.FontaineMazurStatements.ext r) ∧ (∀ g ∈ Gal F, (TotallyRealModularity.G.FontaineMazurStatements.ext r g).val.det * eps l g = 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → (∀ g ∈ Ine P ⊓ Gal F, r g = 1) ∧
        ∀ s, IsFrob F P s → (TotallyRealModularity.G.FontaineMazurStatements.ext r s⁻¹).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P))) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (TotallyRealModularity.G.FontaineMazurStatements.ext r)) ∧
        IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (TotallyRealModularity.G.FontaineMazurStatements.ext r)) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (TotallyRealModularity.G.FontaineMazurStatements.ext r)) 1 {0, 1}) →
  ∀ σ : M →+* ℂ, CuspFor F (fun P => σ (a P)) ∨ CharsFor F fun P => σ (a P)
end DerivedPatching.CompatibleSystemModularity
