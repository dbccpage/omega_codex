import Gln.Functoriality.SmallRank.Statements.FontaineMazur.CrystallineCompatibleSystems
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St TotallyRealModularity.G.FontaineMazurStatements
noncomputable section
namespace TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements
def CompatibleSystemModularityRegular : Prop := ∀ (w n : ℕ) (F M N : Fld) [NumberField F] [IsTotallyReal F] [NumberField M] [NumberField N]
  (μ : (F →+* M) → Multiset ℤ) (a d : Ideal Zb → M) (B : Finset ℕ) (b : ℕ), Nat.card (F →+* M) = Module.finrank ℚ F →
  (∀ τ, ∃ x y : ℤ, 0 ≤ x ∧ x < y ∧ x + y = w ∧ μ τ = {x, y}) → 0 < n → (∀ P, IsIntegral ℤ (a P)) →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → d P ^ n = (qN F P : M) ^ (w * n) ∧
    ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ (a P) * α + σ (d P) = 0 → ‖α‖ = Real.sqrt (qN F P) ^ w) →
  (∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → DecompositionGroupAt P ≤ Gal N) →
    ∃ r : AbsGaloisRat → GL (Fin 2) ℤ_[l], IsRep F (ext r) ∧ (∀ c, IsComplexConjugation₂ c → (ext r c).val.det = -1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → (∀ g ∈ Ine P ⊓ Gal F, r g = 1) ∧ ∀ s, IsFrob F P s →
        (ext r s⁻¹).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P)) ∧
        (ext r s⁻¹).val.det = algebraMap ℚ_[l] (Ql l) (lam (d P))) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (ext r)) ∧
        IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (ext r)) ∧ ∀ τ : F →+* M, (∀ x : F, j x = algebraMap ℚ_[l] (Ql l) (lam (τ x))) →
          HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (ext r)) 1 (μ τ)) →
  ∀ σ : M →+* ℂ, ∃ φ : RamanujanSelberg.G F 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    (∀ τ : F →+* M, RamanujanSelberg.HasInfinitesimalCharacter (σ.comp τ) φ ((μ τ).map fun x : ℤ => (w : ℂ) / 2 - x)) ∧
    ∃ B' : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B' P → v.asIdeal = P.under (𝓞 F) →
      ∃ α β : ℂ, RamanujanSelberg.Sat v φ {α, β} ∧ (Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ w * (α + β) = σ (a P) ∧ (RamanujanSelberg.q v : ℂ) ^ w * (α * β) = σ (d P)
end TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements
