import Gln.Functoriality.SmallRank.Statements.CompatibleSystemsCM.NonInducedModularity
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace DerivedPatching.CompatibleSystemModularity
def SysAll : Prop := ∀ (F M N : Fld) [NumberField F] [IsCMField F] [NumberField M] [NumberField N]
  (a : Ideal Zb → M) (B : Finset ℕ) (b : ℕ), (∀ P, IsIntegral ℤ (a P)) →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ (a P) * α + (qN F P : ℂ) = 0 →
    ‖α‖ = Real.sqrt (qN F P)) →
  (∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → DecompositionGroupAt P ≤ Gal N) →
    ∃ r : AbsGaloisRat → GL (Fin 2) ℤ_[l], IsRep F (TotallyRealModularity.G.FontaineMazurStatements.ext r) ∧ (∀ g ∈ Gal F, (TotallyRealModularity.G.FontaineMazurStatements.ext r g).val.det * eps l g = 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → (∀ g ∈ Ine P ⊓ Gal F, r g = 1) ∧
        ∀ s, IsFrob F P s → (TotallyRealModularity.G.FontaineMazurStatements.ext r s⁻¹).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P))) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (TotallyRealModularity.G.FontaineMazurStatements.ext r)) ∧
        IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (TotallyRealModularity.G.FontaineMazurStatements.ext r)) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (TotallyRealModularity.G.FontaineMazurStatements.ext r)) 1 {0, 1}) →
  ∀ σ : M →+* ℂ, CuspFor F (fun P => σ (a P)) ∨ CharsFor F fun P => σ (a P)
end DerivedPatching.CompatibleSystemModularity
