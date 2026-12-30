import Gln.Functoriality.SmallRank.Statements.FontaineMazur.ParallelEvenWeight
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace TotallyRealModularity.G.FontaineMazurStatements
def ext {l : ℕ} [Fact l.Prime] (r : AbsGaloisRat → GL (Fin 2) ℤ_[l]) : Rep l 2 := fun g =>
  Matrix.GeneralLinearGroup.map ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom) (r g)
def CompatibleSystemModularityParallel : Prop := ∀ (u : ℕ) (F M N : Fld) [NumberField F] [IsTotallyReal F] [NumberField M] [NumberField N]
  (a : Ideal Zb → M) (B : Finset ℕ) (b : ℕ), Odd u → (∀ P, IsIntegral ℤ (a P)) →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ (a P) * α + (qN F P : ℂ) ^ u = 0 →
    ‖α‖ = Real.sqrt (qN F P) ^ u) →
  (¬ ∃ K : Fld, F ≤ K ∧ F.relfinrank K = 2 ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P →
    ¬ DecompositionGroupAt P ⊓ Gal F ≤ Gal K → a P = 0) →
  (∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → DecompositionGroupAt P ≤ Gal N) →
    ∃ r : AbsGaloisRat → GL (Fin 2) ℤ_[l], IsRep F (ext r) ∧ (∀ g ∈ Gal F, (ext r g).val.det * eps l g ^ u = 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → (∀ g ∈ Ine P ⊓ Gal F, r g = 1) ∧
        ∀ s, IsFrob F P s → (ext r s⁻¹).val.trace = algebraMap ℚ_[l] (Ql l) (lam (a P))) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (ext r)) ∧
        IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (ext r)) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (ext r)) 1 {0, (u : ℤ)}) →
  ∀ σ : M →+* ℂ, ∃ φ : RamanujanSelberg.G F 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧ (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {(u : ℂ) / 2, -(u : ℂ) / 2}) ∧
    ∃ B' : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B' P → v.asIdeal = P.under (𝓞 F) →
      ∃ α β : ℂ, RamanujanSelberg.Sat v φ {α, β} ∧ α * β = 1 ∧ (Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ u * (α + β) = σ (a P)
end TotallyRealModularity.G.FontaineMazurStatements
