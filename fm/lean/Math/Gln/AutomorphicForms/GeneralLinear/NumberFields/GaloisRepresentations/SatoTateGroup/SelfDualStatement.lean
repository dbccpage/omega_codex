import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Statement

open NumberField Filter RamanujanSelberg Matrix
open ModelCorollaries.Statement (HasMean CuspFormAnyRank)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ LawIn)
open GeneralLinearForms.Link.SatoTateComponents (Lacunary)

def DistinctProductsExcept (c : ℂ) (b : Multiset ℂ) : Prop := b.Nodup ∧ ∀ i j k l : b, i ≠ j → (i : ℂ) * l = k * j → (i = k ∧ j = l) ∨ (i : ℂ) * l = c
def DistinctSumsExceptZero (b : Multiset ℂ) : Prop := b.Nodup ∧ ∀ i j k l : b, i ≠ j → (i : ℂ) + l = k + j → (i = k ∧ j = l) ∨ (i : ℂ) + l = 0

variable (K : Type) [Field K] [NumberField K]
structure EndDual : Prop where
  groups (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) (G : Subgroup (UnitaryGroupProduct₂ n)) (i : J) (B : UnitaryMatrixGroup₂ (n i)) (ε : ℂ) : LawIn n α G → Simple (α i) → ¬Lacunary (α i) →
    ε = 1 ∨ ε = -1 → B.1ᵀ = ε • B.1 → (∀ x ∈ G, ∃ c : ℂ, (x i).1ᵀ * B.1 * (x i).1 = c • B.1) →
    (∃ x ∈ G, ∃ c : ℂ, (x i).1ᵀ * B.1 * (x i).1 = c • B.1 ∧ DistinctProductsExcept c (SatoTateComponents.spec x i)) → Holds (G.map (Pi.evalMonoidHom _ i)) B ε
  forms : AdelicTransferComparison.Transfers → ∀ π : CuspFormAnyRank K, (∀ᶠ v in cofinite, π.params v = (π.params v).map conj) → ¬Lacunary π.params →
    ((∃ Y v b, Has Y π.params ∧ Y.HasIsobaricSatakeParameters v b ∧ DistinctProductsExcept 1 b) ∨ ∃ l τ, ExactTransfers.HasIsobaricInfinitesimalCharacter₂ π.params l ∧ DistinctSumsExceptZero (l τ)) →
    ∃ (G : Subgroup (UnitaryGroupProduct₂ fun _ : Unit => π.n)) (B : UnitaryMatrixGroup₂ π.n) (ε : ℂ), LawIn _ (fun _ => π.params) G ∧ (ε = 1 ∨ ε = -1) ∧ B.1ᵀ = ε • B.1 ∧
      HasMean (fun v => FunctorialLifts₂.ps 2 (π.params v)) ε ∧ (∀ x ∈ G, (x ()).1ᵀ * B.1 * (x ()).1 = B.1) ∧ Holds (G.map (Pi.evalMonoidHom _ ())) B ε

end GeneralLinearForms.Link.SatoTateGroupIdentification
