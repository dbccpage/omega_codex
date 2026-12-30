import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Defs
open NumberField
noncomputable section
namespace AutomorphicRepresentation
open RamanujanSelberg
def LanglandsConv : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (P : Rep F n),
  ∃ (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i)) (h : n = ∑ i, m i), (∀ i, (σ i).Cuspidal) ∧ (h ▸ P).Constituent σ
def Rep.Admissible {F : Type} [Field F] [NumberField F] {n : ℕ} (P : Rep F n) : Prop :=
  ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (τ : Representation ℂ (Subgroup.closure (AdelicMaximalCompact : Set (G F n))) Y), ∃ U : Submodule ℂ (AdelicFunction F n), FiniteDimensional ℂ U ∧
    ∀ T : Y →ₗ[ℂ] AdelicFunction F n, (∀ y, T y ∈ P.V ∧ ∀ k, T (τ k y) - rt k.1 (T y) ∈ P.W) → ∀ y, T y ∈ U ⊔ P.W
def Admissibility : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (P : Rep F n), P.Admissible
end AutomorphicRepresentation
