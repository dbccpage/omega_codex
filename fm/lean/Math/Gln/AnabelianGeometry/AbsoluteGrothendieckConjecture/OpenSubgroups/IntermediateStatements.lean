import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Statement

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsIndexPKernel {F : Type} [Group F] [TopologicalSpace F] (U U' : Subgroup F) : Prop :=
  U' ≤ U ∧ ∃ ch : U →* Multiplicative (ZMod p), IsLocallyConstant ch ∧ Function.Surjective ch ∧
    ∀ x : U, (x : F) ∈ U' ↔ ch x = 1

def OpenSubgroupIndexPInduction : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → ∀ Pr : Subgroup F → Prop, Pr ⊤ →
    (∀ U U' : Subgroup F, IsOpen (U : Set F) → Pr U → IsIndexPKernel p U U' → Pr U') →
    ∀ V : Subgroup F, IsOpen (V : Set F) → Pr V

def FreeStep_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (U U' : Subgroup F), IsOpen (U : Set F) → IsIndexPKernel p U U' →
    IsFreeProP p U → IsFreeProP p U'

def SurfStep_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (U U' : Subgroup F) (g : ℕ) (a b : Fin g → U),
    IsOpen (U : Set F) → IsIndexPKernel p U U' → SurfSys p U g a b →
    ∃ (g' : ℕ) (a' b' : Fin g' → U'), SurfSys p U' g' a' b' ∧
      ∀ l l', IsHom p U l → IsHom p U l' → om p a' b' l l' = (p : ℤ_[p]) * om p a b l l'

def LemmaA_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (V : Subgroup F) (g g' : ℕ) (a b : Fin g → V) (a' b' : Fin g' → V),
    SurfSys p V g a b → (List.ofFn fun i => a' i * b' i * (a' i)⁻¹ * (b' i)⁻¹).prod = 1 →
    ∃ y : ℤ_[p], ∀ l l', IsHom p V l → IsHom p V l' → om p a' b' l l' = y * om p a b l l'

def IsGeneratorPowerAut {F : Type} [Group F] (φ : MulAut F) (x : Fin 2 → (⊤ : Subgroup F)) (a b : ℕ) : Prop :=
  φ (x 0) = (x 0 : F) ^ ((1 + p ^ 2) ^ a) ∧ φ (x 1) = (x 1 : F) ^ ((1 + p ^ 2) ^ b)

def GeneratorPowerAutExists : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (x : Fin 2 → (⊤ : Subgroup F)) (a b : ℕ),
    ProP p F → FreeSys p ⊤ 2 x → 1 ≤ a → a < b →
    ∃ (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]), IsGeneratorPowerAut p φ x a b ∧ Continuous φ ∧ Pro p φ ∧
      IsExp p E ∧ E 1 = 1 + (p : ℤ_[p]) ^ 2 ∧
      ∃ N : Subgroup F, N.Normal ∧ IsOpen (N : Set F) ∧ ∀ n ∈ N, (x 0 : F) * x 1 * n ∉ EigenclassElements p φ

def GeneratorPowerAutSemisimple : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (x : Fin 2 → (⊤ : Subgroup F)) (a b : ℕ) (φ : MulAut F)
    (E : ℤ_[p] → ℤ_[p]), ProP p F → FreeSys p ⊤ 2 x → IsGeneratorPowerAut p φ x a b → Continuous φ → Pro p φ →
    IsExp p E → E 1 = 1 + (p : ℤ_[p]) ^ 2 →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ (j : ℕ) (W : Finset ℤ_[p]), Kills p φ E V j W

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
