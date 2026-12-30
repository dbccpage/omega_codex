import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
def C7u : Prop := ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (N b M : ℕ) (d : Fin N → ℕ), 0 < M → (∀ i, b < d i) →
  ∃ F : MvPolynomial ((i : Fin N) × Fin (d i) × Fin (d i)) E,
    (∀ g : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E, (∀ i, (g i).det ≠ 0) → ∃ s : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E, (∀ i, (s i).det = 1) ∧
      MvPolynomial.eval (fun x => (s x.1 * g x.1) x.2.1 x.2.2) F ≠ 0) ∧
    ∀ (g : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E) (be : (i : Fin N) → Fin (d i) → Eˣ) (u : (i : Fin N) → Fin (d i) → ℤ),
      (∀ i, (g i).charpoly.roots = Finset.univ.val.map fun a => (be i a : E)) → (∑ i, ∑ a, |u i a|) ≤ b → u ≠ 0 → (∏ i, ∏ a, be i a ^ u i a) ^ M = 1 →
      MvPolynomial.eval (fun x => g x.1 x.2.1 x.2.2) F = 0
def C9 : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (N : Subgroup G) (W A : Set G),
  IsOpen W → IsClosed A → (∀ g ∈ A, ∃ h ∈ N, h * g ∈ W) → ∃ U : OpenNormalSubgroup G, ∀ g ∈ A, ∃ h ∈ N, ∀ u ∈ U, h * g * u ∈ W
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
