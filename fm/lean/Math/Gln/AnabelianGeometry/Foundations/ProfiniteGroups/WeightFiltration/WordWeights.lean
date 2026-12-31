import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

def wt {d : ℕ} (i : Fin d) : ℕ := if i.1 < 2 then 1 else 2

def wordWeight₂ {d : ℕ} (w : List (Fin d)) : ℕ := (w.map wt).sum

def sumOverWordsWeightLe {d : ℕ} {M : Type} [AddCommMonoid M] (k : ℕ) (f : List (Fin d) → M) : M :=
  ∑ n ∈ Finset.range (k + 1), ∑ w : Fin n → Fin d,
    if wordWeight₂ (List.ofFn w) ≤ k then f (List.ofFn w) else 0

def Setting (l : ℕ) {F : Type} [Group F] [TopologicalSpace F] {d : ℕ} (x : Fin d → F) : Prop :=
  CgProL l F ∧ CgFreeOn l x ∧ 2 ≤ d

def IsWordCoordinateSystem (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] {d : ℕ}
    (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l]) : Prop :=
  (∀ w, Continuous (fi w)) ∧ (∀ g, fi [] g = 1) ∧
  (∀ w, fi w 1 = if w = [] then 1 else 0) ∧
  (∀ w i, fi w (x i) = if w = [] ∨ w = [i] then 1 else 0) ∧
  ∀ w g h, fi w (g * h) =
    ∑ t ∈ Finset.range (w.length + 1), fi (w.take t) g * fi (w.drop t) h

def D {F : Type} [Group F] {d : ℕ} (x : Fin d → F) {M : Type} [AddCommGroup M]
    (i : Fin d) (ph : F → M) : F → M := fun g => ph (x i * g) - ph g

def IteratedWordDifference {F : Type} [Group F] {d : ℕ} (x : Fin d → F) {M : Type} [AddCommGroup M] :
    List (Fin d) → (F → M) → F → M
  | [], ph => ph
  | i :: w, ph => IteratedWordDifference x w (D x i ph)

def ev {F : Type} [Group F] {d : ℕ} (x : Fin d → F) {M : Type} [AddCommGroup M]
    (w : List (Fin d)) (ph : F → M) : M := IteratedWordDifference x w ph 1

def ClosedCyclicSubgroup₄ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (y : F) : Subgroup F :=
  (Subgroup.zpowers y).topologicalClosure

def KeepsWeightTwoLetterClasses {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {d : ℕ}
    (x : Fin d → F) (de : F ≃ₜ* F) : Prop :=
  ∀ i : Fin d, 2 ≤ i.1 → ∃ z ∈ ClosedCyclicSubgroup₄ (x i), IsConj (de (x i)) z

def R (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] {d : ℕ}
    (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l]) (de : F ≃ₜ* F)
    (w w' : List (Fin d)) : ℤ_[l] :=
  ev x w' (fun g => fi w (de g))

def adK {E G : Type} [Group E] [Group G] (pi : E →* G) (e : E) (f : pi.ker) : pi.ker :=
  ⟨e * f.1 * e⁻¹, by simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp f.2]⟩

def Deg {I : Type} (wI : I → ℕ) {A : Type} [Zero A] (j : ℕ) (M : Matrix I I A) : Prop :=
  ∀ i i', M i i' ≠ 0 → wI i' + j ≤ wI i

end HasNonzeroRiemannRochSpace
end G
end PadicSections
