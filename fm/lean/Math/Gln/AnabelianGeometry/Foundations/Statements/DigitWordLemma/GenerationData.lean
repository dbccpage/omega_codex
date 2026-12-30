import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

def AddFull : Prop :=
  ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (S : AddSubgroup R),
    IsClosed (S : Set R) → ∀ a : R, (∀ x ∈ S, a * x ∈ S) →
    closure (Subring.closure ({a} : Set R) : Set R) = Set.univ →
    ∀ u : Rˣ, (u : R) ∈ S → S = ⊤

def SL2Gen : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R)),
    (∀ b : R, (⟨!![1, b; 0, 1], by simp⟩ : Matrix.SpecialLinearGroup (Fin 2) R) ∈ H) →
    (∀ b : R, (⟨!![1, 0; b, 1], by simp⟩ : Matrix.SpecialLinearGroup (Fin 2) R) ∈ H) →
    H = ⊤

structure Data where
  R : Type
  [ring : CommRing R]
  M : Type
  [mon : Monoid M]
  HH : Type
  [grp : Group HH]
  ι : Type
  [fin : Fintype ι]
  E : ι → Type
  [addCommGroup₂ : ∀ i, AddCommGroup (E i)]
  [md : ∀ i, Module R (E i)]
  [ff : ∀ i, Module.Free R (E i)]
  [fn : ∀ i, Module.Finite R (E i)]
  act : ∀ i, M →* Module.End R (E i)
  rep : ∀ i, HH →* (E i ≃ₗ[R] E i)
  repV : HH →* Matrix.GeneralLinearGroup (Fin 2) R

attribute [instance] Data.ring Data.mon Data.grp Data.fin Data.addCommGroup₂ Data.md Data.ff Data.fn

variable (D : Data)

def Keeps (k : D.HH) : Prop :=
  ∀ (B : D.M) (i : D.ι),
    LinearMap.trace D.R (D.E i) (D.act i B ∘ₗ (D.rep i k : D.E i →ₗ[D.R] D.E i)) =
      LinearMap.trace D.R (D.E i) (D.act i B)

def ScalarV (g : D.HH) : Prop :=
  ∃ r : D.R, (D.repV g : Matrix (Fin 2) (Fin 2) D.R) = Matrix.scalar (Fin 2) r

def Concl : Prop := ∃ k : D.HH, ¬ ScalarV D k ∧ Keeps D k

structure Halves (Ga : Subgroup D.HH) (N0 : ∀ i, Submodule D.R (D.E i)) : Prop where
  a : ∀ k ∈ Ga, (∀ i, ∀ x ∈ N0 i, D.rep i k x = x) → Keeps D k
  c : ∃ k ∈ Ga, (∀ i, ∀ x ∈ N0 i, D.rep i k x = x) ∧ ¬ ScalarV D k

theorem concl_of_halves (Ga : Subgroup D.HH) (N0 : ∀ i, Submodule D.R (D.E i))
    (h : Halves D Ga N0) : Concl D := by
  obtain ⟨k, hk, h0, hs⟩ := h.c
  exact ⟨k, hs, h.a k hk h0⟩

end Hzk
end G
end PadicSections
