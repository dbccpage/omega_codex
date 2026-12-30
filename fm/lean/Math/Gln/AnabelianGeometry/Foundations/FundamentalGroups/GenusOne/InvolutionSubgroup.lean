import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.ConjugacyClassStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.LevelSubgroup

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

open HR B

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {Q : Type} [Group Q] {π : E →* Q}

def CuspGroupInKernel {n : ℕ} (c : Fin n → π.ker) (i : Fin n) : Subgroup π.ker :=
  (Subgroup.zpowers (c i)).topologicalClosure

def IsAdaptedInvolution {n : ℕ} (c : Fin n → π.ker) (M : ℕ) (io j0 : π.ker ≃* π.ker) (Zt : Subgroup π.ker) (h0 : 0 < n) :
    Prop :=
  (∃ f : π.ker, ∀ x, j0 x = f * io x * f⁻¹) ∧ (∀ x, j0 (j0 x) = x) ∧
    ∃ g ∈ GenusOneLevelSubgroup.LevelSubgroup₆ c M, (CuspGroupInKernel c ⟨0, h0⟩).map j0.toMonoidHom = MulAut.conj g • Zt

def InvertedElementsClosure {n : ℕ} (c : Fin n → π.ker) (M : ℕ) (j0 : π.ker ≃* π.ker) : Subgroup π.ker :=
  (Subgroup.closure {y | ∃ x s : π.ker, x ∈ GenusOneLevelSubgroup.LevelSubgroup₆ c M ∧ s ∈ GenusOneLevelSubgroup.LevelSubgroup₆ c M ∧ s * j0 s = 1 ∧ y = x * s * x⁻¹}).topologicalClosure

def KeepsCuspGroupClasses {n : ℕ} (c : Fin n → π.ker) (M : ℕ) (e : E) : Prop :=
  ∀ (f : π.ker) (i : Fin n), ∃ g ∈ GenusOneLevelSubgroup.LevelSubgroup₆ c M,
    MulAut.conj e • (MulAut.conj f • CuspGroupInKernel c i).map π.ker.subtype =
      MulAut.conj (g : E) • (MulAut.conj f • CuspGroupInKernel c i).map π.ker.subtype

def InvolutionQuotientGroup : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)),
    GenusOneLawHypotheses p l n ka K E π c S₀ → ∀ (h0 : 0 < n) (io : π.ker ≃* π.ker), Continuous io → Continuous io.symm →
    (∀ e : E, ∃ f : π.ker, ∀ x : π.ker,
      e * (io x : E) * e⁻¹ = (f : E) * (io ⟨e * x * e⁻¹, (MonoidHom.normal_ker π).conj_mem _ x.2 e⟩ : E) * (f : E)⁻¹) →
    ∀ (b : ℕ) (x0 : π.ker),
    let M := l ^ b
    let Zt := if l = 2 ∧ n = 1 then MulAut.conj x0 • CuspGroupInKernel c ⟨0, h0⟩ else CuspGroupInKernel c ⟨n - 1, by omega⟩
    ∃ EM : Subgroup E, (∀ e, e ∈ EM ↔ KeepsCuspGroupClasses c M e) ∧ IsOpen (EM : Set E) ∧ EM.Normal ∧
      (∀ f : π.ker, (f : E) ∈ EM ↔ f ∈ GenusOneLevelSubgroup.LevelSubgroup₆ c M) ∧
      (∀ e ∈ EM, ∀ f : π.ker, ∃ g ∈ GenusOneLevelSubgroup.LevelSubgroup₆ c M, (g : E) = e * (f : E) * e⁻¹ * (f : E)⁻¹) ∧
      (∀ j0 : π.ker ≃* π.ker, IsAdaptedInvolution c M io j0 Zt h0 → InvertedElementsClosure c M j0 ≤ GenusOneLevelSubgroup.LevelSubgroup₆ c M) ∧
      (∀ j0 : π.ker ≃* π.ker, IsAdaptedInvolution c M io j0 Zt h0 → ∀ e ∈ EM,
        MulAut.conj e • (InvertedElementsClosure c M j0).map π.ker.subtype = (InvertedElementsClosure c M j0).map π.ker.subtype) ∧
      ∀ j0 j0' : π.ker ≃* π.ker, IsAdaptedInvolution c M io j0 Zt h0 → IsAdaptedInvolution c M io j0' Zt h0 →
        InvertedElementsClosure c M j0 = InvertedElementsClosure c M j0'

end GenusOneFreeBasis
end G
end PadicSections
