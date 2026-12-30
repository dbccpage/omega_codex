import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Freeness

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def LinearDisjointOfFree : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (k₀ L A : IntermediateField K Ω),
    IsAlgClosed k₀ → IsAlgClosed L → k₀ ≤ L → k₀ ≤ A →
    (∀ (n : ℕ) (t : Fin n → Ω), (∀ j, t j ∈ L) → AlgebraicIndependent k₀ t → AlgebraicIndependent A t) →
    ∀ (m : ℕ) (e δ : Fin m → Ω), (∀ j, e j ∈ L) → LinearIndependent k₀ e → (∀ j, δ j ∈ A) →
      ∑ j, δ j * e j = 0 → ∀ j, δ j = 0

def GenericPointsFreeness : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ → ∀ (n : ℕ) (t : Fin n → Ω), (∀ j, t j ∈ L) →
      AlgebraicIndependent (k0 K k Ω) t →
      AlgebraicIndependent ((algebraicClosure (S.E₀ (k0 K k Ω)) Ω).restrictScalars K) t

theorem isAlgClosed_constants₃ {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) :
    IsAlgClosed (k0 K k Ω) := by
  have : IsAlgClosure K k := hU.2.1
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  exact IsAlgClosed.of_ringEquiv k _ (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)).toRingEquiv

theorem closedFieldFreeness_of_linearDisjointOfFree (hL : LinearDisjointOfFree) (hR : GenericPointsFreeness) : ClosedFieldFreeness := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S hS L hCl hG m e δ he hli hδ hs
  have hE := constants_le_surfaceField (K := K) (k := k) (Ω := Ω) S
  refine hL K Ω (k0 K k Ω) L ((algebraicClosure (S.E₀ (k0 K k Ω)) Ω).restrictScalars K)
    (isAlgClosed_constants₃ hU) hCl.1 (constantField_le_of_closed hU hCl) ?_ (hR p K k Ω hp hU h T hT C₁ C₂ S hS L hCl hG)
    m e δ he hli ?_ hs
  · intro x hx
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨x, hE hx⟩ : S.E₀ (k0 K k Ω))
  · intro j
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    exact hδ j

end PadicSections.G
