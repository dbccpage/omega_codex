import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def CohomologyFiniteDimensional : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ C : Set (HPlace k F), C.Finite → ∀ D : HDiv k F, FiniteDimensional k (DualCohomologyQuotient k C D)

def FrobeniusOperatorLinear : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C → ∀ H : F,
      (∀ f g : F, grdFr s (p ^ a) H (f + g) = grdFr s (p ^ a) H f + grdFr s (p ^ a) H g) ∧
      (∀ (c : k) (f : F), grdFr s (p ^ a) H (c • f) = c • grdFr s (p ^ a) H f)

def FrobeniusOperatorPreservesLevel : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H →
      ∀ f ∈ riemannRochAddLocalSubmodule k C (-D), grdFr s (p ^ a) H f ∈ riemannRochAddLocalSubmodule k C (-D)

def InducedDetTrivial : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → 0 < D.deg → ∀ M : ℕ,
      (∀ P : HPlace k F, S P = 0 → ∀ r, 1 ≤ r → r ≤ M → (HPlace.push s)^[r] P ≠ P) →
      ∀ [FiniteDimensional k (DualCohomologyQuotient k C D)] (A : DualCohomologyQuotient k C D →ₗ[k] DualCohomologyQuotient k C D),
        (∀ f : F, A (Submodule.Quotient.mk f) = Submodule.Quotient.mk (grdFr s (p ^ a) H f)) →
        PowerSeries.trunc (M + 1) ((LinearMap.charpoly A).reverse : PowerSeries k) = 1

theorem detTrivial_of_inducedDetTrivial (hFD : CohomologyFiniteDimensional) (hL : FrobeniusOperatorLinear)
    (hK : FrobeniusOperatorPreservesLevel) (hC : InducedDetTrivial) : DeterminantTrivialOfNoFixedPlace := by
  intro k F _ _ _ _ p a s C hS S D H hA hD M hM
  have : FiniteDimensional k (DualCohomologyQuotient k C D) := hFD k F hS.2.2.2.1 C hS.2.2.2.2.2.2.1 D
  obtain ⟨hadd, hsmul⟩ := hL k F p a s C hS H
  let L : F →ₗ[k] F :=
    { toFun := grdFr s (p ^ a) H
      map_add' := hadd
      map_smul' := hsmul }
  have hle : riemannRochAddLocalSubmodule k C (-D) ≤ (riemannRochAddLocalSubmodule k C (-D)).comap L := fun f hf => hK k F p a s C hS S D H hA f hf
  have hex : FiniteDimensional k (DualCohomologyQuotient k C D) ∧ ∃ A : DualCohomologyQuotient k C D →ₗ[k] DualCohomologyQuotient k C D,
      ∀ f : F, A (Submodule.Quotient.mk f) = Submodule.Quotient.mk (grdFr s (p ^ a) H f) :=
    ⟨inferInstance, Submodule.mapQ _ _ L hle, fun f => by simp [L]⟩
  unfold grdDet2
  rw [dif_pos hex]
  exact hC k F p a s C hS S D H hA hD M hM _ hex.2.choose_spec

end G
end PadicSections
