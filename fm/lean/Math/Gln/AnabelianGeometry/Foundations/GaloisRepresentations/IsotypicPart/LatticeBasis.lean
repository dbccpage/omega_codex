import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.LatticePrincipalIdealRing

noncomputable section

namespace PadicSections
namespace G

attribute [local instance] PadicIntAlgebra

theorem exists_basis_span_integralClosure_eq (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] (n : ℕ) (u : Fin n → Fin 2 → E)
    (hsp : Submodule.span E (Set.range u) = ⊤) :
    ∃ B : Module.Basis (Fin 2) E (Fin 2 → E),
      Submodule.span (integralClosure ℤ_[l] E) (Set.range B) =
        Submodule.span (integralClosure ℤ_[l] E) (Set.range u) := by
  have := isPrincipalIdealRing_integralClosure_padicInt l E
  have := isFractionRing_integralClosure_padicInt l E
  set O := integralClosure ℤ_[l] E
  set N := Submodule.span O (Set.range u) with hN
  have : Module.Finite O N :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range u))
  have : Module.IsTorsionFree O (Fin 2 → E) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    have h' : (r : E) • m = 0 := h
    rcases smul_eq_zero.mp h' with h1 | h1
    · left; exact Subtype.ext h1
    · right; exact h1
  obtain ⟨m, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O) (M := N)
  set v : Fin m → (Fin 2 → E) := fun i => (b i : Fin 2 → E) with hv
  have hliO : LinearIndependent O v := b.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
  have hliE : LinearIndependent E v := (LinearIndependent.iff_fractionRing O E).mp hliO
  have hspO : Submodule.span O (Set.range v) = N := by
    have e : Set.range v = N.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [e, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hspE : ⊤ ≤ Submodule.span E (Set.range v) := by
    rw [← hsp, Submodule.span_le]
    intro x hx
    have hxN : x ∈ N := Submodule.subset_span hx
    rw [← hspO] at hxN
    exact Submodule.span_le_restrictScalars O E _ hxN
  let B0 := Module.Basis.mk hliE hspE
  have hm : m = 2 := by
    have h1 := Module.finrank_eq_card_basis B0
    rw [Module.finrank_fin_fun, Fintype.card_fin] at h1
    exact h1.symm
  subst hm
  refine ⟨B0, ?_⟩
  rw [Module.Basis.coe_mk, hspO]

end G
end PadicSections
