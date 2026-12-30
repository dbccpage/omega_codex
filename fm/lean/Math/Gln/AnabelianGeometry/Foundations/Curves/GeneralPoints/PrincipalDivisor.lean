import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.CanonicalDivisor

noncomputable section

namespace PadicSections
namespace G
namespace PrincipalDivisorOfSection

open B _root_.PadicSections.V

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

theorem inL_one_of_nonneg₄ {E : HDiv kb F} (hE : 0 ≤ E) : InL E 1 := by
  intro V t ht
  rw [map_one]
  have h := (ResidueValueDivisor.zpow_unif_le_iff ht 0 (-(E V))).2 (by have := hE V; simp at this; omega)
  simpa using h

variable [IsAlgClosed kb]

theorem mem_principal_of_inL_of_deg_eq_zero (hF : IsFunField kb F) {A : HDiv kb F} (hA : HDiv.deg A = 0) {f : F}
    (hf0 : f ≠ 0) (hf : InL A f) : A ∈ Prin kb F := by
  obtain ⟨-, hu, hdiv, -, -, hdeg, -⟩ := CBaseT_base kb F hF
  obtain ⟨D, hD⟩ := hdiv f hf0
  have hp : HDiv.deg D = 0 := principal_degree_zero_of_riemannRoch CBaseT_base K.riemannRoch_by_repartitions kb F hF D ⟨f, hf0, hD⟩
  have hle := (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hD A).1 hf
  have h0 : (0 : HDiv kb F) ≤ D + A := fun V => by
    have := hle V; simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]; omega
  have hs : D + A = 0 := FunctionFieldLFunctionRoots₂.divisor_eq_zero_of_nonneg_of_deg_eq_zero₂ hdeg h0 (by rw [RiemannRochInterpolation.deg_add, hp, hA]; rfl)
  have hA' : A = -D := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs
  rw [hA']
  exact (Prin kb F).neg_mem ⟨f, hf0, hD⟩

end PrincipalDivisorOfSection
end G
end PadicSections
