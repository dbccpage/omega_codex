import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.RiemannTheorem
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.Statement
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.RestrictedStatement

noncomputable section

namespace PadicSections
namespace H

open B V

theorem exists_genus_of_zeroDegreeBound {E FE : Type} [Field E] [Field FE] [Algebra E FE] (hF : IsFunField E FE)
    (hP : PlacesDiscretePosDegree E FE) (hZ : HasZeroDegreeBound E FE) : ∃ g : ℕ, IsGenus E FE (g : ℤ) := by
  classical
  obtain ⟨γ, hγ⟩ := riemann_deg_sub_finrank_bddAbove hF hP hZ
  obtain ⟨g0, ⟨A0, hA0⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ A : HDiv E FE,
      HDiv.deg A + 1 - (Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ A) : ℤ) = z)
    ⟨γ, fun z ⟨A, hA⟩ => hA ▸ hγ A⟩ ⟨_, 0, rfl⟩
  have hg0 : 0 ≤ g0 := by
    have := hmax _ ⟨0, rfl⟩
    rw [CPMove_deg_zero, finrank_riemannRochSpace_zero hF hP] at this
    simpa using this
  refine ⟨g0.toNat, fun D => ?_, A0, ?_⟩
  · rw [riemannRochSpace_eq_riemannRochSubspace₂, Int.toNat_of_nonneg hg0]
    refine ⟨finiteDimensional_riemannRochSpace hF hP D, ?_⟩
    have := hmax _ ⟨D, rfl⟩
    linarith
  · rw [riemannRochSpace_eq_riemannRochSubspace₂, Int.toNat_of_nonneg hg0]
    linarith

theorem exists_genus_of_places_of_zero_bound (hPl : PlacesDiscreteFiniteDegree) (hZ : ZeroCountLeDegreeOnZeros) : PadicSections.V.GenusExists := by
  intro E FE _ _ _ hF
  exact exists_genus_of_zeroDegreeBound hF (hPl E FE hF) (hZ E FE hF)

end H
end PadicSections
