import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem divisor_apply_eq_zero_of_valuation_sub_one_lt_one (hK : B.IsFunField ka K) {a : K} {D : B.HDiv ka K} (hD : B.IsDivOf ka K a D)
    {x : B.HPlace ka K} (hxa : x.1.valuation (a - 1) < 1) : D x = 0 := by
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hK x
  have h1 : x.1.valuation a = 1 := by
    have := Valuation.map_one_add_of_lt x.1.valuation hxa
    rwa [add_sub_cancel] at this
  have h2 := hD x t ht
  rw [h1] at h2
  have hne := B.Voc_unif_ne_zero x ht
  exact zpow_right_injective₀ (zero_lt_iff.2 hne) ht.1.ne (show _ = _ by simp only []; rw [← h2, zpow_zero])

theorem mem_geometricGroupOfSubfield_of_fixes_constants {p : ℕ} (g : GK K) (hg : ∀ c ∈ kSet (K := K) p, g c = c) :
    g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) := by
  intro z hz
  let S : Subfield (Cl K) := RingHom.eqLocusField (g : Cl K →+* Cl K) (RingHom.id (Cl K))
  have hk : ClosureConstantField (K := K) p ≤ S := Subfield.closure_le.2 fun c hc => hg c hc
  have hL : constantExtensionSubfield p K ≤ S := by
    refine Subfield.closure_le.2 ?_
    rintro c (⟨a, rfl⟩ | hc)
    · exact (g.commutes a : _)
    · exact hk hc
  exact hL hz

theorem isFunField_constantExtension₂ {p : ℕ} (hp : p.Prime) [Finite ka] [CharP ka p] (hK : B.IsFunField ka K) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    IsAlgClosed (ClosureConstantField (K := K) p) ∧ B.IsFunField (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have hAC : IsAlgClosed (ClosureConstantField (K := K) p) := isAlgClosed_closureConstantField hp
  refine ⟨hAC, functionFieldOverClosureConstants_holds p hp ka K hK (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) (fun a => constantExtensionSubfield_K a)
    ⟨∅, Set.finite_empty, by simp [constantExtensionSubfield]⟩ hAC⟩

theorem valuation_eq_one_iff_mem_and_inv_mem₁₈ {F : Type} [Field F] (w : ValuationSubring F) {z : F} (hz : z ≠ 0) :
    w.valuation z = 1 ↔ z ∈ w ∧ z⁻¹ ∈ w := by
  rw [← w.valuation_le_one_iff, ← w.valuation_le_one_iff, map_inv₀]
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨h1, h2⟩
    have h0 : w.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    refine le_antisymm h1 ?_
    by_contra h3
    push Not at h3
    have := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, h3⟩
    exact absurd h2 (not_le.2 this)

end FunctionFieldLFunctionRoots
end G
end PadicSections
