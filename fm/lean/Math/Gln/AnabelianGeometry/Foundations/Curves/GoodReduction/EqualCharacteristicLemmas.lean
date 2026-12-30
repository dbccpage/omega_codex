import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open V B Polynomial

theorem F0Help_div (k F : Type) [Field k] [Field F] [Algebra k F] (hAC : IsAlgClosed k)
    (hF : IsFunField k F) (f : F) (hf : f ≠ 0) :
    ∃ D : HDiv k F, IsDivOf k F f D ∧ ∀ V ∈ D.support, V.deg = 1 := by
  haveI := hAC
  obtain ⟨-, -, hd, -, -, hdeg, -⟩ := CBaseT_base k F hF
  obtain ⟨D, hD⟩ := hd f hf
  exact ⟨D, hD, fun V _ => hdeg V⟩

theorem F0Help_natCast {E : Type} [Field E] {O : ValuationSubring E} (hC : ClosedRk1G E O)
    (N : ℕ) (hN : (N : IsLocalRing.ResidueField O) ≠ 0) : (N : E) ≠ 0 := by
  intro h
  apply hN
  rw [ringChar.spec] at h ⊢
  rw [← hC.2.1]
  exact h

theorem F0Help_gal {E F F' : Type} [Field E] [Field F] [Field F'] [Algebra E F] [Algebra F F']
    (hE : IsAlgClosed E) (N : ℕ) (hNE : (N : E) ≠ 0) (hN : 0 < N) (y : F') (f : F) (hf : f ≠ 0)
    (hy : y ^ N = algebraMap F F' f) (hgen : Algebra.adjoin F {y} = ⊤)
    (hdeg : Module.finrank F F' = N) :
    ∃ _ : FiniteDimensional F F', IsGalois F F' := by
  have hFD : FiniteDimensional F F' := Module.finite_of_finrank_pos (hdeg ▸ hN)
  refine ⟨hFD, ?_⟩
  have : NeZero (N : E) := ⟨hNE⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E N
  have hζF : IsPrimitiveRoot (algebraMap E F ζ) N := hζ.map_of_injective (algebraMap E F).injective
  have hK : (primitiveRoots (Module.finrank F F') F).Nonempty :=
    ⟨_, (mem_primitiveRoots (hdeg ▸ hN)).2 (hdeg ▸ hζF)⟩
  have hα : IntermediateField.adjoin F {y} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin F ({y} : Set F') := hgen ▸ Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin F ({y} : Set F') hx
  have hy' : y ^ Module.finrank F F' = algebraMap F F' f := by rw [hdeg]; exact hy
  have := isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top hK hy' hα
  have hNF : ((Module.finrank F F' : ℕ) : F) ≠ 0 := by
    rw [hdeg]
    have : ((N : ℕ) : F) = algebraMap E F (N : E) := by simp
    rw [this]
    exact (map_ne_zero (algebraMap E F)).2 hNE
  exact IsGalois.of_separable_splitting_field (separable_X_pow_sub_C f hNF hf)

end G
end PadicSections
