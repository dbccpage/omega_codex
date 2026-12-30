import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.DegreeByEmbeddings
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.FunctionFieldFinite

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace TranscendenceDegreeBaseChange

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem trdeg_k (E₁ : IntermediateField k Ω) (hE₁ : B.IsFunField k E₁) :
    Algebra.trdeg k E₁ ≤ 1 := by
  obtain ⟨-, ⟨z, hz, -⟩, -⟩ := id hE₁
  have h := (PadicSections.G.HR.of_transc hE₁ hz).1
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({z} : Set E₁)) E₁ :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 h
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({z} : Set E₁)
  simpa using this

theorem trdeg_K (hk : Algebra.IsAlgebraic K k) (E₁ : IntermediateField k Ω)
    (hE₁ : B.IsFunField k E₁) : Algebra.trdeg K E₁ < Cardinal.aleph0 := by
  have e := trdeg_add_eq K k (A := E₁)
  rw [_root_.trdeg_eq_zero, zero_add] at e
  rw [← e]
  exact (trdeg_k E₁ hE₁).trans_lt Cardinal.one_lt_aleph0

end TranscendenceDegreeBaseChange

end PadicSections.G.Mv
