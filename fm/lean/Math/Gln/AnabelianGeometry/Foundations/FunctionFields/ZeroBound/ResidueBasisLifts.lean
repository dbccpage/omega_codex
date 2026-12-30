import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Statement

noncomputable section

namespace PadicSections
namespace H

open B

theorem residueBasisLifts_holds : ResidueBasisLifts := by
  intro K F _ _ _ V hd
  have hpos : 0 < Module.finrank K (V.ring ⧸ (V.max).comap V.ring.subtype) := by
    unfold B.HPlace.deg at hd; omega
  have : Module.Finite K (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    Module.finite_of_finrank_pos hpos
  let b : Module.Basis (Fin V.deg) K (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    Module.finBasis K _
  choose d hd' using fun l => Submodule.Quotient.mk_surjective _ (b l)
  refine ⟨fun l => (d l : F), fun l => (d l).2, fun g hg => ?_⟩
  have hmem : (∑ l, g l • d l : V.ring) ∈ (V.max).comap V.ring.subtype := by
    change V.1.valuation ((∑ l, g l • d l : V.ring) : F) < 1
    simpa [Submodule.coe_sum, Algebra.smul_def] using hg
  have h0 : ∑ l, g l • b l = 0 := by
    have h1 := (Submodule.Quotient.mk_eq_zero _).2 hmem
    have h2 : ((V.max).comap V.ring.subtype).mkQ (∑ l, g l • d l) = ∑ l, g l • b l := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, Submodule.mkQ_apply, hd']
    rw [← h2]
    exact h1
  funext l
  exact Fintype.linearIndependent_iff.1 b.linearIndependent g h0 l

end H
end PadicSections
