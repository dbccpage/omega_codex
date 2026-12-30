import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.FundamentalEquality

noncomputable section

open Classical

namespace PadicSections.G.FunctionFieldMapFinite

open PadicSections.B

theorem fin_of {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (hF : IsFunField k F) (hE : IsFunField k E) : FiniteDimensional F E := by
  obtain ⟨x, hx, -⟩ := hF.2.1
  have hx' : Transcendental k (algebraMap F E x) :=
    (transcendental_algebraMap_iff (algebraMap F E).injective).2 hx
  have halg := PadicSections.V.CPDeg1_alg hE hx'
  set A := IntermediateField.adjoin k ({algebraMap F E x} : Set E)
  have hle : A ≤ (IsScalarTower.toAlgHom k F E).fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ rfl
      exact ⟨x, rfl⟩)
  have hAlgF : Algebra.IsAlgebraic F E := by
    refine ⟨fun y => ?_⟩
    obtain ⟨p, hp0, hpy⟩ := halg.isAlgebraic y
    have hlift : p.map A.val.toRingHom ∈ Polynomial.lifts (algebraMap F E) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      obtain ⟨z, hz⟩ := hle (p.coeff n).2
      exact ⟨z, hz⟩
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 hlift
    refine ⟨q, ?_, ?_⟩
    · intro h0
      apply hp0
      have : p.map A.val.toRingHom = 0 := by rw [← hq, h0, Polynomial.map_zero]
      exact (Polynomial.map_eq_zero_iff A.val.toRingHom.injective).1 this
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, ← Polynomial.eval₂_eq_eval_map]
      rw [Polynomial.aeval_def] at hpy
      exact hpy
  obtain ⟨S, hS⟩ := hE.1
  have h1 : IntermediateField.adjoin F (S : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (⊤ : IntermediateField k E) := trivial
    rw [← hS] at hz
    have : IntermediateField.adjoin k (S : Set E) ≤
        (IntermediateField.adjoin F (S : Set E)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin F _)
    exact this hz
  have : FiniteDimensional F (IntermediateField.adjoin F (S : Set E)) :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => (hAlgF.isAlgebraic z).isIntegral)
  rw [h1] at this
  exact (IntermediateField.topEquiv (F := F) (E := E)).toLinearEquiv.finiteDimensional

end PadicSections.G.FunctionFieldMapFinite
