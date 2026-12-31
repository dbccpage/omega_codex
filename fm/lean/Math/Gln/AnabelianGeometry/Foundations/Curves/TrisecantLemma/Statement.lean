import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part02

noncomputable section

namespace PadicSections.G.TrisecantLemmaStatement

def GenericTangentLinesMeet : Prop :=
  ∀ (k F Ω : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω],
    B.IsFunField k F → ∀ (dr : Derivation k F F) (U : Submodule k F) (e : Fin 3 → F →ₐ[k] Ω)
    (a : Fin 3 → Ω), dr ≠ 0 → 4 ≤ Module.finrank k U →
    (∀ i j, i ≠ j → Algebra.trdeg k ↥((e i).range ⊔ (e j).range) = 2) → a ≠ 0 →
    (∀ u ∈ U, ∑ i, a i * e i u = 0) →
    ∃ c : Fin 4 → Ω, c ≠ 0 ∧ ∀ u ∈ U,
      c 0 * e 0 u + c 1 * e 0 (dr u) + c 2 * e 1 u + c 3 * e 1 (dr u) = 0

def TangentLinesConcurrent : Prop :=
  ∀ (k F Ω : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω],
    B.IsFunField k F → ∀ (dr : Derivation k F F) (U : Submodule k F) (e₀ e₁ : F →ₐ[k] Ω),
    dr ≠ 0 → 4 ≤ Module.finrank k U → Algebra.trdeg k ↥(e₀.range ⊔ e₁.range) = 2 →
    (∃ c : Fin 4 → Ω, c ≠ 0 ∧ ∀ u ∈ U,
      c 0 * e₀ u + c 1 * e₀ (dr u) + c 2 * e₁ u + c 3 * e₁ (dr u) = 0) →
    ∃ U' : Submodule k F, U' ≤ U ∧ Module.finrank k U' + 1 = Module.finrank k U ∧
      ∀ u ∈ U', ∀ u' ∈ U', u * dr u' = u' * dr u

theorem tri_of_parts (hA : GenericTangentLinesMeet) (hB : TangentLinesConcurrent) : PadicSections.G.Mv.Tri := by
  intro k F Ω _ _ _ _ _ _ hF dr U e a hdr hU htr ha hrel
  exact hB k F Ω hF dr U (e 0) (e 1) hdr hU (htr 0 1 (by decide))
    (hA k F Ω hF dr U e a hdr hU htr ha hrel)

end PadicSections.G.TrisecantLemmaStatement
