import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Reduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ConstantsFinite

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem isAlgebraic_map_of_algebraMap_comm {S T L L' : Type} [Field S] [Field T] [Field L] [Field L']
    [Algebra S L] [Algebra T L'] (φ : S →+* T) (ψ : L →+* L')
    (h : ∀ s, algebraMap T L' (φ s) = ψ (algebraMap S L s)) (y : L) (hy : IsAlgebraic S y) :
    IsAlgebraic T (ψ y) := by
  obtain ⟨f, hf, hfy⟩ := hy
  refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hf, ?_⟩
  have hc : (algebraMap T L').comp φ = ψ.comp (algebraMap S L) := RingHom.ext h
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hfy, map_zero]

theorem exists_pow_pow_eq_self_of_isAlgebraic (p : ℕ) [Fact p.Prime] {F L : Type} [Field F] [Finite F] [Field L]
    [Algebra F L] [CharP L p] (x : L) (hx : IsAlgebraic F x) :
    ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  let A := IntermediateField.adjoin F ({x} : Set L)
  haveI : FiniteDimensional F A := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : Finite A := Module.finite_of_finite F
  haveI : Fintype A := Fintype.ofFinite A
  have : CharP A p := (algebraMap A L).charP (algebraMap A L).injective p
  obtain ⟨n, -, hcard⟩ := FiniteField.card A p
  have hxA : x ∈ A := IntermediateField.mem_adjoin_simple_self _ x
  have h := FiniteField.pow_card (⟨x, hxA⟩ : A)
  rw [hcard] at h
  exact ⟨n, n.pos, by simpa using congrArg Subtype.val h⟩

end G
end PadicSections
