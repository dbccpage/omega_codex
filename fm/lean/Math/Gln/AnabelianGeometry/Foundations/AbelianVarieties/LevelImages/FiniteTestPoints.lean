import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.FiniteTestPoints

variable {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] {N : ℕ}

def ker (D : ℕ) (v : Fin N → Ω) : Submodule F (MvPolynomial.restrictTotalDegree (Fin N) F D) :=
  LinearMap.ker ((MvPolynomial.aeval v).toLinearMap.comp (MvPolynomial.restrictTotalDegree (Fin N) F D).subtype)

theorem pts (D : ℕ) (ψ : ι → Fin N → Ω) :
    ∃ s : Finset ι, ∀ G : MvPolynomial (Fin N) F, G.totalDegree ≤ D →
      (∀ x ∈ s, MvPolynomial.aeval (ψ x) G = 0) → ∀ x, MvPolynomial.aeval (ψ x) G = 0 := by
  let U : Finset ι → Submodule F (MvPolynomial.restrictTotalDegree (Fin N) F D) :=
    fun s => ⨅ x ∈ s, ker D (ψ x)
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (wellFounded_lt (α := Submodule F (MvPolynomial.restrictTotalDegree (Fin N) F D))).has_min
    (Set.range U) ⟨U ∅, Set.mem_range_self _⟩
  refine ⟨s, fun G hG hv x => ?_⟩
  have hle : U (insert x s) ≤ U s := by
    refine le_iInf fun y => le_iInf fun hy => ?_
    exact iInf₂_le y (Finset.mem_insert_of_mem hy)
  have heq : U (insert x s) = U s := by
    by_contra hne
    exact hs _ (Set.mem_range_self _) (lt_of_le_of_ne hle hne)
  have hGm : G ∈ MvPolynomial.restrictTotalDegree (Fin N) F D :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).2 hG
  have hin : (⟨G, hGm⟩ : MvPolynomial.restrictTotalDegree (Fin N) F D) ∈ U s := by
    simp only [U, Submodule.mem_iInf]
    intro y hy
    simp [ker, hv y hy]
  rw [← heq] at hin
  simp only [U, Submodule.mem_iInf] at hin
  simpa [ker] using hin x (Finset.mem_insert_self x s)

end PadicSections.G.FiniteTestPoints
