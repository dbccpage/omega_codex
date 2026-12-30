import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.LocalisationAtPlaces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.CuspClassesPreserved

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles

def MemC : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ∃ (B F E : Type) (_ : Group B) (_ : TopologicalSpace B) (_ : Pf B) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F)
  (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (χ : B →* ℤ_[p]ˣ) (M : Mx χ 0 (n + 3) F E) (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω)
  (_ : IsAlgClosure K Ω) (ρ : B →* Ω ≃ₐ[K] Ω), 2 < 2 * 0 + (n + 3) ∧ Continuous ρ ∧ Function.Surjective ρ ∧ χ = (cy p K Ω).comp ρ ∧ Lc M ρ
def MemT : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ∃ (B F E : Type) (_ : Group B) (_ : TopologicalSpace B) (_ : Pf B) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F)
  (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (χ : B →* ℤ_[p]ˣ) (M : Mx χ 0 (n + 3) F E) (P E' : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P)
  (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (r : B →* E) (A : AddedCusp M r P E') (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω)
  (_ : IsAlgClosure K Ω) (ρ : B →* Ω ≃ₐ[K] Ω), 2 < 2 * 0 + (n + 3) ∧ Continuous ρ ∧ Function.Surjective ρ ∧ χ = (cy p K Ω).comp ρ ∧ Continuous r ∧
    (∀ x, M.π (r x) = x) ∧ Lc A.N ρ
theorem isAlgClosure_rat_algebraicClosure : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
theorem MemC_holds : MemC := by
  intro p _ n
  have := isAlgClosure_rat_algebraicClosure
  obtain ⟨F, E, _, _, _, _, _, _, M, h⟩ := MC_holds p n
  exact ⟨_, F, E, _, _, isProfiniteGroup_galoisGroup ℚ (AlgebraicClosure ℚ), _, _, ‹_›, _, _, ‹_›, _, M, ℚ, AlgebraicClosure ℚ, _, inferInstance, _, _, this, .id _, by omega, continuous_id,
    Function.surjective_id, rfl, Lc_of_top M _ (h ⊤ isClosed_univ)⟩
theorem MemT_holds : MemT := by
  intro p _ n
  have := isAlgClosure_rat_algebraicClosure
  have pf := isProfiniteGroup_galoisGroup ℚ (AlgebraicClosure ℚ)
  obtain ⟨P, E', _, _, _, _, _, _, N, h, k⟩ := mc_big p (n + 1)
  obtain ⟨F, E, _, _, _, _, _, _, M, r, A, a1, a2, a3, a4, a5⟩ := movingCusp_FC_holds p 0 (n + 3) _ P E' _ N (by omega) (cyclotomicCharacter.continuous p ℚ _) fun e => k e _
  obtain ⟨C, i, ⟨d1, d2, d3, S, b, ε, π, d4, d5, d6, d7⟩, d8⟩ := h ⊤ isClosed_univ
  refine ⟨_, F, E, _, _, pf, _, _, ‹_›, _, _, ‹_›, _, M, P, E', _, _, ‹_›, _, _, ‹_›, r, A, ℚ, AlgebraicClosure ℚ, _, inferInstance, _, _, this, .id _, by omega,
    continuous_id, Function.surjective_id, rfl, a1, a2, Lc_of_top _ _ ⟨C, i, ⟨d1, d2, fun γ => ?_, S, b, ε, π, d4, d5, by rw [a3]; exact d6, by rw [a4]; exact d7⟩, d8⟩⟩
  rw [← d3, a5]
  exact congrArg (cy p ℚ _) (a2 _)
end ProPGrothendieck.CuspidalExtension
