import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Products
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.CoverIsomorphism
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.MultiplicativeCover
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

theorem exists_tower (U : Unif p K) {N : ℕ} (h : Module.finrank ℚ_[p] K = N + 1) (hN : 0 < N) : Nonempty (Tower U N) := by
  obtain ⟨G, w, c, hG, γ⟩ := Tower₄.exists_top (κ := Fin (N + 1)) U (by simp [h])
  rw [h] at γ
  exact Tower₄.nonempty_tower h hN hG hG.size_smul (Tower₄.rigid_of_isMult hG) γ |>.nonempty

theorem exists_tower_mul (U : Unif p K) {N : ℕ} (h : Module.finrank ℚ_[p] K = N + 1) (hN : 0 < N) : ∃ T : Tower U N,
    ∀ i j (e : i + j + 1 = N), Nonempty (Mul (T.G i (by omega)) (T.G j (by omega)) (T.G N le_rfl)) := by
  obtain ⟨G, w, c, hG, γ⟩ := Tower₄.exists_top (κ := Fin (N + 1)) U (by simp [h])
  rw [h] at γ
  exact Tower₄.nonempty_tower h hN hG hG.size_smul (Tower₄.rigid_of_isMult hG) γ

theorem Tower.exists_iso {U : Unif p K} {N j f : ℕ} (T : Tower U N) (h : j < N) {G : Cover p K (Fin (j + 1))} {r b}
    (hG : G.IsInd f r b) : Nonempty (G.Iso (T.G j h.le)) := Tower₄.nonempty_iso hG (T.isStd j h)

end ArtinSoluble.C.Rec
