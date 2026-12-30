import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.LocalPairing.Layer

namespace ArtinSoluble.D
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {𝒯 : Torus Y L}
  {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [CompleteSpace C]

theorem Torus.Spans.hol_zero (hS : 𝒯.Spans) (h : P.P9_2 p) {τ} {y : P.Chars p (Fin 𝒯.k) → C} (hy : P.HolOn (𝒯.X τ) y)
    (h0 : ∀ χ ∈ 𝒯.X τ, ∃ θ, IsOfFinOrder θ ∧ y (θ * χ) = 0) : ∀ χ ∈ 𝒯.X τ, y χ = 0 := by
  intro χ hχ
  obtain ⟨Λ, l⟩ := Tests.exists_layer 𝒯 hS
  have e : Λ.coset {τ} χ = 𝒯.X τ := (Set.ext fun ξ => forall_eq.trans (forall₃_congr fun w s o => by
    rw [(l.X τ).ge hχ w s o])).trans (l.X τ)
  have : Fact (1 < D.f) := ⟨by have := D.three_le; omega⟩
  rw [← e] at hy h0 hχ
  exact h _ this.out.le C _ Λ _ (Set.singleton_ne_univ τ) χ y hy h0 χ hχ

end ArtinSoluble.D
