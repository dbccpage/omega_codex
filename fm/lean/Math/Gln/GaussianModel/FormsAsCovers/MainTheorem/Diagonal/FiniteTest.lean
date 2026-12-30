import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.RegularLatticeScales
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.Defs

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open Grand.Limit Filter
open Transport (value size IsThick)

variable {P I : Type} [Divisors P] {d : ℕ}

abbrev widen {H h : (convex P).Convex} (dom : H.1 ∈ Deg h) : Deg H →ₗ[ℝ] Deg h := IsPull.deg (pull := id) ⟨fun p => .inl ⟨p, fun _ => rfl⟩, id⟩ dom

def NearlyFinite [NeZero d] (X : Model P d) (𝓖 : Filter (P → P)) (l : Filter I) {H : I → (convex P).Convex} (p : ∀ i, Deg (H i)) (t : ∀ i, Transport.Test (H i)) : Prop :=
  ∃ M > (0 : ℝ), ∀ ε > 0, ∃ Λ ∈ 𝓖, ∃ s ∈ l, ∀ ⦃J : Type⦄ ⦃𝒰 : Filter J⦄ ⦃f : J → I⦄ ⦃h : J → (convex P).Convex⦄ (dom : ∀ j, (H (f j)).1 ∈ Deg (h j)), Tendsto f 𝒰 l →
    (∀ j, f j ∈ s ∧ (h j).1 = p (f j)) → ∃ T : ∀ j, PartialClassEmbedding.Test (X.self.all.axes (h j)), (∀ j, (T j).IsPlain ∧ (T j).γ = (convex P).polar (h j)) ∧
      (∀ j ⦃Y : X.Over⦄ ⦃E : Y.Cx (h j)⦄, IsThick E → |value (T j).lin E| ≤ size ((convex P).polar (h j)) E ∧
        |t (f j) (E.obj.chi <| widen (dom j) ·) - M * value (T j).lin E| ≤ ε * size ((convex P).polar (h j)) E) ∧
      ∀ ρ : J → Λ, ∃ (q : J → _) (D : ∀ j, PartialClassEmbedding.Test (X.self.all.axes (q j))), (∀ j, LatticeTranslates.Differs (T j) (ρ j) 2 (D j)) ∧
        ∀ ⦃κ : Type⦄ (z : ∀ j, κ → Deg (q j)), HasDeepNorm X 𝒰 D z (ε / M)

end FormsAsCovers.Summit.Diagonal
