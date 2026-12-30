import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.WeakLimitNorm

namespace FormsAsCovers.Summit.Far.Short

open Grand.Limit (Divisors IsConvex)

structure Contracts {P : Type} [Divisors P] (mid : P → P) (Φ u : P → ℝ) : Prop where
  convex : IsConvex Φ
  nonneg : 0 ≤ Φ
  flat : Φ ∘ mid = Φ
  apart (p : P) : 0 < u p → Φ p = 0

end FormsAsCovers.Summit.Far.Short
