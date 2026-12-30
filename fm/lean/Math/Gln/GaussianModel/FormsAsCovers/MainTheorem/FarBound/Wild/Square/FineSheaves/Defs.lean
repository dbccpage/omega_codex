import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.ThreeReductions

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open Filter Set Transport Long
open Grand.Limit (Divisors)

variable {P I : Type} [Divisors P] {d : ℕ} (X : Summit.Model P d) {H : (convex P).Convex}

def Blurs (l : Filter I) (t : I → Test H) (D : I → Set (P → ℝ)) (h w : I → Deg H) (U : Deg H) (ω : ℝ → ℝ) (c C ε : ℝ) : Prop :=
  ∀ x ∈ Ioc (0 : ℝ) 1, ∀ a ≥ 0, (∀ᶠ i in l, Caps X (t i) (D i) (h i) (U + w i) (C * √·) a) → ∀ᶠ i in l, Caps X (t i) (D i) (h i) (x • U + w i) ω (c * a + ε)

end FormsAsCovers.Summit.Far.Fine
