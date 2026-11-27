/-!
# Finite Cochain Complex and Hodge Laplacians on the Single Oriented 2-Simplex `Δ²`

Formalizes the finite cochain linear algebra `C⁰ → C¹ → C²` on `Δ²` over `Rat`
(`C⁰ = Rat³`, `C¹ = Rat³`, `C² = Rat`): `d₁ ∘ d₀ = 0` and the combinatorial
Laplacian identity `Δ₁ = d₀ d₀* + d₁* d₁ = 3 I₃`.

Does **not** formalize continuous spacetime supersymmetry (SUSY) or a
spacetime supermultiplet.
-/

namespace GR002.HodgeDiracSUSY

def d0_eval (alpha : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (-alpha.1 + alpha.2.1, -alpha.2.1 + alpha.2.2, -alpha.2.2 + alpha.1)

def d1_eval (omega : Rat × Rat × Rat) : Rat :=
  omega.1 + omega.2.1 + omega.2.2

theorem d1_d0_nilpotent (alpha : Rat × Rat × Rat) :
    d1_eval (d0_eval alpha) = 0 := by
  dsimp [d1_eval, d0_eval]
  grind

def d0_adjoint_eval (w : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (-w.1 + w.2.2, w.1 - w.2.1, w.2.1 - w.2.2)

def d1_adjoint_eval (x : Rat) : Rat × Rat × Rat := (x, x, x)

def add3 (u v : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

def delta1_filled (w : Rat × Rat × Rat) : Rat × Rat × Rat :=
  add3 (d0_eval (d0_adjoint_eval w)) (d1_adjoint_eval (d1_eval w))

theorem delta1_is_3_identity (w : Rat × Rat × Rat) :
    delta1_filled w = (3 * w.1, 3 * w.2.1, 3 * w.2.2) := by
  dsimp [delta1_filled, add3, d0_eval, d0_adjoint_eval,
    d1_adjoint_eval, d1_eval]
  apply Prod.ext
  · grind
  · apply Prod.ext <;> grind

def delta0_filled (alpha : Rat × Rat × Rat) : Rat × Rat × Rat :=
  d0_adjoint_eval (d0_eval alpha)

theorem delta0_is_3_minus_sum (alpha : Rat × Rat × Rat) :
    let s := alpha.1 + alpha.2.1 + alpha.2.2
    delta0_filled alpha = (3 * alpha.1 - s, 3 * alpha.2.1 - s, 3 * alpha.2.2 - s) := by
  dsimp [delta0_filled, d0_adjoint_eval, d0_eval]
  apply Prod.ext
  · grind
  · apply Prod.ext <;> grind

end GR002.HodgeDiracSUSY
