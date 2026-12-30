import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.PartialFrobenius

namespace ArthurParameters.Spectator.Round

open Plane

variable {k : Type} [Field k] [Infinite k]

structure Model (ℜ : (base k 5).Alg) (q b m : ℕ) where
  K : Type
  [ring : CommRing K]
  [algebra : Algebra k K]
  P : Plane k K q
  R : Rees ℜ (fun j => P.S j j) P.coords
  ι : Type
  [fintype : Fintype ι]
  part : ι → P.Part
  sum : ∑ s, (part s).ε = 1
  Φ : P.Frobenii q b
  fixes {j : ℤ} {x : K} : x ∈ P.S j 0 → Φ.F₂ x = x
  frame (e : ℕ) (h : P.RaisesCoordinatesToPowers (Φ.F₂ ^ e) 1 ((q ^ e) ^ 2)) : ∃ U : Frame (lattice R h 0), U.twist ≤ b ∧ U.c ≤ b ∧ Fintype.card U.ι ≤ b * (q ^ e) ^ 2
  v : ι → Fin m → P.Line
  eigen (s : ι) (i : Fin m) : v s i ∈ Φ.eigen
  other {s t : ι} (i : Fin m) : s ≠ t → (part s).dot (v t i) = 0
  angle (s : ι) : ∃ D > 0, (∀ i, 2 * D ≤ -(part s).dot (v s i) (v s i)) ∧ ∀ i j, i ≠ j → -(part s).dot (v s i) (v s j) ≤ D

attribute [instance] Model.ring Model.algebra Model.fintype

end ArthurParameters.Spectator.Round
