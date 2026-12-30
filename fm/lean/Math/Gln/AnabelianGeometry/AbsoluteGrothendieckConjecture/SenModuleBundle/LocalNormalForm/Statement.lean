import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.Loc

open AbsoluteGrothendieck.SenModuleBundle.Stmt

def matrixLeibnizRule : Prop :=
  ∀ (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (d : Derivation K A A) (m n l : ℕ)
    (M : Matrix (Fin m) (Fin n) A) (N : Matrix (Fin n) (Fin l) A),
    (M * N).map d = M.map d * N + M * N.map d

def quotientsOfNormalFormAlgebraic : Prop :=
  ∀ (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (d : Derivation K A A) (x : A), d x = 1 →
  ∀ (R : ℕ) (T g h : Matrix (Fin R) (Fin R) A) (Q : Finset (Fin R)), g * h = 1 → h * g = 1 →
    g.map (fun f => x * d f) + T * g = g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) →
    senQuadraticRelation x T
        (g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) * h * (g.map d * h)
          + g.map d * h * (g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) * h)
          - g.map d * h - x • (g.map d * h * (g.map d * h))) ∧
      senDerivativeRelation x d T
        (g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) * h * (g.map d * h)
          + g.map d * h * (g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) * h)
          - g.map d * h - x • (g.map d * h * (g.map d * h)))
        ((1 - g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) * h) *
            (g.map d * h * (g.map d * h) - (g.map d * h).map d)
          - 2 • (g.map d * h * (g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) * h) * (g.map d * h))
          + x • (g.map d * h * (g.map d * h * (g.map d * h) - (g.map d * h).map d)))

end AbsoluteGrothendieck.SenModuleBundle.Loc
