import Gln.GaussianModel.AllRanks.Twisted.MatrixAction
import Gln.GaussianModel.AllRanks.Twisted.OscillatingProfiles

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω : Lin}

def congruenceRel (K X Y : Ω.Sub Unit) : Ω.Sub (Unit ⊕ Unit) := X.prod Y ⊓ K.comap (.fst - .snd)

@[simp] theorem rel_congruence_iff {K X Y : Ω.Sub Unit} {x y} : (congruenceRel K X Y).Rel x y ↔ (x ∈ X ∧ y ∈ Y) ∧ x - y ∈ K := by
  rw [congruenceRel, rel_inf, rel_prod]; simp [Lin.Sub.Rel]

def cross (X P B B' : Ω.Sub Unit) : Ω.Sub (Unit ⊕ Unit) := (congruenceRel B X P).relComp (congruenceRel B' P X)

def Quad.cross {G : HaarGroup} (q : Quad G) (K : PhaseProfile G → Ω.Sub Unit) (θ : Circle) : Ω.Sub (Unit ⊕ Unit) :=
  Twisted.cross (K (q.zeros.turn θ)) (K (.flat q.ψ)) (K (q.cell.turn θ)) (K (.flat q.β))

def Presents [Tensor Ω] (k : SubField Ω) (δ : ℝ) (R : Ω.Sub (Unit ⊕ Unit)) (a : Auto Ω) : Prop :=
  ∃ (τ : Auto Ω) (Q : Ω.Sub Unit), k τ.1.graph ∧ k Q ∧ Q ≠ ⊥ ∧ Indep a.1.graph Q ∧ dist (τ • R) (a.1.graph ⊓ Q.pow _) ≤ δ * rk Q

end Grand.Twisted
