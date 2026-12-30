import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s : F} (h : IsDiscParameter₂ v D L W s)
include h
theorem IsDiscParameter₂.sA : s ∈ W.A := h.2.2.2.2.2.fst
theorem IsDiscParameter₂.mL {a} (m : a ∈ W.A) : a ∈ L := ((h.2.2.1 a).1 m).1
theorem IsDiscParameter₂.le {a} (m : a ∈ W.A) : v a ≤ 1 := ((h.2.2.1 a).1 m).2.1
theorem IsDiscParameter₂.dA {a} (m : a ∈ W.A) : ∃ b ∈ W.A, b * D s = D a := by
  obtain ⟨_, φ, -, q, -⟩ := h.2.2.2.2.2
  obtain ⟨-, -, -, b, e, -⟩ := q ⟨a, m⟩
  exact ⟨b, b.2, e⟩
theorem IsDiscParameter₂.d0 {x} (m : x ∈ L) (d : D x = 1) : D s ≠ 0 := fun e => by
  obtain ⟨b, mb, b0, o⟩ := (h.2.2.2.2.1 x m).1
  obtain ⟨_, -, e1⟩ := h.dA mb
  obtain ⟨_, -, e2⟩ := h.dA o
  rw [e, mul_zero] at e1 e2
  rw [D.leibniz, ← e1, d] at e2
  exact b0 (by simpa using e2.symm)
end ProPGrothendieck.CurveTowers.T.L
