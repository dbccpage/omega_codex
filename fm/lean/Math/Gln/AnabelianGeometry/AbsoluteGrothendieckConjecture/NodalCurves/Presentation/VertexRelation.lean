import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.CuspExponents

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {n k : ℕ}

def flagGeneratorInVertexGroup (G : CuspidalGraphOfGroups F k n) {v : Fin (G.r + 1)} (b : {b : GraphFlag k n // G.vx b = v}) : G.D v :=
  ⟨G.y b.1, by obtain ⟨b, hb⟩ := b; subst hb; exact G.hy b⟩

theorem vertex_family_at_flag (G : CuspidalGraphOfGroups F k n) {X : Type} (c : ∀ v : Fin (G.r + 1), G.D v → X) (v : Fin (G.r + 1))
    (b : {b : GraphFlag k n // G.vx b = v}) : c v (flagGeneratorInVertexGroup G b) = c (G.vx b.1) (G.yD b.1) := by
  obtain ⟨b, rfl⟩ := b
  rfl

variable {x : Fin n → F}

theorem vertex_flag_sum_eq_zero (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x) (Λ : GraphFlag k n → ZMod p)
    (hΛ : ∀ b, Λ b ≠ 0 ∧ ∀ c : G.D (G.vx b) → ZMod p, ps_Add c → c (flagCusp G b) = Λ b * c (G.yD b))
    (v : Fin (G.r + 1)) (c : G.D v → ZMod p) (hc : ps_Add c) :
    ∑ b : {b : GraphFlag k n // G.vx b = v}, Λ b.1 * c (flagGeneratorInVertexGroup G b) = 0 := by
  have key : ∀ (w : Fin (G.r + 1)) (b : {b : GraphFlag k n // G.vx b = w}) (c : G.D w → ZMod p), ps_Add c →
      c (G.z w ((G.ev w).symm b)) = Λ b.1 * c (flagGeneratorInVertexGroup G b) := by
    rintro w ⟨b, rfl⟩ c hc
    exact (hΛ b).2 c hc
  have h0 := ps_add_rel hc (G.α v) (G.β v) (G.z v)
  rw [(hS.1 v).2.1.2.2.1, ps_add_one hc] at h0
  rw [← Equiv.sum_comp (G.ev v).symm] at h0
  simp only [key v _ c hc] at h0
  exact h0.symm

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
