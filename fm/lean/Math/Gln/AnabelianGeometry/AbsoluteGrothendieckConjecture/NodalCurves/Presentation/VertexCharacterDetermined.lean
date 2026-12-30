import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.VertexRelation

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {n k : ℕ} {x : Fin n → F}

theorem character_cusp_eq_mul_flagGenerator (G : CuspidalGraphOfGroups F k n) (Λ : GraphFlag k n → ZMod p)
    (hΛ : ∀ b, Λ b ≠ 0 ∧ ∀ c : G.D (G.vx b) → ZMod p, ps_Add c → c (flagCusp G b) = Λ b * c (G.yD b))
    (w : Fin (G.r + 1)) (b : {b : GraphFlag k n // G.vx b = w}) (c : G.D w → ZMod p) (hc : ps_Add c) :
    c (G.z w ((G.ev w).symm b)) = Λ b.1 * c (flagGeneratorInVertexGroup G b) := by
  obtain ⟨b, rfl⟩ := b
  exact (hΛ b).2 c hc

theorem vertex_character_ext (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x) (Λ : GraphFlag k n → ZMod p)
    (hΛ : ∀ b, Λ b ≠ 0 ∧ ∀ c : G.D (G.vx b) → ZMod p, ps_Add c → c (flagCusp G b) = Λ b * c (G.yD b))
    (v : Fin (G.r + 1)) (l₁ l₂ : G.D v → ZMod p) (h₁ : ps_Add l₁) (h₂ : ps_Add l₂)
    (c₁ : IsLocallyConstant l₁) (c₂ : IsLocallyConstant l₂) (ha : ∀ i, l₁ (G.α v i) = l₂ (G.α v i))
    (hb : ∀ i, l₁ (G.β v i) = l₂ (G.β v i))
    (hy : ∀ b : {b : GraphFlag k n // G.vx b = v}, l₁ (flagGeneratorInVertexGroup G b) = l₂ (flagGeneratorInVertexGroup G b)) : l₁ = l₂ := by
  refine ps_mark_uniq (hS.1 v).2.1 h₁ h₂ c₁ c₂ ha hb fun j => ?_
  have e : j = (G.ev v).symm (G.ev v j) := ((G.ev v).symm_apply_apply j).symm
  rw [e, character_cusp_eq_mul_flagGenerator G Λ hΛ v _ l₁ h₁, character_cusp_eq_mul_flagGenerator G Λ hΛ v _ l₂ h₂, hy]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
