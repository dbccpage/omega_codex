import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.ConnectedUniqueness

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights Module
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] {n k : ℕ}

abbrev ps_I (G : CuspidalGraphOfGroups F k n) : Type :=
  (Σ v : Fin (G.r + 1), Fin (G.gv v)) ⊕ (Σ v : Fin (G.r + 1), Fin (G.gv v)) ⊕ (Fin k ⊕ Fin n) ⊕ Fin k

def flagValueMap (G : CuspidalGraphOfGroups F k n) : GraphFlag k n → ((ps_I G → ZMod p) →ₗ[ZMod p] ZMod p)
  | Sum.inl (e, false) => LinearMap.proj (Sum.inr (Sum.inr (Sum.inl (Sum.inl e))))
  | Sum.inl (e, true) => -LinearMap.proj (Sum.inr (Sum.inr (Sum.inl (Sum.inl e))))
  | Sum.inr j => LinearMap.proj (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))

def vertexRelationMap (G : CuspidalGraphOfGroups F k n) (Λ : GraphFlag k n → ZMod p) : (ps_I G → ZMod p) →ₗ[ZMod p] (Fin (G.r + 1) → ZMod p) :=
  LinearMap.pi fun v => ∑ b : {b : GraphFlag k n // G.vx b = v}, Λ b.1 • flagValueMap G b.1

theorem ps_R_apply (G : CuspidalGraphOfGroups F k n) (Λ : GraphFlag k n → ZMod p) (w : ps_I G → ZMod p) (v : Fin (G.r + 1)) :
    vertexRelationMap G Λ w v = ∑ b : {b : GraphFlag k n // G.vx b = v}, Λ b.1 * flagValueMap G b.1 w := by
  simp [vertexRelationMap]

theorem ps_card_I (G : CuspidalGraphOfGroups F k n) :
    Fintype.card (ps_I G) = 2 * (∑ v : Fin (G.r + 1), G.gv v) + 2 * k + n := by
  simp only [ps_I, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; ring

theorem ps_eps_leg (G : CuspidalGraphOfGroups F k n) (j : Fin n) (b : GraphFlag k n) :
    flagValueMap (p := p) G b (Pi.single (Sum.inr (Sum.inr (Sum.inl (Sum.inr j)))) 1) =
      if b = Sum.inr j then 1 else 0 := by
  rcases b with ⟨e, _ | _⟩ | j' <;> simp [flagValueMap, Pi.single_apply]

theorem ps_eps_edge (G : CuspidalGraphOfGroups F k n) (e : Fin k) (b : GraphFlag k n) :
    flagValueMap (p := p) G b (Pi.single (Sum.inr (Sum.inr (Sum.inl (Sum.inl e)))) 1) =
      (if b = Sum.inl (e, false) then 1 else 0) - (if b = Sum.inl (e, true) then 1 else 0) := by
  rcases b with ⟨e', _ | _⟩ | j' <;> simp [flagValueMap, Pi.single_apply, eq_comm]

theorem ps_R_dual (G : CuspidalGraphOfGroups F k n) (Λ : GraphFlag k n → ZMod p) (m : Fin (G.r + 1) → ZMod p)
    (w : ps_I G → ZMod p) :
    ∑ v, vertexRelationMap G Λ w v * m v = ∑ b : GraphFlag k n, Λ b * flagValueMap G b w * m (G.vx b) := by
  simp only [ps_R_apply, Finset.sum_mul]
  rw [← Fintype.sum_fiberwise G.vx]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => ?_
  rw [b.2]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
