import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.FlowCharacter

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n k : ℕ} {α β : Fin g → F}
  {x : Fin n → F}

theorem ps_hom_rel (hM : MarkSys p α β x) {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) : ∑ c, l (x c) = 0 := by
  let L : F →* Multiplicative ℤ_[p] :=
    { toFun := fun f => Multiplicative.ofAdd (l f)
      map_one' := by
        have h := hl.2 1 (Subgroup.mem_top _) 1 (Subgroup.mem_top _)
        rw [mul_one] at h
        show Multiplicative.ofAdd (l 1) = Multiplicative.ofAdd 0
        congr 1
        linear_combination -h
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (l (a * b)) = Multiplicative.ofAdd (l a + l b)
        rw [hl.2 a (Subgroup.mem_top _) b (Subgroup.mem_top _)] }
  have h := congrArg (fun w => Multiplicative.toAdd (L w)) hM.2.2.1
  simp only [ps_map_rel, AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.toAdd_rel_eq_sum, map_one, toAdd_one] at h
  exact h

theorem ps_flow_rel (hM : MarkSys p α β x) (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x)
    (hPP : G.IsProPPresentation p) (Λ : GraphFlag k n → ℤ_[p]ˣ) (dd : GraphFlag k n → F)
    (hΛ : ∀ b, dd b ∈ G.D (G.vx b) ∧ IsPadicPower₄ p (G.y b) (Λ b) ((dd b)⁻¹ * flagCusp G b * dd b))
    (μ : Fin n → ℤ_[p]ˣ) (tt : Fin n → F) (hμ : ∀ j, IsPadicPower₄ p (G.y (Sum.inr j)) (μ j) (tt j * x j * (tt j)⁻¹))
    (ξ : GraphFlag k n → ℤ_[p]) (hξe : ∀ e, ξ (Sum.inl (e, true)) = -ξ (Sum.inl (e, false)))
    (hξv : ∀ v, ∑ b : {b : GraphFlag k n // G.vx b = v}, (Λ b.1 : ℤ_[p]) * ξ b.1 = 0) :
    ∑ j, (μ j : ℤ_[p]) * ξ (Sum.inr j) = 0 := by
  obtain ⟨l, hl, hly⟩ := ps_flow G hS hPP Λ dd hΛ ξ hξe hξv
  rw [← ps_hom_rel hM hl]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hly, ← character_padicPower hl (hμ j), AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble.phi_conj p hl]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
