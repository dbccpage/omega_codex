import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.ContractedGraph

namespace AbsoluteGrothendieck.ClosedGroupLevels.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt AbsoluteGrothendieck.LevelTreeComparison.Gd
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  {k k' n : ℕ}
variable (G : CuspidalGraphOfGroups F k n) {r : ℕ} (φ : Fin (r + 1) → Fin (G.r + 1)) (ρ : Fin (G.r + 1) → Fin (r + 1))
  (σ : Fin (G.r + 1) → F) (ε : Fin k' → Fin k) (hσ : ∀ v, ∀ d ∈ G.D v, σ v * d * (σ v)⁻¹ ∈ G.D (φ (ρ v)))
  (E : ∀ v, {b : GraphFlag k n // G.vx b = φ v} ≃ {b : GraphFlag k' n // ρ (G.vx (flagInclusion n ε b)) = v})

theorem sur_contractedGraph (hε : Function.Injective ε) (hK : ∀ u : Fin (G.r + 1), (φ (ρ u) = u ∧ σ u = 1) ∨ ∃ e : Fin k,
      (∀ e' : Fin k', ε e' ≠ e) ∧ σ (G.vt e) * G.t e * (σ (G.vo e))⁻¹ = 1 ∧ σ (φ (ρ u)) = 1 ∧
      ((G.vo e = u ∧ G.vt e = φ (ρ u)) ∨ (G.vt e = u ∧ G.vo e = φ (ρ u))))
    (hU : NodalSurfaceGroup.JumpMapSurjective p G) : NodalSurfaceGroup.JumpMapSurjective p (contractedGraph G φ ρ σ ε hσ E) := by
  intro h h1 h2
  let h0 : Fin k → F → ZMod p := Function.extend ε (fun e' f => h e' (f * (σ (G.vt (ε e')))⁻¹)) 0
  have ha : ∀ e', h0 (ε e') = fun f => h e' (f * (σ (G.vt (ε e')))⁻¹) := fun e' => hε.extend_apply _ _ e'
  have hb : ∀ e, (¬ ∃ e', ε e' = e) → h0 e = 0 := fun e he => Function.extend_apply' _ _ _ he
  obtain ⟨A, a1, a2, a3⟩ := hU h0 (fun e => by
      by_cases he : ∃ e', ε e' = e
      · obtain ⟨e', rfl⟩ := he
        rw [ha]
        exact (h1 e').comp_continuous (continuous_id.mul continuous_const)
      · rw [hb e he]
        exact IsLocallyConstant.const _)
    (fun e f d hd => by
      by_cases he : ∃ e', ε e' = e
      · obtain ⟨e', rfl⟩ := he
        rw [ha]
        refine Eq.trans ?_ (h2 e' (f * (σ (G.vt (ε e')))⁻¹) _ (pt_conj_mem (σ (G.vt (ε e'))) hd))
        show h e' _ = h e' _
        congr 1
        group
      · rw [hb e he]
        rfl)
  have key : ∀ (u : Fin (G.r + 1)) (f : F), A (φ (ρ u)) f = A u (f * σ u) := by
    intro u f
    rcases hK u with ⟨b1, b2⟩ | ⟨e, b1, b2, b3, b4⟩
    · rw [b1, b2, mul_one]
    have c1 := a3 e (f * σ (G.vt e))
    rw [hb e fun ⟨e', h⟩ => b1 e' h, mul_assoc, mul_inv_eq_one.1 b2] at c1
    have c2 : A (G.vt e) (f * σ (G.vt e)) = A (G.vo e) (f * σ (G.vo e)) := sub_eq_zero.1 c1
    rcases b4 with ⟨c3, c4⟩ | ⟨c3, c4⟩
    · rw [c3, c4, b3, mul_one] at c2
      exact c2
    · rw [c3, c4, b3, mul_one] at c2
      exact c2.symm
  refine ⟨fun v => A (φ v), fun v => a1 _, fun v => a2 _, fun e f => ?_⟩
  show A (φ (ρ (G.vt (ε e)))) f - A (φ (ρ (G.vo (ε e))))
    (f * (σ (G.vt (ε e)) * G.t (ε e) * (σ (G.vo (ε e)))⁻¹)) = h e f
  have c1 := a3 (ε e) (f * σ (G.vt (ε e)))
  rw [ha] at c1
  simp only [mul_inv_cancel_right] at c1
  rw [key, key, ← c1]
  congr 2
  group

end
end AbsoluteGrothendieck.ClosedGroupLevels.Gd
