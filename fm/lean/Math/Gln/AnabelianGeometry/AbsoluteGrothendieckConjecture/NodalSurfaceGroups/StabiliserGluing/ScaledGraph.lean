import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.Uniqueness

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {k n : ℕ}

abbrev ex_sc (G : CuspidalGraphOfGroups F k n) (w : ∀ b : GraphFlag k n, G.D (G.vx b)) : CuspidalGraphOfGroups F k n :=
  { G with y := fun b : GraphFlag k n => w b, hy := fun b : GraphFlag k n => (w b).2 }

theorem padicPow_edge_relation {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] {s a b a' b' : P}
    {u : ℤ_[p]} (ha : IsPadicPower₄ p a u a') (hb : IsPadicPower₄ p b u b') (h : s * a * s⁻¹ * b = 1) : s * a' * s⁻¹ * b' = 1 := by
  have h1 := padicPower_conj s ha
  rw [eq_inv_of_mul_eq_one_left h] at h1
  rw [padicPower_unique h1 (padicPower_inv_inv hb), inv_mul_cancel]

variable {G : CuspidalGraphOfGroups F k n} {w : ∀ b : GraphFlag k n, G.D (G.vx b)} {u : ℤ_[p]ˣ}

theorem ex_sc_rel (hw : ∀ b : GraphFlag k n, IsPadicPower₄ p (G.yD b) u (w b)) (hR : ex_Rel G) : ex_Rel (ex_sc G w) := fun e =>
  padicPow_edge_relation (padicPower_map (G.D _).subtype continuous_subtype_val (hw _))
    (padicPower_map (G.D _).subtype continuous_subtype_val (hw _)) (hR e)

theorem ex_sc_pres (hw : ∀ b : GraphFlag k n, IsPadicPower₄ p (G.yD b) u (w b)) (hP : G.IsProPPresentation p) : (ex_sc G w).IsProPPresentation p := by
  intro P _ _ _ _ _ _ hp φ s hφ hc
  exact hP P hp φ s hφ fun e =>
    padicPow_edge_relation (padicPower_map (φ _) (hφ _) (padicPower_symm (hw _))) (padicPower_map (φ _) (hφ _) (padicPower_symm (hw _))) (hc e)

end
end AbsoluteGrothendieck.NodalSurfaceGroup
