import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Classification.ParameterChange

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}

theorem thicknessClass_sub_eq_coboundary_of_parameter_change (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) {h0 : Fin (G.r + 1) → ProfiniteInt₂ˣ} (hC : IsCurveStabilizerProfinite C ε h0) {v w : Fin (G.r + 1)} {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w}
    {t : π.ker} (hE : Edge G b1.1 b2.1 t) {s1 s1' : (C v).M} {s2 s2' : (C w).M} (p1 : (C v).Par b1 s1)
    (p1' : (C v).Par b1 s1') (p2 : (C w).Par b2 s2) (p2' : (C w).Par b2 s2') {θ θ' : E → ProfiniteInt₂}
    (a : IsThicknessClass C ε h b1 b2 t s1 s2 θ) (a' : IsThicknessClass C ε h b1 b2 t s1' s2' θ') {u1 u2 : Qb p} {l1 l2 : Γ → ProfiniteInt₂}
    (k1 : IsProfiniteKummerCocycle ε u1 l1) (k2 : IsProfiniteKummerCocycle ε u2 l2)
    (v1 : ((C v).b b1).1.valuation (s1' / s1 - algebraMap (Qb p) (C v).M u1) < 1)
    (v2 : ((C w).b b2).1.valuation (s2' / s2 - algebraMap (Qb p) (C w).M u2) < 1) :
    ∃ m : ProfiniteInt₂, ∀ γ ∈ St G b1.1, θ' γ - θ γ - h v * l1 (π γ) - h w * l2 (π γ) = (chF π γ - 1) * m := by
  obtain ⟨O1, O2, κ1, κ2, o1, o2, c1, c2, d⟩ := a
  obtain ⟨O3, O4, κ3, κ4, o3, o4, c3, c4, d'⟩ := a'
  obtain ⟨m1, e1⟩ := kummerCocycle_sub_eq_coboundary_of_parameter_change hK hS hp hH hG hε hC p1 p1' o1 o3 c1 c3 k1 v1
  obtain ⟨m2, e2⟩ := kummerCocycle_sub_eq_coboundary_of_parameter_change hK hS hp hH hG hε hC p2 p2' o2 o4 c2 c4 k2 v2
  have S2 := ((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2.2 _ _ _ hE).2
  refine ⟨h v * m1 + h w * m2, fun γ hγ => ?_⟩
  have n1 := flagStabiliser_le_vertexStabiliser₂ hS hp hH hG b1 hγ
  have n2 := flagStabiliser_le_vertexStabiliser₂ hS hp hH hG b2 ((S2 _).1 hγ)
  have e3 : π ((t : E)⁻¹ * γ * t) = π γ := by
    rw [map_mul, map_mul, map_inv, show π t = 1 from t.2, inv_one, one_mul, mul_one]
  have q1 : κ3 ⟨γ, n1⟩ - κ1 ⟨γ, n1⟩ - (chF π γ - 1) * m1 = l1 (π γ) := e1 ⟨γ, n1⟩ hγ
  have q2 : κ4 ⟨_, n2⟩ - κ2 ⟨_, n2⟩ - (chF π ((t : E)⁻¹ * γ * t) - 1) * m2 = l2 (π ((t : E)⁻¹ * γ * t)) :=
    e2 ⟨_, n2⟩ ((S2 _).1 hγ)
  rw [chF_eq_of_proj_eq e3, e3] at q2
  have q3 : θ γ = _ := d ⟨γ, n1⟩ ⟨_, n2⟩ hγ rfl
  have q4 : θ' γ = _ := d' ⟨γ, n1⟩ ⟨_, n2⟩ hγ rfl
  rw [q3, q4]
  linear_combination (h v : ProfiniteInt₂) * q1 + (h w : ProfiniteInt₂) * q2

theorem thicknessClass_swap_flags (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    {v w : Fin (G.r + 1)} {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w}
    {t : π.ker} (hE : Edge G b1.1 b2.1 t) {s1 : (C v).M} {s2 : (C w).M} {θ : Γ → ProfiniteInt₂}
    (a : IsThicknessClass C ε h b1 b2 t s1 s2 fun γ => θ (π γ)) : IsThicknessClass C ε h b2 b1 t⁻¹ s2 s1 fun γ => θ (π γ) := by
  obtain ⟨O1, O2, κ1, κ2, o1, o2, c1, c2, d⟩ := a
  have S2 := ((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2.2 _ _ _ hE).2
  refine ⟨O2, O1, κ2, κ1, o2, o1, c2, c1, fun γ γ' hγ e => ?_⟩
  have e1 : (γ : E) = (t : E)⁻¹ * γ' * t := by rw [e, Subgroup.coe_inv]; group
  have q := d γ' γ ((S2 _).2 (e1 ▸ hγ)) e1
  have e3 : π γ = π γ' := by
    rw [e1, map_mul, map_mul, map_inv, show π t = 1 from t.2, inv_one, one_mul, mul_one]
  beta_reduce at q ⊢
  rw [e3, q, add_comm]

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
