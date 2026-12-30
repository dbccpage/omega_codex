import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisAction.VertexAndFlag

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

theorem ac_th (hT : EdgeThicknessClass p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g)
    (hN : Nodes π (nl π.ker) G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) {v w v' w' : Fin (G.r + 1)} {b1 : FlagAtVertex G v}
    {b2 : FlagAtVertex G w} {b1' : FlagAtVertex G v'} {b2' : FlagAtVertex G w'} {t t' : π.ker} (hE : Edge G b1.1 b2.1 t)
    (hE' : Edge G b1'.1 b2'.1 t') {a : E} {A1 : (C v).M ≃+* (C v').M} {A2 : (C w).M ≃+* (C w').M}
    (M1 : ac_Mu C a v v' A1) (M2 : ac_Mu C ((t' : E)⁻¹ * a * t) w w' A2)
    (c1 : ∀ z : (C v).M, z ∈ ((C v).b b1).1 ↔ A1 z ∈ ((C v').b b1').1)
    (c2 : ∀ z : (C w).M, z ∈ ((C w).b b2).1 ↔ A2 z ∈ ((C w').b b2').1)
    (d1 : ∀ d : π.ker, d ∈ Cyc (G.y b1.1) ↔ MulAut.conjNormal a d ∈ Cyc (G.y b1'.1))
    (d2 : ∀ d : π.ker, d ∈ Cyc (G.y b2.1) ↔ MulAut.conjNormal ((t' : E)⁻¹ * a * t) d ∈ Cyc (G.y b2'.1))
    (h1 : h v' = h v) (h2 : h w' = h w) {s1 : (C v).M} {s2 : (C w).M} (p1 : (C v).Par b1 s1)
    (p2 : (C w).Par b2 s2) {θ θ' : E → ℤ_[p]} (hθ : IsThicknessCharacter C ε h b1 b2 t s1 s2 θ)
    (hθ' : IsThicknessCharacter C ε h b1' b2' t' (A1 s1) (A2 s2) θ') :
    ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G b1'.1, π γ' = π a * π γ * (π a)⁻¹ →
      θ' γ' - chE π a * θ γ = (chE π γ - 1) * m := by
  have hn := (hS hp Γ E π g α β k G hH hG hN).2.2.2.1
  have hSt : ∀ γ' ∈ St G b1'.1, a⁻¹ * γ' * a ∈ St G b1.1 := fun γ' hγ' => (ac_NE a hn d1 _).2 (by
    rwa [MulAut.conj_apply, show a * (a⁻¹ * γ' * a) * a⁻¹ = γ' by group])
  have hχ : chE π ((t' : E)⁻¹ * a * t) = chE π a := chE_eq_of_map_eq (by
    rw [map_mul, map_mul, map_inv, show π t = 1 from t.2, show π t' = 1 from t'.2, inv_one, one_mul, mul_one])
  have T0 := hT hp Γ E π g α β k G ε C h hH hG hN hε hC v w b1 b2 t hE
  have T1 := (T0.2.2.2.2.2 s1 s2 p1 p2).2 θ hθ
  refine hθ.elim fun O1 q => q.elim fun O2 q => q.elim fun κ1 q => q.elim fun κ2 q => ?_
  have L1 := ac_loc hS hp hH hG hN hε hC M1 c1 d1 p1 q.1 q.2.2.1
  have L2 := ac_loc hS hp hH hG hN hε hC M2 c2 d2 p2 q.2.1 q.2.2.2.1
  refine L1.2.elim fun O3 l1 => l1.elim fun κ3 l1 => L2.2.elim fun O4 l2 => l2.elim fun κ4 l2 => ?_
  have hθ2 : IsThicknessCharacter C ε h b1' b2' t' (A1 s1) (A2 s2) fun γ' : E => chE π a * θ (a⁻¹ * γ' * a) := by
    refine ⟨O3, O4, κ3, κ4, l1.1, l2.1, l1.2.1, l2.2.1, fun γ' η' hγ' e => ?_⟩
    refine (l1.2.2 γ').elim fun γ q1 => (l2.2.2 η').elim fun η q2 => ?_
    have q3 := q.2.2.2.2 γ η (q1.1 ▸ hSt _ hγ') (by rw [q2.1, q1.1, e]; group)
    change chE π a * θ (a⁻¹ * γ' * a) = _
    rw [← q1.1, q3, q1.2, q2.2, hχ, h1, h2]
    ring
  have T2 := ((hT hp Γ E π g α β k G ε C h hH hG hN hε hC v' w' b1' b2' t' hE').2.2.2.2.2 _ _ L1.1 L2.1).2 _ hθ2
  refine (T2.2.2.2 θ' hθ').imp fun m hm γ hγ γ' hγ' e => ?_
  have e1 : π (a⁻¹ * γ' * a) = π γ := by
    rw [map_mul, map_mul, map_inv, e]
    group
  have e2 : chE π γ' = chE π γ := by
    unfold chE
    rw [e, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have g4 : a⁻¹ * γ' * a * γ⁻¹ ∈ St G b1.1 ⊓ π.ker := Subgroup.mem_inf.2
    ⟨(St G b1.1).mul_mem (hSt _ hγ') ((St G b1.1).inv_mem hγ), by
      rw [MonoidHom.mem_ker, map_mul, map_inv, e1, mul_inv_cancel]⟩
  have g5 := T1.2.1 _ (Subgroup.mem_inf.1 g4).1 γ hγ
  rw [T0.2.2.2.1] at g4
  obtain ⟨i, hi, ei⟩ := g4
  rw [Subgroup.subtype_apply] at ei
  rw [inv_mul_cancel_right, ← ei, T1.2.2.1 i hi, chE_coe_ker_eq_one, zero_add, one_mul] at g5
  have g6 := hm γ' hγ'
  rw [e2] at g6
  rw [← g5]
  exact g6

end
end AbsoluteGrothendieck.NodalSurfaceGroup
