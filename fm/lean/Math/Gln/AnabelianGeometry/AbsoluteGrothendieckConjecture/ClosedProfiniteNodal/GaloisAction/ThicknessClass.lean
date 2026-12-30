import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GaloisAction.ActionOnThicknessClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.GaloisAction.VertexAndFlag

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (towerIsoInducesGroupIsos as_lt tower_semilinear_of_semilinear_of_over as_cyc_iff as_tau as_res as_res_val as_flip ac_Mu conjNormal_coe_ker_apply₂ ac_inc ac_D_mul ac_pi_mul ac_mu_mv ac_NE cj_trans_of_conj ac_g_eq)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}

theorem ad_th (hT : EdgeThicknessClassStatement p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G) (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) {v w v' w' : Fin (G.r + 1)} {b1 : FlagAtVertex G v}
    {b2 : FlagAtVertex G w} {b1' : FlagAtVertex G v'} {b2' : FlagAtVertex G w'} {t t' : π.ker} (hE : Edge G b1.1 b2.1 t)
    (hE' : Edge G b1'.1 b2'.1 t') {a : E} {A1 : (C v).M ≃+* (C v').M} {A2 : (C w).M ≃+* (C w').M}
    (M1 : ac_Mu C a v v' A1) (M2 : ac_Mu C ((t' : E)⁻¹ * a * t) w w' A2)
    (c1 : ∀ z : (C v).M, z ∈ ((C v).b b1).1 ↔ A1 z ∈ ((C v').b b1').1)
    (c2 : ∀ z : (C w).M, z ∈ ((C w).b b2).1 ↔ A2 z ∈ ((C w').b b2').1)
    (d1 : ∀ d : π.ker, d ∈ Cyc (G.y b1.1) ↔ MulAut.conjNormal a d ∈ Cyc (G.y b1'.1))
    (d2 : ∀ d : π.ker, d ∈ Cyc (G.y b2.1) ↔ MulAut.conjNormal ((t' : E)⁻¹ * a * t) d ∈ Cyc (G.y b2'.1))
    {u : ProfiniteInt₂} (h1 : (h v : ProfiniteInt₂) * u = h v' * chF π a) (h2 : (h w : ProfiniteInt₂) * u = h w' * chF π a) {s1 : (C v).M} {s2 : (C w).M} (p1 : (C v).Par b1 s1)
    (p2 : (C w).Par b2 s2) {θ θ' : E → ProfiniteInt₂} (hθ : IsThicknessClass C ε h b1 b2 t s1 s2 θ)
    (hθ' : IsThicknessClass C ε h b1' b2' t' (A1 s1) (A2 s2) θ') :
    ∃ m : ProfiniteInt₂, ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G b1'.1, π γ' = π a * π γ * (π a)⁻¹ →
      θ' γ' - u * θ γ = (chF π γ - 1) * m := by
  have hn := (hS hp Γ E π g n α β x k G hH hG).2.2.2.2.1
  have hSt : ∀ γ' ∈ St G b1'.1, a⁻¹ * γ' * a ∈ St G b1.1 := fun γ' hγ' => (ac_NE a hn d1 _).2 (by
    rwa [MulAut.conj_apply, show a * (a⁻¹ * γ' * a) * a⁻¹ = γ' by group])
  have hχ : chF π ((t' : E)⁻¹ * a * t) = chF π a := cyclotomicCharacter_eq_of_proj_eq (by
    rw [map_mul, map_mul, map_inv, show π t = 1 from t.2, show π t' = 1 from t'.2, inv_one, one_mul, mul_one])
  have T0 := hT hp Γ E π g n α β x k G ε C h hH hG hε hC v w b1 b2 t hE
  have T1 := (T0.2.2.2.2.2 s1 s2 p1 p2).2 θ hθ
  refine hθ.elim fun O1 q => q.elim fun O2 q => q.elim fun κ1 q => q.elim fun κ2 q => ?_
  have L1 := ad_loc hS hp hH hG hε hC M1 c1 d1 p1 q.1 q.2.2.1
  have L2 := ad_loc hS hp hH hG hε hC M2 c2 d2 p2 q.2.1 q.2.2.2.1
  refine L1.2.elim fun O3 l1 => l1.elim fun κ3 l1 => L2.2.elim fun O4 l2 => l2.elim fun κ4 l2 => ?_
  have hθ2 : IsThicknessClass C ε h b1' b2' t' (A1 s1) (A2 s2) fun γ' : E => u * θ (a⁻¹ * γ' * a) := by
    refine ⟨O3, O4, κ3, κ4, l1.1, l2.1, l1.2.1, l2.2.1, fun γ' η' hγ' e => ?_⟩
    refine (l1.2.2 γ').elim fun γ q1 => (l2.2.2 η').elim fun η q2 => ?_
    have q3 := q.2.2.2.2 γ η (q1.1 ▸ hSt _ hγ') (by rw [q2.1, q1.1, e]; group)
    change u * θ (a⁻¹ * γ' * a) = _
    rw [← q1.1, q3, q1.2, q2.2, hχ]
    linear_combination κ1 γ * h1 + κ2 η * h2
  have T2 := ((hT hp Γ E π g n α β x k G ε C h hH hG hε hC v' w' b1' b2' t' hE').2.2.2.2.2 _ _ L1.1 L2.1).2 _ hθ2
  refine (T2.2.2.2 θ' hθ').imp fun m hm γ hγ γ' hγ' e => ?_
  have e1 : π (a⁻¹ * γ' * a) = π γ := by
    rw [map_mul, map_mul, map_inv, e]
    group
  have e2 : chF π γ' = chF π γ := by
    unfold chF
    rw [e, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, profiniteCyclotomicChar_conj]
  have g4 : a⁻¹ * γ' * a * γ⁻¹ ∈ St G b1.1 ⊓ π.ker := Subgroup.mem_inf.2
    ⟨(St G b1.1).mul_mem (hSt _ hγ') ((St G b1.1).inv_mem hγ), by
      rw [MonoidHom.mem_ker, map_mul, map_inv, e1, mul_inv_cancel]⟩
  have g5 := T1.2.1 _ (Subgroup.mem_inf.1 g4).1 γ hγ
  rw [T0.2.2.2.1] at g4
  obtain ⟨i, hi, ei⟩ := g4
  rw [Subgroup.subtype_apply] at ei
  rw [inv_mul_cancel_right, ← ei, T1.2.2.1 i hi, cyclotomicCharacter_ker_eq_one, zero_add, one_mul] at g5
  have g6 := hm γ' hγ'
  rw [e2] at g6
  rw [← g5]
  exact g6

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
