import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GaloisAction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.GaloisAction.ThicknessClass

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

theorem ad_main (hIs : NodalCurveGraphOfGroups.ExtensionIsoFromTowers p) (hS : Stab_Cut p) (hT : EdgeThicknessClassStatement p) : ActionOnCurveDatum p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x k G ε C h hH hG hε hC s
  refine (ad_dat hIs hS hp hH hG hε hC s).elim fun u q => q.elim fun I q => q.elim fun a q => ?_
  have S := hS hp Γ E π g n α β x k G hH hG
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have ha := q.2.2.1
  have hy := q.2.2.2.1
  have hc : ∀ e : E, π e = s → chF π e = chA p s := fun e he => by unfold chF; rw [he]
  have hh : ∀ v : Fin (G.r + 1), (h v : ProfiniteInt₂) * u = h (I.σ v) * chA p s := fun v =>
    hc _ (ha v) ▸ (q.2.2.2.2 v).1
  have k2 := fun v => (q.2.2.2.2 v).2
  choose A hM hb hu using k2
  refine ⟨u, I, A, q.2.1, q.1, fun v => ⟨hh v, ⟨a v, ha v, ac_mu_mv (hM v)⟩, fun e w B he hB => ?_, fun b b' e => ?_⟩, ?_⟩
  · have q1 := vertex_eq_of_same_image S.1 (he.trans (ha v).symm) (hM v).1 hB.1
    have q2 := q1.1
    subst q2
    refine q1.2.elim fun c hc => ⟨rfl, heq_of_eq (hu v B ?_)⟩
    exact hc.2.symm ▸ ad_mv_mul hC hB hc.1
  · have e1 : b' = as_tau I v b := Subtype.ext e
    rw [e1]
    exact hb v b
  · intro v w b1 b2 t b1' b2' t' s1 s2 θ θ' hE hE' e p1 p2 hθ hθ'
    have e1 : b1' = as_tau I v b1 := Subtype.ext e
    have e2 : b2' = as_tau I w b2 := Subtype.ext (((as_flip hE').trans (congrArg MarkedGraphOfGroups.flip e)).trans
      ((I.hfl _).symm.trans (congrArg I.τ (as_flip hE).symm)))
    subst e1 e2
    refine (hy v b1).elim fun d1 r1 => (hy w b2).elim fun d2 r2 => ?_
    have c1 := mem_cyc_iff_conjNormal_mem_cyc_of_unit_pow hH r1.2
    have c3 := mem_cyc_iff_conjNormal_mem_cyc_across_edge hH (S.2.2.2.2.2.2.2.2 _ _ _ hE).1 (S.2.2.2.2.2.2.2.2 _ _ _ hE').1 c1
    have e3 : π (((d1⁻¹ : π.ker) : E) * a v) = s := (ac_pi_mul _ _).trans (ha v)
    have e4 : π ((t' : E)⁻¹ * (((d1⁻¹ : π.ker) : E) * a v) * t) = π (((d2⁻¹ : π.ker) : E) * a w) := by
      rw [ac_pi_mul, map_mul, map_mul, map_inv, e3, ha, show π t = 1 from t.2, show π t' = 1 from t'.2, inv_one,
        one_mul, mul_one]
    refine (ad_same hH e4 (fun _ => flagGroup_self_normalizing S.1 (fun v => (hG.1.1 v).1) hG.1.2.1) (mem_cyc_iff_conjNormal_mem_cyc_of_unit_pow hH r2.2) c3).elim fun j hj => ?_
    have hjD : j ∈ G.D (I.σ w) := Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 (yAt G _ (as_tau I w b2)).2) (hG.1.1 _).1 hj.1
    have M2 := ad_mu_mul hC (ad_mu_mul hC (hM w) (inv_mem r2.1)) hjD
    have R := ad_th hT hS hp hH hG hε hC hE hE' (ad_mu_mul hC (hM v) (inv_mem r1.1)) (hj.2.symm ▸ M2)
      (hb v b1) (hb w b2) c1 c3 (u := u) (by rw [hc _ e3]; exact hh v) (by rw [hc _ e3]; exact hh w) p1 p2 hθ hθ'
    exact R.imp fun m hm γ hγ γ' hγ' e5 => hm γ hγ γ' hγ' (e3.symm ▸ e5)

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
