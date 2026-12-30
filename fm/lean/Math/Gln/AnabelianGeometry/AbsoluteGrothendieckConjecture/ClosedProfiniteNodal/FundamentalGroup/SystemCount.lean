import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.FundamentalGroup.Systems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Amalgamation.FundamentalGroupExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.FundamentalGroupSignature

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Cmp Over)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (graphSystem₂ graphSystemRelations ProfiniteVertexGroupsMarked IsProfiniteFundamentalGroup systemOfGraphMap_flag_apply)
open AbsoluteGrothendieck.ClosedProPSurfaceNodal (graphWithLegs graphWithLegs_leg_eq_last graphWithLegs_ev_symm_inl)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
noncomputable section

def HyperbolicPuncturedGroupsExist : Prop := ∀ g n : ℕ, 1 ≤ n → 3 ≤ 2 * g + n → ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F)
    (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
    (a b : Fin g → F) (z : Fin n → F), PreAll a b z

abbrev surfaceRelationSolutions₂ (g : ℕ) (P : Type) [Group P] : Type := {u : (Fin g → P) × (Fin g → P) // rel u.1 u.2 (nl P) = 1}

theorem exists_bijective_surfaceRelationSolutions_prod_systems (hE : HyperbolicPuncturedGroupsExist) {k : ℕ} (S : NodalGraphShape k 0) (hS : (graphWithLegs S).IsStableConnectedWithLeg) {g : ℕ}
    (hg : (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r) (P : Type) [Group P] [Finite P] :
    ∃ Ω : surfaceRelationSolutions₂ g P × (Fin S.r → P) → {τ : graphSystem₂ S P // graphSystemRelations τ}, Function.Bijective Ω := by
  choose D _ _ _ _ _ _ a b z hz using fun v : Fin (S.r + 1) =>
    hE (S.gv v) (S.nv v + 1) (Nat.le_add_left _ _) (hS.2.1 v)
  let y : ∀ v : Fin (S.r + 1), (graphWithLegs S).Fa v → D v := fun v f => z v (((graphWithLegs S).ev v).symm f)
  have hV : ProfiniteVertexGroupsMarked (S := graphWithLegs S) y a b := fun v => by
    simpa only [y, Equiv.symm_apply_apply] using hz v
  obtain ⟨G, _, _, _, _, _, _, j, s, hU⟩ := NodalCurveGraphOfGroups.profiniteFundamentalGroupExists_holds k _ (graphWithLegs S) D y hS
  obtain ⟨g', A, B, x, hX, hc, hx⟩ := NodalCurveGraphOfGroups.surfaceSystem_fundamentalGroup_type k _ (graphWithLegs S) D y a b G j s hS hV hU
  obtain rfl : g' = g := by
    change (∑ v : Fin (S.r + 1), S.gv v) + k = g' + S.r at hc
    omega
  have kill : ∀ (ψ : G →* P) (q : Fin S.r → P) (v : Fin (S.r + 1)),
      (systemOfHomAndConj (S := graphWithLegs S) y a b j s ψ q).ξ (Sum.inr v) = 1 ↔ ψ (x v) = 1 := fun ψ q v => by
    obtain ⟨u, hu⟩ := isConj_iff.1 (hx v)
    rw [← hu, map_mul, map_mul, map_inv, conj_eq_one_iff]
    change conjVertexHom (S := graphWithLegs S) j ψ (Fin.cons 1 q) v (y v ⟨Sum.inr v, rfl⟩) = 1 ↔ ψ (j v (y v ⟨Sum.inr v, rfl⟩)) = 1
    rw [conjVertexHom_apply, mul_eq_one_iff_eq_inv, mul_eq_left]
  have hr : ∀ u : surfaceRelationSolutions₂ g' P, rel u.1.1 u.1.2 (fun _ : Fin (S.r + 1) => (1 : P)) = 1 := fun u =>
    (surfaceRelation_eq_of_cusps_eq_one _ _ fun _ => rfl).trans u.2
  choose T T0 T1 T2 T3 using fun u : surfaceRelationSolutions₂ g' P => (hX.2 P _ _ _ (hr u)).exists
  have hb := systemOfHomAndConj_bijective (P := P) hV hU
  have er : ∀ (u : surfaceRelationSolutions₂ g' P) (q : Fin S.r → P), systemExtendTrivialLegs (systemForgetLegs (systemOfHomAndConj (S := graphWithLegs S) y a b j s (T u) q)) =
      systemOfHomAndConj (S := graphWithLegs S) y a b j s (T u) q := fun u q => system_ext_res_of_trivial_legs _ fun v => (kill _ _ v).2 (T3 u v)
  refine ⟨fun u => ⟨systemForgetLegs (systemOfHomAndConj (S := graphWithLegs S) y a b j s (T u.1) u.2), (graphSystemRelations_ext_iff _).1 ?_⟩, ?_, ?_⟩
  · rw [er]
    exact NodalCurveGraphOfGroups.graphSystemRelations_systemOfGraphMap hV (conjVertexHom_conjEdgeElement_compatible hU _ _)
  · rintro ⟨u, q⟩ ⟨u', q'⟩ e
    have e0 := congrArg systemExtendTrivialLegs (congrArg Subtype.val e)
    dsimp only at e0
    rw [er, er] at e0
    have e1 := hb.1 (a₁ := (⟨T u, T0 u⟩, q)) (a₂ := (⟨T u', T0 u'⟩, q')) (Subtype.ext e0)
    have e2 : T u = T u' := congrArg (fun w => w.1.1) e1
    have e3 : q = q' := congrArg Prod.snd e1
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun m => ?_) (funext fun m => ?_))) e3
    · exact (T1 u m).symm.trans (e2 ▸ T1 u' m)
    · exact (T2 u m).symm.trans (e2 ▸ T2 u' m)
  · rintro ⟨τ, h⟩
    obtain ⟨⟨⟨ψ, h0⟩, q⟩, e⟩ := hb.2 ⟨systemExtendTrivialLegs τ, (graphSystemRelations_ext_iff τ).2 h⟩
    have e0 : systemOfHomAndConj (S := graphWithLegs S) y a b j s ψ q = systemExtendTrivialLegs τ := congrArg Subtype.val e
    have e1 : ∀ v, ψ (x v) = 1 := fun v => (kill ψ q v).1 (by rw [e0]; rfl)
    let u : surfaceRelationSolutions₂ g' P := ⟨(fun m => ψ (A m), fun m => ψ (B m)), by
      rw [← surfaceRelation_eq_of_cusps_eq_one _ _ e1, ← ProfiniteNodalTheorem.VertexGroupPresentation₂.map_surfaceRelator₂, hX.1, map_one]⟩
    have e2 : T u = ψ := (hX.2 P _ _ _ (hr u)).unique ⟨T0 u, T1 u, T2 u, T3 u⟩
      ⟨h0, fun _ => rfl, fun _ => rfl, e1⟩
    refine ⟨(u, q), Subtype.ext ?_⟩
    dsimp only
    rw [e2, e0, systemForgetLegs_systemExtendTrivialLegs]

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
