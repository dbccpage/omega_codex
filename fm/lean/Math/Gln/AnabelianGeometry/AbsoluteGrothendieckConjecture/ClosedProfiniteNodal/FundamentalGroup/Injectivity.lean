import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.ConverseIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.GraphOfGroups.GraphWithLegs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Amalgamation.FundamentalGroupExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Converse.ImageGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.VertexGroupsInject

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Cmp Over)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (exists_finite_quotient_map_ne_one)
open AbsoluteGrothendieck.ClosedProPSurfaceNodal (graphWithLegs graphWithLegs_ok)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂
noncomputable section

theorem graph_fundamentalGroup_exists₂ : GraphFundamentalGroupExists₂ := by
  intro k n S D _ _ _ _ _ _ y hn hS
  subst hn
  let y1 : ∀ v : Fin (S.r + 1), (graphWithLegs S).Fa v → D v := fun v b =>
    match b with
    | ⟨Sum.inl f, h⟩ => y v ⟨Sum.inl f, h⟩
    | ⟨Sum.inr _, _⟩ => 1
  exact NodalCurveGraphOfGroups.profiniteFundamentalGroupExists_holds k _ (graphWithLegs S) D y1 (graphWithLegs_ok S hS)

theorem fundamentalGroup_gd_holds : ImageGraphOfGroupsStatement := by
  intro k n S D _ _ _ _ _ _ y α β F _ _ _ _ _ _ i t x _ hS hV hU hi hx
  refine ⟨⟨fun v => ⟨?_, hS.2.1 v, ?_, congrArg ProcyclicUniformWeights.Cyc (funext fun j => Subtype.ext ?_)⟩, hU.2.1, hx⟩, ?_⟩
  · exact (isCompact_range (hU.1 v)).isClosed
  · exact ProfiniteNodalTheorem.VertexCurve₂.preAll_map_symm (MonoidHom.ofInjective (hi v)).symm (NodalDataConverse.continuous_ofInjective_vertex_symm (hU.1 v) (hi v))
      (NodalDataConverse.continuous_ofInjective_vertex (hU.1 v) (hi v)) (hV v)
  · exact NodalDataConverse.imageGraph_flagGenerator_eq (α := α) (β := β) (t := t) v _
  · intro P _ _ φ s hφ hc
    obtain ⟨a, ⟨a1, a2, a3, a4⟩, hu⟩ := hU.2.2 P (fun v => (φ v).comp (i v).rangeRestrict) s
      (fun v => (hφ v).comp_continuous ((hU.1 v).subtype_mk _)) hc
    refine ⟨a, ⟨a1, a2, ?_, a4⟩, fun b hb => hu b ⟨hb.1, hb.2.1, fun v d => hb.2.2.1 v ⟨_, d, rfl⟩, hb.2.2.2⟩⟩
    rintro v ⟨_, d, rfl⟩
    exact a3 v d

theorem exists_flag_at_vertex_of_isStableConnectedShape {k n : ℕ} {S : NodalGraphShape k n} (hS : IsStableConnectedShape S) (w : Fin (S.r + 1)) : ∃ b : GraphFlag k n, S.vx b = w := by
  by_contra h
  push Not at h
  by_cases hw : w = 0
  · subst hw
    exact h _ (hS.2.2 {0} rfl (fun e => iff_of_false (h _) (h _)) (S.vo ⟨0, hS.1⟩))
  · exact hS.2.2 {v | v ≠ w} (Ne.symm hw) (fun e => iff_of_true (h _) (h _)) w rfl

theorem vertexGroup_injective_fundamentalGroup : VertexGroupsInject₂ := by
  classical
  intro k n S D _ _ _ _ _ _ y α β F _ _ _ _ _ _ i t _ hS hV hU v
  refine (injective_iff_map_eq_one _).2 fun d hd => by_contra fun h => ?_
  obtain ⟨P, _, _, f0, f1, f2⟩ := exists_finite_quotient_map_ne_one h
  obtain ⟨f, f3, f4⟩ : ∃ f : ∀ w, D w →* P, (∀ w, IsLocallyConstant (f w)) ∧ f v d ≠ 1 := by
    refine ⟨Function.update (fun _ => 1) v f0, fun w => ?_, by rwa [Function.update_self]⟩
    by_cases e : w = v
    · subst e
      rwa [Function.update_self]
    · rw [Function.update_of_ne e]
      exact IsLocallyConstant.const _
  choose b0 hb using exists_flag_at_vertex_of_isStableConnectedShape hS
  choose Q i1 i2 b b' η hr ho using fun w : Fin (S.r + 1) =>
    prescribedCuspOrders_statement (S.gv w) (S.nv w) (Nat.card P) Nat.card_pos ((S.ev w).symm ⟨b0 w, hb w⟩).pos (hS.2.1 w)
  choose u u1 _ _ u2 using fun w => ((hV w).2 (Q w) _ _ _ (hr w)).exists
  let ρ : ∀ w, D w →* P × ∀ w, Q w := fun w => (f w).prod ((MonoidHom.mulSingle Q w).comp (u w))
  have hρ : ∀ w c, orderOf (ρ w (y w c)) = Nat.card P := fun w c => by
    obtain ⟨j, rfl⟩ := (S.ev w).surjective c
    show orderOf (f w _, MonoidHom.mulSingle Q w (u w _)) = _
    rw [Prod.orderOf_mk, orderOf_injective (MonoidHom.mulSingle Q w) (Pi.mulSingle_injective w), u2, ho]
    exact Nat.lcm_eq_right (orderOf_dvd_natCard _)
  have hs : ∀ e : Fin k, ∃ σ : Equiv.Perm (P × ∀ w, Q w),
      σ * rightTranslationHom₄ _ (ρ _ (y _ (S.fo e))) * σ⁻¹ * rightTranslationHom₄ _ (ρ _ (y _ (S.ft e))) = 1 := fun e => by
    obtain ⟨σ, hσ⟩ := exists_conj_rightTranslationHom_of_orderOf_eq (x := ρ _ (y _ (S.fo e))) (y := (ρ _ (y _ (S.ft e)))⁻¹) (by rw [orderOf_inv, hρ, hρ])
    exact ⟨σ, by rw [hσ, map_inv, inv_mul_cancel]⟩
  choose s hs using hs
  obtain ⟨⟨ψ, q⟩, -, -, m3, -⟩ := (hU.2.2 _ (fun w => (rightTranslationHom₄ _).comp (ρ w)) s
    (fun w => ((f3 w).prodMk ((u1 w).comp (MonoidHom.mulSingle Q w))).comp (rightTranslationHom₄ _)) hs).exists
  have e := m3 v d
  rw [hd, map_one, eq_comm, conj_eq_one_iff] at e
  exact f4 (congrArg Prod.fst (regularEmbedding_injective _ (e.trans (map_one _).symm)))

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
