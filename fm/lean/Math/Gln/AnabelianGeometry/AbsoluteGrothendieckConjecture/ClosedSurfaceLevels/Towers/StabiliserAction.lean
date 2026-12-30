import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.StabiliserAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Towers.Pushforward

namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
end AbsoluteGrothendieck.ClosedGroupLevels.Tw
namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw.IsMarkedVertexGroup
end AbsoluteGrothendieck.ClosedGroupLevels.Tw.IsMarkedVertexGroup

namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {n : ℕ}
  {x : Fin n → π.ker}
variable {N V : Subgroup π.ker} {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {q : V →* D} {g1 n1 : ℕ} {y : Fin n1 → D}
  {X : Fin n1 → Subgroup π.ker} {EU : Subgroup E} {KK : Type} [Field KK] [Algebra (Qb p) KK]
variable {N2 V2 : Subgroup π.ker} {D2 : Type} [Group D2] [TopologicalSpace D2] [IsTopologicalGroup D2] [CompactSpace D2] [T2Space D2]
  [TotallyDisconnectedSpace D2] {q2 : V2 →* D2} {g2 n2 : ℕ} {y2 : Fin n2 → D2}
  {X2 : Fin n2 → Subgroup π.ker} {EU2 : Subgroup E} {KK2 : Type} [Field KK2] [Algebra (Qb p) KK2]

theorem IsMarkedVertexGroup.stab (H : IsMarkedVertexGroup x N V q g1 y X EU) {Y : Subgroup π.ker} (h1 : Y ∈ LevelFlags₂ π x N) (h2 : Y ≤ V) : V ⊓ nz Y = Y :=
  le_antisymm ((inf_le_inf_right _ H.marked_vertex_le_level).trans (H.nF Y h1).le) (le_inf h2 Subgroup.le_normalizer)

theorem tw_ofTw (H : IsMarkedVertexGroup x N V q g1 y X EU)
    (ho : IsOpen (((Sv π N V).map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)))
    {ac : Sv π N V →* RingAut KK} (h : Tw π x N V ac) : ∃ af : D →* RingAut KK, ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1 ∧
      (∀ u : V, af (q u) = ac ⟨_, (H.vS u).2⟩) ∧
      tw_Sd N V q EU af (EU ⊓ Sv π N V) (ac.comp (Subgroup.inclusion inf_le_right)) := by
  obtain ⟨h1, h2, h3, g, m, z, Y, ⟨l1, l2⟩, hG, hR⟩ := h
  obtain ⟨af, a1, a2⟩ := tw_push H (fun j => ⟨(l1 j).1, (l1 j).2.1,
    (H.stab (l1 j).1 (l1 j).2.1).symm.trans (l1 j).2.2⟩) l2 hG hR
  refine ⟨af, a2, a1, le_rfl, (EU.isClosed_of_isOpen H.eo).inter H.isClosed_vertex_stabiliser, tw_open H.pc H.isClosed_vertex_stabiliser H.eo ho, fun w => ?_,
    fun d => h1 ⟨d, d.2.2⟩, fun w => (h2 w).preimage (continuous_subtype_val.subtype_mk _), fun u d hd => ?_⟩
  · obtain ⟨u, rfl⟩ := H.qs w
    exact ⟨u, rfl, H.vS u⟩
  · rw [a1]; exact congrArg ac (Subtype.ext hd)

theorem stabiliser_action_conj_comm (H : IsMarkedVertexGroup x N V q g1 y X EU) {ac : Sv π N V →* RingAut KK} {af : D →* RingAut KK}
    (a1 : ∀ u : V, af (q u) = ac ⟨_, (H.vS u).2⟩) (γ : Sv π N V) (u : V) (w : KK) :
    ac γ (af (q u) w) = af (q (vertexConjHom (vertex_eq_conj_of_mem_levelVertexStabiliser γ.2) u)) (ac γ w) := by
  rw [a1, a1, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
  exact congrArg (fun t : Sv π N V => ac t w) (Subtype.ext (by simp [vertexConjHom]))

theorem tw_ker (hT : towerTransportTwoGroups p) (hp : p ≠ 2) (H : IsMarkedVertexGroup x N V q g1 y X EU)
    (ho : IsOpen (((Sv π N V).map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)))
    {ac : Sv π N V →* RingAut KK} (h : Tw π x N V ac) (s : π.ker) (e : Sv π N V) (he : (e : E) = s) :
    ac e = 1 ↔ CentralisesModProPResidual p N V s := by
  obtain ⟨af, a2, a1, a3⟩ := tw_ofTw H ho h
  have hc : ∀ u : V, ((vertexConjHom (vertex_eq_conj_of_mem_levelVertexStabiliser e.2) u : V) : π.ker) = s * u * s⁻¹ := fun u => Subtype.ext (by simp [vertexConjHom, he])
  have hk : ∀ u : V, q (vertexConjHom (vertex_eq_conj_of_mem_levelVertexStabiliser e.2) u) = q u ↔ s * u * s⁻¹ * (u : π.ker)⁻¹ ∈ Op p N := fun u => by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, H.ker, ← hc]; rfl
  constructor
  · refine fun h1 => ⟨(coe_NE π).1 (he ▸ e.2.1), fun d hd => (hk ⟨d, hd⟩).1 ?_⟩
    refine (injective_iff_map_eq_one af).2 (fun f hf => (a2.2.1 f).1 hf) (RingEquiv.ext fun w => ?_)
    have h2 := stabiliser_action_conj_comm H a1 e ⟨d, hd⟩ w
    rw [h1] at h2
    exact h2.symm
  · intro h1
    refine (tw_T hT hp H H a2 a2 a3 a3 (level_eq_conj_of_mem_levelVertexStabiliser e.2) (vertex_eq_conj_of_mem_levelVertexStabiliser e.2)).unique ⟨h.1 e, stabiliser_action_conj_comm H a1 e⟩ ⟨fun t => ?_, fun u w => ?_⟩
    · rw [he, show π (s : E) = 1 from s.2]; rfl
    · rw [(hk u).2 (h1.2 u u.2)]; rfl

theorem tw_trans (hT : towerTransportTwoGroups p) (hp : p ≠ 2) (H : IsMarkedVertexGroup x N V q g1 y X EU) (H2 : IsMarkedVertexGroup x N2 V2 q2 g2 y2 X2 EU2)
    (ho : IsOpen (((Sv π N V).map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)))
    (ho2 : IsOpen (((Sv π N2 V2).map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)))
    {ac : Sv π N V →* RingAut KK} (h : Tw π x N V ac) {ac2 : Sv π N2 V2 →* RingAut KK2} (h2 : Tw π x N2 V2 ac2)
    {e : E} (hN : N2 = cE π e N) (hV : V2 = cE π e V) :
    ∃ θ : KK ≃+* KK2, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) θ ∧
      (∀ (γ : Sv π N V) (γ2 : Sv π N2 V2), (γ2 : E) = e * γ * e⁻¹ → ∀ w : KK, θ (ac γ w) = ac2 γ2 (θ w)) ∧
      ∀ θ1 : KK ≃+* KK2, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) θ1 → (∀ (γ : Sv π N V) (γ2 : Sv π N2 V2) (d : V),
        (γ : E) = (d : π.ker) → (γ2 : E) = e * γ * e⁻¹ → ∀ w : KK, θ1 (ac γ w) = ac2 γ2 (θ1 w)) → θ1 = θ := by
  obtain ⟨af, a2, a1, a3⟩ := tw_ofTw H ho h
  obtain ⟨af2, b2, b1, b3⟩ := tw_ofTw H2 ho2 h2
  obtain ⟨θ, ⟨t1, t2⟩, t3⟩ := tw_T hT hp H H2 a2 b2 a3 b3 hN hV
  refine ⟨θ, t1, fun γ γ2 hγ w => ?_, fun θ1 s1 s2 => t3 θ1 ⟨s1, fun u w => ?_⟩⟩
  · have hN' : N2 = cE π (e * γ) N := by rw [cE_mul_left, ← level_eq_conj_of_mem_levelVertexStabiliser γ.2, hN]
    have hV' : V2 = cE π (e * γ) V := by rw [cE_mul_left, ← vertex_eq_conj_of_mem_levelVertexStabiliser γ.2, hV]
    have hγ' : e * γ = γ2 * e := by rw [hγ, inv_mul_cancel_right]
    have h3 := (tw_T hT hp H H2 a2 b2 a3 b3 hN' hV').unique (y₁ := (ac γ : KK ≃+* KK).trans θ)
      (y₂ := θ.trans (ac2 γ2 : KK2 ≃+* KK2))
      ⟨fun s => by rw [RingEquiv.trans_apply, h.1 γ s, t1, map_mul]; rfl, fun u z => by
        rw [RingEquiv.trans_apply, RingEquiv.trans_apply, stabiliser_action_conj_comm H a1, t2]
        exact congrArg (fun t : V2 => af2 (q2 t) _) (Subtype.ext (Subtype.ext (by simp [vertexConjHom, mul_assoc])))⟩
      ⟨fun s => by rw [RingEquiv.trans_apply, t1, h2.1 γ2, hγ', map_mul]; rfl, fun u z => by
        rw [RingEquiv.trans_apply, RingEquiv.trans_apply, t2, stabiliser_action_conj_comm H2 b1]
        exact congrArg (fun t : V2 => af2 (q2 t) _) (Subtype.ext (Subtype.ext (by simp [vertexConjHom, hγ, mul_assoc])))⟩
    exact DFunLike.congr_fun h3 w
  · rw [a1, b1]
    exact s2 _ _ u rfl rfl w

theorem tw_ex (hT : towerTransportTwoGroups p) (hp : p ≠ 2) (H : IsMarkedVertexGroup x N V q g1 y X EU) {af : D →* RingAut KK}
    (hG : ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1) {B : Subgroup E} (hB : IsOpen (B : Set E)) {Φ : (B ⊓ Sv π N V : Subgroup E) →* RingAut KK}
    (hS : tw_Sd N V q EU af (B ⊓ Sv π N V) Φ) (hV : ∀ u : V, ((u : π.ker) : E) ∈ B) :
    ∃ ac : Sv π N V →* RingAut KK, Tw π x N V ac := by
  have := H.cpt
  have T := fun e : Sv π N V => tw_T hT hp H H hG hG hS hS (level_eq_conj_of_mem_levelVertexStabiliser e.2) (vertex_eq_conj_of_mem_levelVertexStabiliser e.2)
  choose θ hθ using fun e : Sv π N V => (T e).exists
  let ac : Sv π N V →* RingAut KK := MonoidHom.mk' θ fun e e' => (T (e * e')).unique (hθ _)
    ⟨fun s => by
      change θ e (θ e' _) = _
      rw [(hθ e').1 s, (hθ e).1, Subgroup.coe_mul, map_mul]
      rfl, fun u z => by
      change θ e (θ e' _) = af _ (θ e (θ e' z))
      rw [(hθ e').2, (hθ e).2]
      exact congrArg (fun t : V => af (q t) _) (Subtype.ext (Subtype.ext (by simp [vertexConjHom, mul_assoc])))⟩
  obtain ⟨-, κ, k1, k2⟩ := tw_side H hS
  have hE : ∀ d : (B ⊓ Sv π N V : Subgroup E), ac ⟨d, d.2.2⟩ = Φ d := fun d => (T ⟨d, d.2.2⟩).unique (hθ _)
    ⟨hS.semi d, fun u z => by
      have h := k2 d (q u)
      rw [mul_inv_eq_iff_eq_mul, k1] at h
      exact DFunLike.congr_fun h z⟩
  choose z hz using fun c : Fin n1 => H.qs (y c)
  refine ⟨ac, fun e => (hθ e).1, fun w => ?_, fun a => (H.vS a).2, g1, n1, z, X, ⟨fun c => ⟨(H.fl c).1, (H.fl c).2.1, ?_⟩,
    H.ls⟩, ?_, H.rk⟩
  · obtain ⟨U, hU, hU2⟩ := isOpen_induced_iff.1 (hS.st w)
    refine Subgroup.isOpen_of_mem_nhds ((MulAction.stabilizer (RingAut KK) w).comap ac) (g := 1)
      (Filter.mem_of_superset (((hB.inter hU).preimage continuous_subtype_val).mem_nhds ⟨B.one_mem, ?_⟩) ?_)
    · exact (Set.ext_iff.1 hU2 1).2 (by simp)
    · rintro d ⟨h1, h2⟩
      change ac d w = w
      rw [hE ⟨d, h1, d.2⟩]
      exact (Set.ext_iff.1 hU2 ⟨d, h1, d.2⟩).1 h2
  · rw [H.stab (H.fl c).1 (H.fl c).2.1]
    have h1 : Cyc (z c : π.ker) ⊔ Op p N ≤ V := sup_le (Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 (z c).2) H.cl) H.oV
    ext a
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · exact (H.cyc (z c) ⟨a, (H.fl c).2.1 ha⟩).2 (by rw [hz]; exact ((H.fl c).2.2 _).1 ha)
    · exact ((H.fl c).2.2 ⟨a, h1 ha⟩).2 (hz c ▸ (H.cyc (z c) ⟨a, h1 ha⟩).1 ha)
  · have e0 : rs π ac V (fun a => (H.vS a).2) = af.comp q :=
      MonoidHom.ext fun u => (hE ⟨_, hV u, (H.vS u).2⟩).trans (hS.eq u _ rfl)
    rw [e0, ← H.ker_eq_subgroupOf, tw_GT_iff H.qc H.qs]
    simpa only [hz] using hG

end
end AbsoluteGrothendieck.ClosedGroupLevels.Tw
