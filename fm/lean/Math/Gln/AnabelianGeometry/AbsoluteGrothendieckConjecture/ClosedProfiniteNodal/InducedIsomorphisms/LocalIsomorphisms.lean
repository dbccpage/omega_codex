import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.LocalIsomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.ThicknessAgreement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n}
  {ε : ℕ+ → Qb p} {C : Cvs G} {h0 h : Fin (G.r + 1) → ProfiniteInt₂ˣ} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ}

def isLocalIsoAtFlagUpToConj (C : Cvs G) (C' : Cvs G') {v : Fin (G.r + 1)} {v' : Fin (G'.r + 1)} (b : FlagAtVertex G v) (b' : FlagAtVertex G' v')
    (ψ : (C v).M ≃+* (C' v').M) (Θ : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v') : Prop :=
  ∃ (T : Fx (C v).π ≃+* Fx (C' v').π) (φ : G.D v ≃* G'.D v'),
    towerIsoInducesGroupIsos (C v) (C' v') (inc G v) (inc G' v') ψ T Θ φ ∧ ProPCurveIsomorphisms.Semi p 1 ψ ∧ (∀ γ : VertexStabiliser₂ G v, π' (Θ γ) = π γ) ∧
    (∀ z : (C v).M, z ∈ ((C v).b b).1 ↔ ψ z ∈ ((C' v').b b').1) ∧ Continuous φ ∧
    ∃ d : G'.D v', Cyc (d * φ (yAt G v b) * d⁻¹) = Cyc (yAt G' v' b')

theorem exists_conj_localIso_at_flag (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G) (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    (hC' : IsCurveStabilizerProfinite C' ε h') {v : Fin (G.r + 1)} {v' : Fin (G'.r + 1)} {b : FlagAtVertex G v} {b' : FlagAtVertex G' v'}
    {ψ : (C v).M ≃+* (C' v').M} {Θ : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'} (L : isLocalIsoAtFlagUpToConj C C' b b' ψ Θ) :
    ∃ (d : π'.ker) (Θ1 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'), IsFlagLocalIso C C' b b' ψ Θ1 ∧
      ∀ γ : VertexStabiliser₂ G v, (Θ1 γ : E') = d * Θ γ * (d : E')⁻¹ := by
  have := compactSpace_vertexGroup_nodal hH hG v
  have := compactSpace_vertexGroup_nodal hH' hG' v'
  refine L.elim fun T L1 => L1.elim fun φ L2 => L2.2.2.2.2.2.elim fun d hd => ?_
  refine (exists_local_iso_trans_conj (hC' v') L2.1 d).elim fun T2 l1 => ?_
  have e : ∀ γ : VertexStabiliser₂ G v, ((Θ.trans (MulAut.conj (inc G' v' d))) γ : E') = (d : π'.ker) * Θ γ * ((d : π'.ker) : E')⁻¹ :=
    fun γ => by rw [MulEquiv.trans_apply, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      as_inc_val]
  have e1 : ∀ z : G.D v, (φ.trans (MulAut.conj d)) z = d * φ z * d⁻¹ := fun z => by
    rw [MulEquiv.trans_apply, MulAut.conj_apply]
  have hc : Continuous (φ.trans (MulAut.conj d)) :=
    ((continuous_const.mul L2.2.2.2.2.1).mul continuous_const).congr fun z => (e1 z).symm
  have q1 : π' (d : π'.ker) = 1 := (d : π'.ker).2
  have q2 : ∀ γ : VertexStabiliser₂ G v, π' ((Θ.trans (MulAut.conj (inc G' v' d))) γ : E') = π γ := fun γ => by
    rw [e, map_mul, map_mul, map_inv, q1, L2.2.2.1, one_mul, inv_one, mul_one]
  exact ⟨d, _, ⟨_, _, l1, L2.2.1, q2, L2.2.2.2.1, fun z => (as_cyc_iff _ hc (e1 _) z).trans (by rw [hd])⟩, e⟩

theorem edge_agreement_of_thickness_class_up_to_conj (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h0) (hC' : IsCurveStabilizerProfinite C' ε h') {v w : Fin (G.r + 1)} {v' w' : Fin (G'.r + 1)}
    {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w} {t : π.ker} {b1' : FlagAtVertex G' v'} {b2' : FlagAtVertex G' w'} {t' : π'.ker}
    (hE : Edge G b1.1 b2.1 t) (hE' : Edge G' b1'.1 b2'.1 t') {ψ1 : (C v).M ≃+* (C' v').M}
    {ψ2 : (C w).M ≃+* (C' w').M} {Θ1 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'} {Θ2 : VertexStabiliser₂ G w ≃* VertexStabiliser₂ G' w'}
    (L1 : isLocalIsoAtFlagUpToConj C C' b1 b1' ψ1 Θ1) (L2 : isLocalIsoAtFlagUpToConj C C' b2 b2' ψ2 Θ2) (h1 : h' v' = h v) (h2 : h' w' = h w)
    {s1 : (C v).M} {s2 : (C w).M} (hs1 : (C v).Par b1 s1) (hs2 : (C w).Par b2 s2) {θ : E → ProfiniteInt₂}
    (hθ : IsThicknessClass C ε h b1 b2 t s1 s2 θ)
    (H : ∀ θ' : E' → ProfiniteInt₂, IsThicknessClass C' ε h' b1' b2' t' (ψ1 s1) (ψ2 s2) θ' → ∃ m : ProfiniteInt₂, ∀ γ ∈ St G b1.1,
      ∀ γ' ∈ St G' b1'.1, π γ = π' γ' → θ' γ' - θ γ = (chF π γ - 1) * m) :
    ∃ s : π'.ker, ∀ (γ : VertexStabiliser₂ G v) (η : VertexStabiliser₂ G w), (γ : E) ∈ St G b1.1 → (η : E) = (t : E)⁻¹ * γ * t →
      (Θ1 γ : E') = s * Θ2 η * (s : E')⁻¹ := by
  obtain ⟨d1, Θ3, M1, e1⟩ := exists_conj_localIso_at_flag hH hG hH' hG' hC' L1
  obtain ⟨d2, Θ4, M2, e2⟩ := exists_conj_localIso_at_flag hH hG hH' hG' hC' L2
  obtain ⟨s, hs⟩ := edge_agreement_of_thickness_class hK hS hp hH hG hH' hG' hε hC hC' hE hE' M1 M2 h1 h2 hs1 hs2 hθ H
  refine ⟨d1⁻¹ * s * d2, fun γ η hγ hη => ?_⟩
  have := hs γ η hγ hη
  rw [e1, e2] at this
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  calc (Θ1 γ : E') = (d1 : E')⁻¹ * (d1 * Θ1 γ * (d1 : E')⁻¹) * d1 := by group
    _ = _ := by rw [this]; group

theorem thickness_class_of_edge_agreement_up_to_conj (hT : EdgeThicknessClassStatement p) (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h0) (hC' : IsCurveStabilizerProfinite C' ε h') {v w : Fin (G.r + 1)} {v' w' : Fin (G'.r + 1)}
    {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w} {t : π.ker} {b1' : FlagAtVertex G' v'} {b2' : FlagAtVertex G' w'} {t' : π'.ker}
    (hE : Edge G b1.1 b2.1 t) (hE' : Edge G' b1'.1 b2'.1 t') {ψ1 : (C v).M ≃+* (C' v').M}
    {ψ2 : (C w).M ≃+* (C' w').M} {Θ1 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'} {Θ2 : VertexStabiliser₂ G w ≃* VertexStabiliser₂ G' w'}
    (L1 : isLocalIsoAtFlagUpToConj C C' b1 b1' ψ1 Θ1) (L2 : isLocalIsoAtFlagUpToConj C C' b2 b2' ψ2 Θ2) (h1 : h' v' = h v) (h2 : h' w' = h w)
    {s1 : (C v).M} {s2 : (C w).M} (hs1 : (C v).Par b1 s1) (hs2 : (C w).Par b2 s2) {θ : E → ProfiniteInt₂}
    (hθ : IsThicknessClass C ε h b1 b2 t s1 s2 θ)
    (s : π'.ker) (H : ∀ (γ : VertexStabiliser₂ G v) (η : VertexStabiliser₂ G w), (γ : E) ∈ St G b1.1 → (η : E) = (t : E)⁻¹ * γ * t →
      (Θ1 γ : E') = s * Θ2 η * (s : E')⁻¹) {θ' : E' → ProfiniteInt₂} (hθ' : IsThicknessClass C' ε h' b1' b2' t' (ψ1 s1) (ψ2 s2) θ') :
    ∃ m : ProfiniteInt₂, ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G' b1'.1, π γ = π' γ' → θ' γ' - θ γ = (chF π γ - 1) * m := by
  obtain ⟨d1, Θ3, M1, e1⟩ := exists_conj_localIso_at_flag hH hG hH' hG' hC' L1
  obtain ⟨d2, Θ4, M2, e2⟩ := exists_conj_localIso_at_flag hH hG hH' hG' hC' L2
  refine thickness_class_of_edge_agreement hT hK hS hp hH hG hH' hG' hε hC hC' hE hE' M1 M2 h1 h2 hs1 hs2 hθ (d1 * s * d2⁻¹) (fun γ η hγ hη => ?_) hθ'
  rw [e1, e2, H γ η hγ hη, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem mem_vertexGroup_of_coe_mem_vertexStabiliser (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    {v : Fin (G.r + 1)} {a : π.ker} (ha : (a : E) ∈ VertexStabiliser₂ G v) : a ∈ G.D v := by
  have h1 : (a : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := Subgroup.mem_inf.2 ⟨ha, a.2⟩
  rw [((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.1 v).2.2] at h1
  obtain ⟨d, hd, e⟩ := h1
  exact (Subtype.ext e : d = a) ▸ hd

theorem curve_action_eq_of_proj_eq₂ (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (hC : IsCurveStabilizerProfinite C ε h0) {v : Fin (G.r + 1)} {γ γ' : VertexStabiliser₂ G v} (e : π γ = π γ') (z : (C v).M) :
    (C v).a γ z = (C v).a γ' z := by
  have h1 : ((γ * γ'⁻¹ : VertexStabiliser₂ G v) : E) ∈ π.ker := by
    rw [MonoidHom.mem_ker, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, e, mul_inv_cancel]
  obtain ⟨d, hd⟩ : ∃ d : G.D v, inc G v d = γ * γ'⁻¹ :=
    ⟨⟨⟨((γ * γ'⁻¹ : VertexStabiliser₂ G v) : E), h1⟩, mem_vertexGroup_of_coe_mem_vertexStabiliser hS hp hH hG (a := ⟨((γ * γ'⁻¹ : VertexStabiliser₂ G v) : E), h1⟩) (γ * γ'⁻¹).2⟩,
      Subtype.ext (as_inc_val v _)⟩
  have h2 : γ = inc G v d * γ' := by rw [hd, inv_mul_cancel_right]
  exact (congrArg (fun a => (C v).a a z) h2).trans (act_geometric_mul (hC v) d γ' z)

theorem range_proj_vertexStabiliser_eq (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (h1 : E1 G = ⊤) (v : Fin (G.r + 1)) : (prj π (VertexStabiliser₂ G v)).range = Γ := by
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact (π a).2) fun s hs => ?_
  obtain ⟨e, he⟩ := hH.2.2.1 ⟨s, hs⟩
  have h2 : π e ∈ (VertexStabiliser₂ G v).map π := by
    rw [((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.1 v).2.1, h1]
    exact ⟨e, trivial, rfl⟩
  obtain ⟨a, ha, e1⟩ := h2
  exact ⟨⟨a, ha⟩, by rw [as_prj, e1, he]⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
