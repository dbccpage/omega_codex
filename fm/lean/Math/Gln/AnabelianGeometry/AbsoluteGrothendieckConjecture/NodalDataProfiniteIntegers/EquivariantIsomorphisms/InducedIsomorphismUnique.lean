import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.EquivariantIsomorphisms.MarkedIsomorphismOnData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.InducedIsomorphismUnique

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ}

theorem existsUnique_induced_dataIso₃ (hIs : ExtensionIsoFromTowers p) (hF : FunAuxiliaryStatement p) (hK : KummerCocycleProperties p) (hT : EdgeThicknessClass₂ p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hG : Nod p π x g G)
    (hN : Can p π x G) (hH' : MarkedSurfaceExtensionHypotheses p π' α' β' x') (hG' : Nod p π' x' g' G') (hN' : Can p π' x' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) (hC' : IsCurveStabilizerProfinite C' ε h')
    (Θ : E ≃* E') (hΘ : MkIso π π' x x' Θ) : ∃! δ : GraphFieldBijection C C', DIs δ ε h h' ∧ δ.Ind Θ := by
  refine (markedIso_exists_vertexIsomorphismData hIs hF hS hp hH hG hN hH' hG' hN' hε hC hC' Θ hΘ).elim fun I k0 => k0.elim fun f k1 => ?_
  have hL := k1.1
  have hh := fun v => (k1.2 v).1
  have hEv := fun v => (k1.2 v).2.1
  have k2 := fun v => (k1.2 v).2.2
  clear k0 k1
  choose ψ T Θ1 e0 hs ho hc hLG hu using k2
  have hpl : ∀ (v : Fin (G.r + 1)) (b : FlagAtVertex G v) (z : (C v).M),
      z ∈ ((C v).b b).1 ↔ ψ v z ∈ ((C' (I.σ v)).b (as_tau I v b)).1 := fun v b =>
    (hLG v b).elim fun _ a => a.elim fun _ a => a.2.2.2.1
  refine ⟨⟨I, ψ⟩, ⟨⟨hL, fun v => ⟨hs v, hh v, fun γ γ' e z => ?_, fun b b' e => ?_⟩, ?_⟩, fun v =>
    ⟨f v, T v, hEv v, ho v, fun γ γ' e => ?_⟩⟩, ?_⟩
  · have q : π' (f v) = 1 := (f v).2
    have e1 : π' (Θ1 v γ) = π' γ' := by
      rw [e0, map_mul, map_mul, map_inv, q, hΘ.2.1, inv_one, one_mul, mul_one, e]
    exact (field_iso_equivariant (hC v) (hC' _) (ho v) (hc v γ) z).trans (vertexStabilizer_act_eq_of_proj_eq hS hp hH' hG' hC' e1 _)
  · have e1 : b' = as_tau I v b := Subtype.ext e
    rw [e1]
    exact hpl v b
  · intro v w b1 b2 t b1' b2' t' s1 s2 θ θ' hE hE' e p1 p2 hθ hθ'
    have e1 : b1' = as_tau I v b1 := Subtype.ext e
    have e2 : b2' = as_tau I w b2 := Subtype.ext (by
      rw [as_flip hE', e, as_tau_val, as_flip hE]; exact (I.hfl _).symm)
    have hk : Θ t ∈ π'.ker := by rw [MonoidHom.mem_ker, hΘ.2.1]; exact t.2
    refine local_iso_thicknessClass_of_edge_agreement hT hK hS hp hH hG hH' hG' hε hC hC' hE hE' (e1 ▸ hLG v b1) (e2 ▸ hLG w b2) (hh v) (hh w)
      p1 p2 hθ ((f v)⁻¹ * ⟨_, hk⟩ * f w) (fun γ η _ hη => ?_) hθ'
    rw [e0, e0, hη, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  · have e1 : γ' = Θ1 v γ := Subtype.ext (e.trans (e0 v γ).symm)
    rw [e1]
    exact hc v γ
  · rintro ⟨⟨σ1, τ1, hv1, hf1⟩, ψ1⟩ hδ
    have i1 := hδ.1.2.1
    have i2 := hδ.2
    obtain ⟨σ, τ, hv, hf⟩ := I
    have a1 : σ1 = σ := Equiv.ext fun v => (i2 v).elim fun f1 a => a.elim fun _ a =>
      (vertex_unique_of_stabilizer_conj hS hp hH' hG' Θ (hEv v) a.1).1
    subst a1
    have a2 : ψ1 = ψ := funext fun v => (i2 v).elim fun f1 a => a.elim fun T1 a =>
      vertex_field_iso_unique hC' (vertex_unique_of_stabilizer_conj hS hp hH' hG' Θ (hEv v) a.1).2 (e0 v) (ho v) (i1 v).1 a.2.1 a.2.2 (hu v)
    subst a2
    have a3 : τ1 = τ := Equiv.ext fun b => by
      have q1 := (i1 (G.vx b)).2.2.2 ⟨b, rfl⟩ ⟨τ1 b, hv1 b⟩ rfl
      have q2 := hpl (G.vx b) ⟨b, rfl⟩
      refine congrArg Subtype.val ((hC' _).2.1 (Subtype.ext (ValuationSubring.ext _ _ fun z => ?_)) :
        (⟨τ1 b, hv1 b⟩ : FlagAtVertex G' _) = as_tau ⟨σ1, τ, hv, hf⟩ (G.vx b) ⟨b, rfl⟩)
      obtain ⟨z, rfl⟩ := (ψ1 (G.vx b)).surjective z
      exact (q1 z).symm.trans (q2 z)
    subst a3
    rfl

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
