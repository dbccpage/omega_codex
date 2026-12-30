import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.MarkedIsomorphismOnData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.LocalIsomorphisms

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll MarkedSurfaceExtensionHypotheses Nod Can)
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
  {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ}

theorem vertex_unique_of_stabilizer_conj (hS : Stab_Cut p) (hp : p ≠ 2) (hH' : MarkedSurfaceExtensionHypotheses p π' α' β' x') (hG' : Nod p π' x' g' G')
    (Θ : E ≃* E') {v : Fin (G.r + 1)} {w w1 : Fin (G'.r + 1)} {f f1 : π'.ker}
    (h0 : ∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ (f : E')⁻¹ * Θ γ * f ∈ VertexStabiliser₂ G' w)
    (h1 : ∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ (f1 : E')⁻¹ * Θ γ * f1 ∈ VertexStabiliser₂ G' w1) : w1 = w ∧ f1⁻¹ * f ∈ G'.D w := by
  refine (hS hp Γ E' π' g' n α' β' x' k' G' (hyperbolic_isAffineMarkedExtension hH') hG').1.1 w1 w _ fun d hd => mem_vertexGroup_of_mem_vertexStabilizer hS hp hH' hG' ?_
  have h2 := (h0 (Θ.symm (f1 * d * (f1 : E')⁻¹))).1 ((h1 _).2 (by
    rw [MulEquiv.apply_symm_apply, show (f1 : E')⁻¹ * (f1 * d * (f1 : E')⁻¹) * f1 = d by group]
    exact (inc G' w1 ⟨d, hd⟩).2))
  rw [MulEquiv.apply_symm_apply] at h2
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rwa [show ((f1 : E')⁻¹ * f)⁻¹ * d * ((f1 : E')⁻¹ * f) = (f : E')⁻¹ * (f1 * d * (f1 : E')⁻¹) * f by group]

theorem vertex_field_iso_unique (hC' : IsCurveStabilizerProfinite C' ε h') {v : Fin (G.r + 1)} {w : Fin (G'.r + 1)} {ψ ψ1 : (C v).M ≃+* (C' w).M}
    {T T1 : Fx (C v).π ≃+* Fx (C' w).π} {Θ : E ≃* E'} {Θ0 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' w} {f f1 : π'.ker}
    (hf : f1⁻¹ * f ∈ G'.D w) (e0 : ∀ γ : VertexStabiliser₂ G v, (Θ0 γ : E') = (f : E')⁻¹ * Θ γ * f)
    (o : (C v).OverT (C' w) ψ T) (s1 : ProPCurveIsomorphisms.Semi p 1 ψ1) (o1 : (C v).OverT (C' w) ψ1 T1)
    (c1 : ∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G' w), (γ' : E') = (f1 : E')⁻¹ * Θ γ * f1 → (C v).ConjugatesAction (C' w) T1 γ γ')
    (u : ∀ T1 : Fx (C v).π ≃+* Fx (C' w).π, (C v).SemiT (C' w) 1 T1 →
      (∀ γ : VertexStabiliser₂ G v, (C v).ConjugatesAction (C' w) T1 γ (Θ0 γ)) → T1 = T) : ψ1 = ψ := by
  obtain ⟨d, hd⟩ : ∃ d : G'.D w, (d : π'.ker) = f1⁻¹ * f := ⟨⟨_, hf⟩, rfl⟩
  refine field_iso_unique_of_tower_unique (hC' w) d o s1 o1 (fun γ => c1 γ _ ?_) u
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, as_inc_val, hd, e0, Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem existsUnique_induced_dataIso_of_fixed_graph (hIs : ExtensionIsoFromTowers p) (hF : FunAuxiliaryStatement p) (hK : KummerCocycleProperties p) (hT : EdgeThicknessClass₂ p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hG : Nod p π x g G) (hN : Can p π x G)
    (hH' : MarkedSurfaceExtensionHypotheses p π' α' β' x') (hG' : Nod p π' x' g' G') (hN' : Can p π' x' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) (hC' : IsCurveStabilizerProfinite C' ε h') (h1 : E1 G = ⊤) (h1' : E1 G' = ⊤)
    (Θ : E ≃* E') (hΘ : MkIso π π' x x' Θ) : ∃! δ : GraphFieldBijection C C', DIs δ ε h h' ∧ δ.Ind Θ := by
  refine (exists_vertexIsomorphismData hIs hF hS hp hH hG hN hH' hG' hN' hε hC hC' h1 h1' Θ hΘ).elim fun I k0 => k0.elim fun f k1 => ?_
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
