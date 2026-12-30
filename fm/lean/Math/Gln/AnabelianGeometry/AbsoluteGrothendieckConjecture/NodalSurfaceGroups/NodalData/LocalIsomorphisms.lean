import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.EdgeAgreement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.LocalIsomorphismsConjugation

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → (⊤ : Subgroup π'.ker)}
  {G' : CuspidalGraphOfGroups π'.ker k' 0}
  {ε : ℕ → Qb p} {C : Cvs G} {h0 h : Fin (G.r + 1) → ℤ_[p]ˣ} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

def isFlagLocalIsoUpToConj (C : Cvs G) (C' : Cvs G') {v : Fin (G.r + 1)} {v' : Fin (G'.r + 1)} (b : FlagAtVertex G v) (b' : FlagAtVertex G' v')
    (ψ : (C v).M ≃+* (C' v').M) (Θ : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v') : Prop :=
  ∃ (T : Fx (C v).π ≃+* Fx (C' v').π) (φ : G.D v ≃* G'.D v'),
    towerIsoInducesGroupIsos (C v) (C' v') (inc G v) (inc G' v') ψ T Θ φ ∧ ProPCurveIsomorphisms.Semi p 1 ψ ∧ (∀ γ : VertexStabiliser₂ G v, π' (Θ γ) = π γ) ∧
    (∀ z : (C v).M, z ∈ ((C v).b b).1 ↔ ψ z ∈ ((C' v').b b').1) ∧ Continuous φ ∧
    ∃ d : G'.D v', Cyc (d * φ (yAt G v b) * d⁻¹) = Cyc (yAt G' v' b')

theorem exists_flagLocalIso_conj (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g')
    (hC' : HasCurveVertexStabilisers C' ε h') {v : Fin (G.r + 1)} {v' : Fin (G'.r + 1)} {b : FlagAtVertex G v} {b' : FlagAtVertex G' v'}
    {ψ : (C v).M ≃+* (C' v').M} {Θ : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'} (L : isFlagLocalIsoUpToConj C C' b b' ψ Θ) :
    ∃ (d : π'.ker) (Θ1 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'), IsFlagLocalIso C C' b b' ψ Θ1 ∧
      ∀ γ : VertexStabiliser₂ G v, (Θ1 γ : E') = d * Θ γ * (d : E')⁻¹ := by
  have := compactSpace_vertexGroup hH hG v
  have := compactSpace_vertexGroup hH' hG' v'
  refine L.elim fun T L1 => L1.elim fun φ L2 => L2.2.2.2.2.2.elim fun d hd => ?_
  refine (as_adj1 (hC' v') L2.1 d).elim fun T2 l1 => ?_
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

theorem as_c2 (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g)
    (hN : Nodes π (nl π.ker) G.c) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g') (hN' : Nodes π' (nl π'.ker) G'.c)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h0) (hC' : HasCurveVertexStabilisers C' ε h') {v w : Fin (G.r + 1)} {v' w' : Fin (G'.r + 1)}
    {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w} {t : π.ker} {b1' : FlagAtVertex G' v'} {b2' : FlagAtVertex G' w'} {t' : π'.ker}
    (hE : Edge G b1.1 b2.1 t) (hE' : Edge G' b1'.1 b2'.1 t') {ψ1 : (C v).M ≃+* (C' v').M}
    {ψ2 : (C w).M ≃+* (C' w').M} {Θ1 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'} {Θ2 : VertexStabiliser₂ G w ≃* VertexStabiliser₂ G' w'}
    (L1 : isFlagLocalIsoUpToConj C C' b1 b1' ψ1 Θ1) (L2 : isFlagLocalIsoUpToConj C C' b2 b2' ψ2 Θ2) (h1 : h' v' = h v) (h2 : h' w' = h w)
    {s1 : (C v).M} {s2 : (C w).M} (hs1 : (C v).Par b1 s1) (hs2 : (C w).Par b2 s2) {θ : E → ℤ_[p]}
    (hθ : IsThicknessCharacter C ε h b1 b2 t s1 s2 θ)
    (H : ∀ θ' : E' → ℤ_[p], IsThicknessCharacter C' ε h' b1' b2' t' (ψ1 s1) (ψ2 s2) θ' → ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1,
      ∀ γ' ∈ St G' b1'.1, π γ = π' γ' → θ' γ' - θ γ = (chE π γ - 1) * m) :
    ∃ s : π'.ker, ∀ (γ : VertexStabiliser₂ G v) (η : VertexStabiliser₂ G w), (γ : E) ∈ St G b1.1 → (η : E) = (t : E)⁻¹ * γ * t →
      (Θ1 γ : E') = s * Θ2 η * (s : E')⁻¹ := by
  obtain ⟨d1, Θ3, M1, e1⟩ := exists_flagLocalIso_conj hH hG hH' hG' hC' L1
  obtain ⟨d2, Θ4, M2, e2⟩ := exists_flagLocalIso_conj hH hG hH' hG' hC' L2
  obtain ⟨s, hs⟩ := as_b2 hK hS hp hH hG hN hH' hG' hN' hε hC hC' hE hE' M1 M2 h1 h2 hs1 hs2 hθ H
  refine ⟨d1⁻¹ * s * d2, fun γ η hγ hη => ?_⟩
  have := hs γ η hγ hη
  rw [e1, e2] at this
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  calc (Θ1 γ : E') = (d1 : E')⁻¹ * (d1 * Θ1 γ * (d1 : E')⁻¹) * d1 := by group
    _ = _ := by rw [this]; group

theorem as_c1 (hT : EdgeThicknessClass p) (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g)
    (hN : Nodes π (nl π.ker) G.c) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g') (hN' : Nodes π' (nl π'.ker) G'.c)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h0) (hC' : HasCurveVertexStabilisers C' ε h') {v w : Fin (G.r + 1)} {v' w' : Fin (G'.r + 1)}
    {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w} {t : π.ker} {b1' : FlagAtVertex G' v'} {b2' : FlagAtVertex G' w'} {t' : π'.ker}
    (hE : Edge G b1.1 b2.1 t) (hE' : Edge G' b1'.1 b2'.1 t') {ψ1 : (C v).M ≃+* (C' v').M}
    {ψ2 : (C w).M ≃+* (C' w').M} {Θ1 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'} {Θ2 : VertexStabiliser₂ G w ≃* VertexStabiliser₂ G' w'}
    (L1 : isFlagLocalIsoUpToConj C C' b1 b1' ψ1 Θ1) (L2 : isFlagLocalIsoUpToConj C C' b2 b2' ψ2 Θ2) (h1 : h' v' = h v) (h2 : h' w' = h w)
    {s1 : (C v).M} {s2 : (C w).M} (hs1 : (C v).Par b1 s1) (hs2 : (C w).Par b2 s2) {θ : E → ℤ_[p]}
    (hθ : IsThicknessCharacter C ε h b1 b2 t s1 s2 θ)
    (s : π'.ker) (H : ∀ (γ : VertexStabiliser₂ G v) (η : VertexStabiliser₂ G w), (γ : E) ∈ St G b1.1 → (η : E) = (t : E)⁻¹ * γ * t →
      (Θ1 γ : E') = s * Θ2 η * (s : E')⁻¹) {θ' : E' → ℤ_[p]} (hθ' : IsThicknessCharacter C' ε h' b1' b2' t' (ψ1 s1) (ψ2 s2) θ') :
    ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G' b1'.1, π γ = π' γ' → θ' γ' - θ γ = (chE π γ - 1) * m := by
  obtain ⟨d1, Θ3, M1, e1⟩ := exists_flagLocalIso_conj hH hG hH' hG' hC' L1
  obtain ⟨d2, Θ4, M2, e2⟩ := exists_flagLocalIso_conj hH hG hH' hG' hC' L2
  refine as_b1 hT hK hS hp hH hG hN hH' hG' hN' hε hC hC' hE hE' M1 M2 h1 h2 hs1 hs2 hθ (d1 * s * d2⁻¹) (fun γ η hγ hη => ?_) hθ'
  rw [e1, e2, H γ η hγ hη, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem as_kerEv (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c)
    {v : Fin (G.r + 1)} {a : π.ker} (ha : (a : E) ∈ VertexStabiliser₂ G v) : a ∈ G.D v := by
  have h1 : (a : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := Subgroup.mem_inf.2 ⟨ha, a.2⟩
  rw [((hS hp Γ E π g α β k G hH hG hN).2.2.2.2.2.1 v).2.2] at h1
  obtain ⟨d, hd, e⟩ := h1
  exact (Subtype.ext e : d = a) ▸ hd

theorem vertex_action_eq_of_proj_eq (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c)
    (hC : HasCurveVertexStabilisers C ε h0) {v : Fin (G.r + 1)} {γ γ' : VertexStabiliser₂ G v} (e : π γ = π γ') (z : (C v).M) :
    (C v).a γ z = (C v).a γ' z := by
  have h1 : ((γ * γ'⁻¹ : VertexStabiliser₂ G v) : E) ∈ π.ker := by
    rw [MonoidHom.mem_ker, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, e, mul_inv_cancel]
  obtain ⟨d, hd⟩ : ∃ d : G.D v, inc G v d = γ * γ'⁻¹ :=
    ⟨⟨⟨((γ * γ'⁻¹ : VertexStabiliser₂ G v) : E), h1⟩, as_kerEv hS hp hH hG hN (a := ⟨((γ * γ'⁻¹ : VertexStabiliser₂ G v) : E), h1⟩) (γ * γ'⁻¹).2⟩,
      Subtype.ext (as_inc_val v _)⟩
  have h2 : γ = inc G v d * γ' := by rw [hd, inv_mul_cancel_right]
  exact (congrArg (fun a => (C v).a a z) h2).trans (curve_action_geometric_mul (hC v) d γ' z)

theorem as_range (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c)
    (h1 : E1 G = ⊤) (v : Fin (G.r + 1)) : (prj π (VertexStabiliser₂ G v)).range = Γ := by
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact (π a).2) fun s hs => ?_
  obtain ⟨e, he⟩ := hH.2.2.1 ⟨s, hs⟩
  have h2 : π e ∈ (VertexStabiliser₂ G v).map π := by
    rw [((hS hp Γ E π g α β k G hH hG hN).2.2.2.2.2.1 v).2.1, h1]
    exact ⟨e, trivial, rfl⟩
  obtain ⟨a, ha, e1⟩ := h2
  exact ⟨⟨a, ha⟩, by rw [as_prj, e1, he]⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup
