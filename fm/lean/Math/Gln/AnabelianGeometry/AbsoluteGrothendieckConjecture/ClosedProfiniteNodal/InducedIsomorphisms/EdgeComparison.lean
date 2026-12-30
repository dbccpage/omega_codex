import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.EdgeComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.VertexCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.FlagNormalisers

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

theorem pwA_of_pwA_coe_vertexGroup (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G) {v : Fin (G.r + 1)} {y w : G.D v} {a : ProfiniteInt₂}
    (hw : PwA (y : π.ker) a w) : PwA y a w := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have := compactSpace_vertexGroup_nodal hH hG v
  obtain ⟨c, hc⟩ := exists_profinitePow y a
  have h1 : (c : π.ker) = w := profinitePow_unique (profinitePow_map (G.D v).subtype continuous_subtype_val hc) hw
  exact Subtype.ext h1 ▸ hc

theorem flagStabiliser_le_vertexStabiliser_of_nod (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    {v : Fin (G.r + 1)} (b : FlagAtVertex G v) : St G b.1 ≤ VertexStabiliser₂ G v := by
  obtain ⟨b, rfl⟩ := b
  exact ((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2.1 b).2.1

theorem thickness_transport_and_flagStabiliser_map_along_edge (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h0) (hC' : IsCurveStabilizerProfinite C' ε h') {v w : Fin (G.r + 1)} {v' w' : Fin (G'.r + 1)}
    {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w} {t : π.ker} {b1' : FlagAtVertex G' v'} {b2' : FlagAtVertex G' w'} {t' : π'.ker}
    (hE : Edge G b1.1 b2.1 t) (hE' : Edge G' b1'.1 b2'.1 t') {ψ1 : (C v).M ≃+* (C' v').M}
    {ψ2 : (C w).M ≃+* (C' w').M} {Θ1 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'} {Θ2 : VertexStabiliser₂ G w ≃* VertexStabiliser₂ G' w'}
    (L1 : IsFlagLocalIso C C' b1 b1' ψ1 Θ1) (L2 : IsFlagLocalIso C C' b2 b2' ψ2 Θ2) (h1 : h' v' = h v) (h2 : h' w' = h w)
    {s1 : (C v).M} {s2 : (C w).M} (hs2 : (C w).Par b2 s2) {θ : E → ProfiniteInt₂} (hθ : IsThicknessClass C ε h b1 b2 t s1 s2 θ) :
    ∃ θ' : E' → ProfiniteInt₂, IsThicknessClass C' ε h' b1' b2' t' (ψ1 s1) (ψ2 s2) θ' ∧ ∀ (γ : VertexStabiliser₂ G v) (η : VertexStabiliser₂ G w),
      (γ : E) ∈ St G b1.1 → (η : E) = (t : E)⁻¹ * γ * t → (Θ1 γ : E') ∈ St G' b1'.1 ∧
      ∃ (a : ProfiniteInt₂) (j : π'.ker), PwA (G'.y b1'.1) a j ∧ (Θ1 γ : E') = j * (t' * Θ2 η * (t' : E')⁻¹) ∧
        θ' (Θ1 γ) - θ γ = -a := by
  classical
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  obtain ⟨T1, φ1, l1, a1, p1, c1, d1⟩ := L1
  obtain ⟨T2, φ2, l2, a2, p2, c2, d2⟩ := L2
  obtain ⟨O1, O2, κ1, κ2, o1, o2, k1, k2, hθ⟩ := hθ
  obtain ⟨O1', o1', e1, f1⟩ := kummerCocycle_transport (ε := ε) a1 l1 c1 d1 o1
  obtain ⟨O2', o2', e2, f2⟩ := kummerCocycle_transport (ε := ε) a2 l2 c2 d2 o2
  have K1 := ((kummer_cocycle_continuousOn_and_mul hK hS hp hH hG hε hC b1).2.2 O1 o1).1
  have K2 := ((kummer_cocycle_continuousOn_and_mul hK hS hp hH hG hε hC b2).2.2 O2 o2).1
  have K1' := ((kummer_cocycle_continuousOn_and_mul hK hS hp hH' hG' hε hC' b1').2.2 O1' o1').1
  have K2' := (kummer_cocycle_continuousOn_and_mul hK hS hp hH' hG' hε hC' b2').2.2 O2' o2'
  have K3 := (K2'.2 _ (fixed_parameter_map (hC w) (hC' w') l2 c2 hs2)).2 _ (f2 s2 κ2 k2)
  have S := (hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2.2 _ _ _ hE
  have S0 := (hS hp Γ E' π' g' n α' β' x' k' G' (isClosedSurfaceGroupExtension_transfer hH') hG').2.2.2.2.2.2.2
  have S' := S0.2 _ _ _ hE'
  obtain ⟨θ', hθ'⟩ : ∃ θ' : E' → ProfiniteInt₂, ∀ (γ : VertexStabiliser₂ G' v') (γ' : VertexStabiliser₂ G' w'), (γ' : E') = (t' : E')⁻¹ * γ * t' →
      θ' γ = h' v' * κ1 (Θ1.symm γ) + h' w' * κ2 (Θ2.symm γ') := by
    refine ⟨fun e => if H : e ∈ VertexStabiliser₂ G' v' ∧ (t' : E')⁻¹ * e * t' ∈ VertexStabiliser₂ G' w' then
      h' v' * κ1 (Θ1.symm ⟨e, H.1⟩) + h' w' * κ2 (Θ2.symm ⟨_, H.2⟩) else 0, fun γ γ' e => ?_⟩
    have H : (γ : E') ∈ VertexStabiliser₂ G' v' ∧ (t' : E')⁻¹ * γ * t' ∈ VertexStabiliser₂ G' w' := ⟨γ.2, e ▸ γ'.2⟩
    have e3 : γ' = ⟨_, H.2⟩ := Subtype.ext e
    rw [e3]
    exact dif_pos H
  refine ⟨θ', ⟨O1', O2', _, _, o1', o2', f1 s1 κ1 k1, f2 s2 κ2 k2, fun γ γ' _ e => hθ' γ γ' e⟩, fun γ η hγ hη => ?_⟩
  have g1 : (Θ1 γ : E') ∈ St G' b1'.1 := (K1' _).1 ((e1 γ).1 ((K1 γ).2 hγ))
  have g2 : (Θ2 η : E') ∈ St G' b2'.1 := (K2'.1 _).1 ((e2 η).1 ((K2 η).2 (hη ▸ (S.2 γ).1 hγ)))
  have g3 : (t' : E') * Θ2 η * (t' : E')⁻¹ ∈ St G' b1'.1 := (S'.2 _).2 (by
    rwa [show (t' : E')⁻¹ * (t' * Θ2 η * (t' : E')⁻¹) * t' = Θ2 η by group])
  have g4 : (Θ1 γ : E') * ((t' : E') * Θ2 η * (t' : E')⁻¹)⁻¹ ∈ St G' b1'.1 ⊓ π'.ker := by
    refine Subgroup.mem_inf.2 ⟨(St G' b1'.1).mul_mem g1 ((St G' b1'.1).inv_mem g3), ?_⟩
    have q1 : π' t' = 1 := t'.2
    have q2 : π t = 1 := t.2
    simp only [MonoidHom.mem_ker, map_mul, map_inv, p1, p2, hη, q1, q2, inv_one, one_mul, mul_one, mul_inv_cancel]
  rw [(S0.1 b1'.1).2.2.2.1] at g4
  obtain ⟨j, hj, ej⟩ := g4
  rw [Subgroup.subtype_apply] at ej
  obtain ⟨a, ha⟩ := exists_profinitePow_of_mem_procyclic hj
  have ej' : (Θ1 γ : E') = j * (t' * Θ2 η * (t' : E')⁻¹) := by rw [ej, inv_mul_cancel_right]
  have hi : PwA (G'.y b2'.1) (-a) (t'⁻¹ * j * t'⁻¹⁻¹) := by
    have q := profinitePow_conj t'⁻¹ ha
    rw [eq_inv_of_mul_eq_one_right S'.1, show t'⁻¹ * (t' * G'.y b2'.1 * t'⁻¹)⁻¹ * t'⁻¹⁻¹ = (G'.y b2'.1)⁻¹ by
      group] at q
    obtain ⟨c, hc⟩ := exists_profinitePow (G'.y b2'.1) 1
    simpa using profinitePow_trans (profinitePow_neg (profinitePow_one_self_of_profinitePow hc)) q
  have hD : t'⁻¹ * j * t'⁻¹⁻¹ ∈ G'.D w' := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.2 (yAt G' w' b2').2) (hG'.1.1 w').1 (profinitePow_mem_procyclic hi)
  have hi' : PwA (yAt G' w' b2') (-a) ⟨_, hD⟩ := pwA_of_pwA_coe_vertexGroup hH' hG' hi
  have q1 := K3.2.2.1 _ _ hi'
  have q2 := K3.2.1 (inc G' w' ⟨_, hD⟩) (Θ2 η) ((o2'.2 _).2 (profinitePow_mem_procyclic hi')) ((K2'.1 _).2 g2)
  rw [as_inc_val, cyclotomicCharacter_ker_eq_one, one_mul] at q2
  simp only [MulEquiv.symm_apply_apply] at q1 q2
  refine ⟨g1, a, j, ha, ej', ?_⟩
  rw [hθ' (Θ1 γ) (inc G' w' ⟨_, hD⟩ * Θ2 η) (by
    rw [Subgroup.coe_mul, as_inc_val, ej']
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group), hθ γ η hγ hη, q2, MulEquiv.symm_apply_apply, h1, ← h2]
  linear_combination q1

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
