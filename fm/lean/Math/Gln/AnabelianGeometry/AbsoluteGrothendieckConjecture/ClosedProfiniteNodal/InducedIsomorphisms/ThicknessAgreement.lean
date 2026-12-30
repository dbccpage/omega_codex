import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.ThicknessAlongEdge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.EdgeComparison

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

theorem pwA_conjNormal_inv_mul (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    {b : GraphFlag k n} {γ : E} (hγ : γ ∈ St G b) {m : ProfiniteInt₂} {c : π.ker} (hc : PwA (G.y b) m c) :
    PwA (G.y b) (-((chF π γ - 1) * m)) (MulAut.conjNormal γ c⁻¹ * c) := by
  have h1 := ((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2.1 b).2.2.2.2.2.1 γ hγ
  have h2 := profinitePow_map ((MulAut.conjNormal γ : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π γ) (profinitePow_neg hc)
  have h3 := profinitePow_add (profinitePow_trans h1 h2) hc
  rwa [show chF π γ * -m + m = -((chF π γ - 1) * m) by ring] at h3

theorem edge_agreement_of_thickness_class (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h0) (hC' : IsCurveStabilizerProfinite C' ε h') {v w : Fin (G.r + 1)} {v' w' : Fin (G'.r + 1)}
    {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w} {t : π.ker} {b1' : FlagAtVertex G' v'} {b2' : FlagAtVertex G' w'} {t' : π'.ker}
    (hE : Edge G b1.1 b2.1 t) (hE' : Edge G' b1'.1 b2'.1 t') {ψ1 : (C v).M ≃+* (C' v').M}
    {ψ2 : (C w).M ≃+* (C' w').M} {Θ1 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'} {Θ2 : VertexStabiliser₂ G w ≃* VertexStabiliser₂ G' w'}
    (L1 : IsFlagLocalIso C C' b1 b1' ψ1 Θ1) (L2 : IsFlagLocalIso C C' b2 b2' ψ2 Θ2) (h1 : h' v' = h v) (h2 : h' w' = h w)
    {s1 : (C v).M} {s2 : (C w).M} (hs1 : (C v).Par b1 s1) (hs2 : (C w).Par b2 s2) {θ : E → ProfiniteInt₂}
    (hθ : IsThicknessClass C ε h b1 b2 t s1 s2 θ)
    (H : ∀ θ' : E' → ProfiniteInt₂, IsThicknessClass C' ε h' b1' b2' t' (ψ1 s1) (ψ2 s2) θ' → ∃ m : ProfiniteInt₂, ∀ γ ∈ St G b1.1,
      ∀ γ' ∈ St G' b1'.1, π γ = π' γ' → θ' γ' - θ γ = (chF π γ - 1) * m) :
    ∃ s : π'.ker, ∀ (γ : VertexStabiliser₂ G v) (η : VertexStabiliser₂ G w), (γ : E) ∈ St G b1.1 → (η : E) = (t : E)⁻¹ * γ * t →
      (Θ1 γ : E') = s * Θ2 η * (s : E')⁻¹ := by
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  obtain ⟨θ', a1, a2⟩ := thickness_transport_and_flagStabiliser_map_along_edge hK hS hp hH hG hH' hG' hε hC hC' hE hE' L1 L2 h1 h2 hs2 hθ
  obtain ⟨m, hm⟩ := H θ' a1
  obtain ⟨c, hc⟩ := exists_profinitePow (G'.y b1'.1) m
  obtain ⟨_, _, -, -, p1, -⟩ := L1
  refine ⟨c * t', fun γ η hγ hη => ?_⟩
  obtain ⟨g1, a, j, ha, ej, e⟩ := a2 γ η hγ hη
  have q := pwA_conjNormal_inv_mul hS hp hH' hG' g1 hc
  rw [cyclotomicCharacter_eq_of_proj_eq (p1 γ), ← hm γ hγ _ g1 (p1 γ).symm, e, neg_neg] at q
  rw [profinitePow_unique ha q, Subgroup.coe_mul, MulAut.conjNormal_apply, Subgroup.coe_inv] at ej
  rw [Subgroup.coe_mul]
  generalize (Θ1 γ : E') = A at ej
  calc A = c * ((A * (c : E')⁻¹ * A⁻¹ * c)⁻¹ * A) * (c : E')⁻¹ := by group
    _ = _ := by
      rw [inv_mul_eq_iff_eq_mul.2 ej]
      group

theorem thickness_class_of_edge_agreement (hT : EdgeThicknessClassStatement p) (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h0) (hC' : IsCurveStabilizerProfinite C' ε h') {v w : Fin (G.r + 1)} {v' w' : Fin (G'.r + 1)}
    {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w} {t : π.ker} {b1' : FlagAtVertex G' v'} {b2' : FlagAtVertex G' w'} {t' : π'.ker}
    (hE : Edge G b1.1 b2.1 t) (hE' : Edge G' b1'.1 b2'.1 t') {ψ1 : (C v).M ≃+* (C' v').M}
    {ψ2 : (C w).M ≃+* (C' w').M} {Θ1 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'} {Θ2 : VertexStabiliser₂ G w ≃* VertexStabiliser₂ G' w'}
    (L1 : IsFlagLocalIso C C' b1 b1' ψ1 Θ1) (L2 : IsFlagLocalIso C C' b2 b2' ψ2 Θ2) (h1 : h' v' = h v) (h2 : h' w' = h w)
    {s1 : (C v).M} {s2 : (C w).M} (hs1 : (C v).Par b1 s1) (hs2 : (C w).Par b2 s2) {θ : E → ProfiniteInt₂}
    (hθ : IsThicknessClass C ε h b1 b2 t s1 s2 θ)
    (s : π'.ker) (H : ∀ (γ : VertexStabiliser₂ G v) (η : VertexStabiliser₂ G w), (γ : E) ∈ St G b1.1 → (η : E) = (t : E)⁻¹ * γ * t →
      (Θ1 γ : E') = s * Θ2 η * (s : E')⁻¹) {θ' : E' → ProfiniteInt₂} (hθ' : IsThicknessClass C' ε h' b1' b2' t' (ψ1 s1) (ψ2 s2) θ') :
    ∃ m : ProfiniteInt₂, ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G' b1'.1, π γ = π' γ' → θ' γ' - θ γ = (chF π γ - 1) * m := by
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  obtain ⟨θ2, a1, a2⟩ := thickness_transport_and_flagStabiliser_map_along_edge hK hS hp hH hG hH' hG' hε hC hC' hE hE' L1 L2 h1 h2 hs2 hθ
  obtain ⟨T1, φ1, l1, -, p1, c1, d1⟩ := L1
  obtain ⟨T2, φ2, l2, -, -, c2, -⟩ := L2
  have T0 := hT hp Γ E' π' g' n α' β' x' k' G' ε C' h' hH' hG' hε hC' v' w' b1' b2' t' hE'
  have T3 := (T0.2.2.2.2.2 _ _ (fixed_parameter_map (hC v) (hC' v') l1 c1 hs1) (fixed_parameter_map (hC w) (hC' w') l2 c2 hs2)).2 θ2 a1
  obtain ⟨m0, hm0⟩ := T3.2.2.2 θ' hθ'
  have S := (hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2
  have hmax := ((hS hp Γ E' π' g' n α' β' x' k' G' (isClosedSurfaceGroupExtension_transfer hH') hG').2.2.2.2.2.2.2.1 b1'.1).2.2.2.2.1
  have hη : ∀ γ ∈ St G b1.1, (t : E)⁻¹ * γ * t ∈ VertexStabiliser₂ G w := fun γ hγ =>
    flagStabiliser_le_vertexStabiliser_of_nod hS hp hH hG b2 (((S.2 _ _ _ hE).2 γ).1 hγ)
  have hc : s * t'⁻¹ ∈ Cyc (G'.y b1'.1) := by
    obtain ⟨d, hd⟩ := φ1.surjective (yAt G' v' b1')
    have hy : ((inc G v d : VertexStabiliser₂ G v) : E) ∈ St G b1.1 :=
      (Subgroup.mem_inf.1 (((S.1 b1.1).2.2.2.1).symm ▸
        ⟨d, (mem_cyc_yAt_iff hH hG b1 d).1 ((d1 d).2 (hd.symm ▸ grp_self _)), rfl⟩ : _ ∈ St G b1.1 ⊓ π.ker)).1
    obtain ⟨-, a, j, ha, ej, -⟩ := a2 _ ⟨_, hη _ hy⟩ hy rfl
    have e2 := H _ ⟨_, hη _ hy⟩ hy rfl
    rw [l1.2.2, as_inc_val, hd] at ej e2
    have e3 : (s * t'⁻¹)⁻¹ * G'.y b1'.1 * (s * t'⁻¹) = j⁻¹ * G'.y b1'.1 := Subtype.ext (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      change _ * ((yAt G' v' b1' : π'.ker) : E') * _ = _ * ((yAt G' v' b1' : π'.ker) : E')
      rw [inv_mul_eq_iff_eq_mul.2 ej, e2]
      group)
    exact flagGroup_self_normalizing (hS hp Γ E' π' g' n α' β' x' k' G' (isClosedSurfaceGroupExtension_transfer hH') hG').1 (fun w => (hG'.1.1 w).1) hG'.1.2.1
      (e3.symm ▸ mul_mem (inv_mem (profinitePow_mem_procyclic ha)) (grp_self _))
  obtain ⟨m, hm⟩ := exists_profinitePow_of_mem_procyclic hc
  refine ⟨m0 + m, fun γ hγ γ' hγ' e => ?_⟩
  obtain ⟨g1, a, j, ha, ej, e1⟩ := a2 ⟨γ, flagStabiliser_le_vertexStabiliser_of_nod hS hp hH hG b1 hγ⟩ ⟨_, hη γ hγ⟩ hγ rfl
  have e2 := H ⟨γ, flagStabiliser_le_vertexStabiliser_of_nod hS hp hH hG b1 hγ⟩ ⟨_, hη γ hγ⟩ hγ rfl
  have e4 := p1 ⟨γ, flagStabiliser_le_vertexStabiliser_of_nod hS hp hH hG b1 hγ⟩
  have q := pwA_conjNormal_inv_mul hS hp hH' hG' g1 hm
  rw [cyclotomicCharacter_eq_of_proj_eq e4] at q
  generalize (Θ1 ⟨γ, flagStabiliser_le_vertexStabiliser_of_nod hS hp hH hG b1 hγ⟩ : E') = A at g1 ej e1 e2 e4 q
  have e5 : MulAut.conjNormal A (s * t'⁻¹)⁻¹ * (s * t'⁻¹) = j := Subtype.ext (by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    rw [eq_mul_inv_of_mul_eq ej.symm, e2]
    group)
  rw [e5] at q
  have e6 := hmax _ _ _ ha q
  have g4 : γ' * A⁻¹ ∈ St G' b1'.1 ⊓ π'.ker := Subgroup.mem_inf.2
    ⟨(St G' b1'.1).mul_mem hγ' ((St G' b1'.1).inv_mem g1), by
      rw [MonoidHom.mem_ker, map_mul, map_inv, e4, ← e, mul_inv_cancel]⟩
  have g5 := T3.2.1 _ (Subgroup.mem_inf.1 g4).1 A g1
  rw [T0.2.2.2.1] at g4
  obtain ⟨i, hi, ei⟩ := g4
  rw [Subgroup.subtype_apply] at ei
  rw [inv_mul_cancel_right, ← ei, T3.2.2.1 i hi, cyclotomicCharacter_ker_eq_one] at g5
  have g6 := hm0 γ' hγ'
  rw [cyclotomicCharacter_eq_of_proj_eq e.symm] at g6
  change θ2 A - θ γ = -a at e1
  change a = -((chF π γ - 1) * m) at e6
  linear_combination g6 + g5 + e1 - e6

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
