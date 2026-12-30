import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.VertexIsomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.VertexCurve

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
  {Γ' : Subgroup (padicAbsGaloisGroup p)} {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ'} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n}

theorem vertex_stabiliser_iff_and_unit_eq (hIs : NodalCurveGraphOfGroups.ExtensionIsoFromTowers p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x)
    (hG : Nod p π x g G) (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    {ε : ℕ+ → Qb p} (hε : IsCompatiblePrimitiveRootSystem₃ ε) {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}
    (hC : IsCurveStabilizerProfinite C ε h) {C' : Cvs G'} {h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ} (hC' : IsCurveStabilizerProfinite C' ε h') (Θ : E ≃* E')
    (φ : π.ker ≃* π'.ker) (hΘ : Continuous Θ) (hφ : ∀ y : π.ker, (φ y : E') = Θ y) (σ : padicAbsGaloisGroup p)
    (hσ : ∀ e : E, (π' (Θ e) : padicAbsGaloisGroup p) = σ * π e * σ⁻¹) (hE : ∀ e : E, e ∈ E1 G ↔ Θ e ∈ E1 G')
    {v : Fin (G.r + 1)} {w : Fin (G'.r + 1)} (hD : ∀ d : π.ker, d ∈ G.D v ↔ φ d ∈ G'.D w)
    (τ : FlagAtVertex G v ≃ FlagAtVertex G' w) (u : ProfiniteInt₂)
    (hy : ∀ b : FlagAtVertex G v, ∃ d ∈ G'.D w, PwA (G'.y (τ b).1) u (d⁻¹ * φ (G.y b.1) * d)) :
    (∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ Θ γ ∈ VertexStabiliser₂ G' w) ∧ (h v : ProfiniteInt₂) * u = h' w * chA p σ ∧
    ∃ (ψ : (C v).M ≃+* (C' w).M) (T : Fx (C v).π ≃+* Fx (C' w).π), ProPCurveIsomorphisms.Semi p σ ψ ∧ (C v).OverT (C' w) ψ T ∧
      (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G' w), (γ' : E') = Θ γ → (C v).ConjugatesAction (C' w) T γ γ') ∧
      (∀ (b : FlagAtVertex G v) (z : (C v).M), z ∈ ((C v).b b).1 ↔ ψ z ∈ ((C' w).b (τ b)).1) ∧
      ∀ T1 : Fx (C v).π ≃+* Fx (C' w).π, (C v).SemiT (C' w) σ T1 → (∀ (d : G.D v) (d' : G'.D w),
        ((d' : π'.ker) : E') = Θ (d : π.ker) → (C v).ConjugatesAction (C' w) T1 (inc G v d) (inc G' w d')) → T1 = T := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have := compactSpace_vertexGroup_nodal hH hG v
  have := compactSpace_vertexStabiliser_nodal hS hp hH hG v
  have := compactSpace_vertexGroup_nodal hH' hG' w
  have := compactSpace_vertexStabiliser_nodal hS hp hH' hG' w
  have hEv : ∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ Θ γ ∈ VertexStabiliser₂ G' w := fun γ => and_congr (hE γ) (as_NE_tr Θ φ hφ hD γ)
  have b1 : Continuous (as_res Θ (VertexStabiliser₂ G v) (VertexStabiliser₂ G' w) hEv) := (hΘ.comp continuous_subtype_val).subtype_mk _
  have b2 : ∀ d : G.D v, as_res Θ (VertexStabiliser₂ G v) (VertexStabiliser₂ G' w) hEv (inc G v d) = inc G' w (as_res φ (G.D v) (G'.D w) hD d) :=
    fun d => Subtype.ext (by rw [as_res_val, as_inc_val, as_inc_val, as_res_val, hφ])
  have b3 : ∀ e : VertexStabiliser₂ G v, prj π' (VertexStabiliser₂ G' w) (as_res Θ (VertexStabiliser₂ G v) (VertexStabiliser₂ G' w) hEv e) = σ * prj π (VertexStabiliser₂ G v) e * σ⁻¹ :=
    fun e => by rw [as_prj, as_prj, as_res_val, hσ]
  have b4 : ∀ b : FlagAtVertex G v, ∃ f : G'.D w, PwA (yAt G' w (τ b)) u
      (f⁻¹ * as_res φ (G.D v) (G'.D w) hD (yAt G v b) * f) := fun b => by
    obtain ⟨d, hd, hb⟩ := hy b
    obtain ⟨a, ha⟩ := exists_profinitePow (yAt G' w (τ b)) u
    refine ⟨⟨d, hd⟩, ?_⟩
    have h1 : (a : π'.ker) = d⁻¹ * φ (G.y b.1) * d :=
      profinitePow_unique (profinitePow_map (G'.D w).subtype continuous_subtype_val ha) hb
    have h2 : a = (⟨d, hd⟩ : G'.D w)⁻¹ * as_res φ (G.D v) (G'.D w) hD (yAt G v b) * ⟨d, hd⟩ :=
      Subtype.ext (by rw [h1, Subgroup.coe_mul, Subgroup.coe_mul, as_res_val]; rfl)
    exact h2 ▸ ha
  have key := hIs hp (G.D v) (VertexStabiliser₂ G v) (FlagAtVertex G v) (C v) (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) (h v) (G.gv v)
    (G'.D w) (VertexStabiliser₂ G' w) (FlagAtVertex G' w) (C' w) (inc G' w) (prj π' (VertexStabiliser₂ G' w)) (yAt G' w) (h' w) (G'.gv w) ε σ
    (as_res Θ (VertexStabiliser₂ G v) (VertexStabiliser₂ G' w) hEv) (as_res φ (G.D v) (G'.D w) hD) τ u hε (hC v) (cvA_vertexStabiliser_nodal hS hp hH hG v) (hC' w)
    (cvA_vertexStabiliser_nodal hS hp hH' hG' w) b1 b2 b3 b4
  obtain ⟨h1, ψ, T, h2, h3, h4, h5, h6⟩ := key
  refine ⟨hEv, h1, ψ, T, h2, h3, fun γ γ' e => ?_, h5, fun T1 a1 a2 => h6 T1 a1 fun d => a2 d _ ?_⟩
  · rw [show γ' = as_res Θ (VertexStabiliser₂ G v) (VertexStabiliser₂ G' w) hEv γ from Subtype.ext (by rw [as_res_val, e])]
    exact h4 γ
  · rw [as_res_val, hφ]

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
