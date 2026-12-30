import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CurveIsomorphisms.Gluing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Gluing.VertexCurve

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsQuotW IsQuotE)

open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
open AbsoluteGrothendieck.MarkedGraphOfGroups (as_inc_cont as_inc_val as_res as_res_val as_prj as_NE_tr as_tau tower_semilinear_of_semilinear_of_over)
variable {p : ℕ} [Fact p.Prime]
section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}
  {Γ' : Subgroup (padicAbsGaloisGroup p)} {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ'} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n}

theorem gluing_vertex_stabiliser_iff_and_unit_eq (hIs : NodalCurveGraphOfGroups.ExtensionIsoFromTowers p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x)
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
  have := compactSpace_vertexGroup₃ hH hG v
  have := compactSpace_vertexStabiliser₂ hS hp hH hG v
  have := compactSpace_vertexGroup₃ hH' hG' w
  have := compactSpace_vertexStabiliser₂ hS hp hH' hG' w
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
    (as_res Θ (VertexStabiliser₂ G v) (VertexStabiliser₂ G' w) hEv) (as_res φ (G.D v) (G'.D w) hD) τ u hε (hC v) (cvA_vertexStabiliser hS hp hH hG v) (hC' w)
    (cvA_vertexStabiliser hS hp hH' hG' w) b1 b2 b3 b4
  obtain ⟨h1, ψ, T, h2, h3, h4, h5, h6⟩ := key
  refine ⟨hEv, h1, ψ, T, h2, h3, fun γ γ' e => ?_, h5, fun T1 a1 a2 => h6 T1 a1 fun d => a2 d _ ?_⟩
  · rw [show γ' = as_res Θ (VertexStabiliser₂ G v) (VertexStabiliser₂ G' w) hEv γ from Subtype.ext (by rw [as_res_val, e])]
    exact h4 γ
  · rw [as_res_val, hφ]

end

theorem actionOnUnionOfTowers_of_stabilisers (hIs : NodalCurveGraphOfGroups.ExtensionIsoFromTowers p) (hS : Stab_Cut p) : ActionOnUnionOfTowers p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x k G ε C h hH hG hε hC e v w hD
  replace hH := isClosedSurfaceGroupExtension_transfer_gluing hH
  have hs := hS hp Γ E π g n α β x k G hH hG
  have hR := hs.1
  have hn := hs.2.2.2.2.1
  have hs1 := hs.2.2.1 e
  clear hs
  suffices H : ∀ (u : ProfiniteInt₂) (I : CuspidalGraphOfGroups.Iso G G), PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u I → h v * u = h w * chF π e ∧
      ∃ T : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T ∧
        (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G w), (γ' : E) = e * γ * e⁻¹ → (C v).ConjugatesAction (C w) T γ γ') ∧
        ∀ T1 : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T1 → (∀ (d : G.D v) (d' : G.D w),
          ((d' : π.ker) : E) = e * (d : π.ker) * e⁻¹ → (C v).ConjugatesAction (C w) T1 (inc G v d) (inc G w d')) → T1 = T from
    ⟨fun u I hI => (H u I hI).1, hs1.elim fun u a => a.elim fun I hI => (H u I hI.2.1).2⟩
  intro u I hI0
  refine hI0.elim fun f h0 => ?_
  have h1 := h0.1
  have h2 := h0.2
  clear hs1 h0 hI0
  have hvf := hR.1 w (I.σ v) (f v) fun d hd => by
    obtain ⟨a, rfl⟩ := (MulAut.conjNormal e : MulAut π.ker).surjective d
    exact (h1 v a).1 ((hD a).2 hd)
  have hv := hvf.1
  have hf := hvf.2
  clear hvf
  subst hv
  have b1 : Continuous (MulAut.conj e : E ≃* E) := (continuous_const.mul continuous_id).mul continuous_const
  have b2 : ∀ y : π.ker, (((MulAut.conjNormal e : MulAut π.ker) y : π.ker) : E) = (MulAut.conj e : E ≃* E) y :=
    fun y => by rw [MulAut.conjNormal_apply, MulAut.conj_apply]
  have b3 : ∀ a : E, (π ((MulAut.conj e : E ≃* E) a) : padicAbsGaloisGroup p) = (π e : padicAbsGaloisGroup p) * π a * (π e : padicAbsGaloisGroup p)⁻¹ :=
    fun a => by rw [MulAut.conj_apply, map_mul, map_mul, map_inv]; rfl
  have b4 : ∀ a : E, a ∈ E1 G ↔ (MulAut.conj e : E ≃* E) a ∈ E1 G := fun a =>
    ⟨fun ha => hn.conj_mem a ha e, fun ha => by simpa [mul_assoc] using hn.conj_mem _ ha e⁻¹⟩
  have b5 : ∀ b : FlagAtVertex G v, ∃ d ∈ G.D (I.σ v), PwA (G.y (as_tau I v b).1) u
      (d⁻¹ * (MulAut.conjNormal e : MulAut π.ker) (G.y b.1) * d) := fun b => by
    obtain ⟨b, rfl⟩ := b
    obtain ⟨d, hd, hb⟩ := h2 b
    exact ⟨_, mul_mem hf hd, hb⟩
  have key := gluing_vertex_stabiliser_iff_and_unit_eq hIs hS hp hH hG hH hG hε hC hC (MulAut.conj e) (MulAut.conjNormal e) b1 b2 (π e) b3 b4
    hD (as_tau I v) u b5
  have a2 := key.2.1
  refine key.2.2.elim fun ψ k1 => k1.elim fun T k2 => ?_
  have a3 := k2.1
  have a4 := k2.2.1
  have a5 := k2.2.2.1
  have a6 := k2.2.2.2.2
  exact ⟨a2, T, tower_semilinear_of_semilinear_of_over a3 a4,
    fun γ γ' h5 => a5 γ γ' (by rw [MulAut.conj_apply, h5]),
    fun T1 c1 c2 => a6 T1 c1 fun d d' h5 => c2 d d' (by rw [h5, MulAut.conj_apply])⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
