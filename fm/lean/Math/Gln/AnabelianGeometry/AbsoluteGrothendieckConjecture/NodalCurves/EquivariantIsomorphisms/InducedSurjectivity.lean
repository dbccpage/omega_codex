import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.InducedExistenceUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.SubgroupImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.LocalConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.Extension

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

theorem exists_markedIso_inducing_unique_up_to_conj₃ (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hLf : CurveIsoLiftsToExtensions₂ p) (hK : KummerCocycleProperties p) (hT : EdgeThicknessClass₃ p) (hX : StabiliserIsosGlueToFlagFixing p)
    (hLm : Lim_Cut p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g)
    (hN : Nodes π x G.c) (hH' : Hyp p π' α' β' x') (hG' : G'.Good p x' g') (hN' : Nodes π' x' G'.c)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (hC' : HasCurveVertexStabilisers C' ε h')
    (δ : GraphFieldBijection C C') (hδ : δ.IsNodalDataIso ε h h') (hE : δ.Eqv) : ∃ Θ : E ≃* E', MkIso π π' x x' Θ ∧ δ.Ind Θ ∧
      ∀ Θ1 : E ≃* E', MkIso π π' x x' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have hsat := fun {e : E} {e' : E'} => mem_flagFixing_iff_of_equivariant (e := e) (e' := e') hI hIs hS hp hH hG hN hH' hG' hN' hε hC hC' hδ hE
  have k0 : ∀ v : Fin (G.r + 1), ∃ (T : Fx (C v).π ≃+* Fx (C' (δ.I.σ v)).π) (Θ : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (δ.I.σ v))
      (φ : G.D v ≃* G'.D (δ.I.σ v)), (C v).OverT (C' (δ.I.σ v)) (δ.ψ v) T ∧ Continuous Θ ∧ Continuous φ ∧
      (∀ e : VertexStabiliser₂ G v, (C v).ConjugatesAction (C' (δ.I.σ v)) T e (Θ e)) ∧
      (∀ d : G.D v, Θ (inc G v d) = inc G' (δ.I.σ v) (φ d)) ∧
      (∀ e : VertexStabiliser₂ G v, prj π' (VertexStabiliser₂ G' (δ.I.σ v)) (Θ e) = prj π (VertexStabiliser₂ G v) e) ∧
      ∀ c : FlagAtVertex G v, IsConj (φ (yAt G v c)) (yAt G' (δ.I.σ v) (as_tau δ.I v c)) := fun v => by
    have := compactSpace_vertexGroup₄ hH hG v
    have := compactSpace_vertexStabiliser₃ hS hp hH hG hN v
    have := compactSpace_vertexGroup₄ hH' hG' (δ.I.σ v)
    have := compactSpace_vertexStabiliser₃ hS hp hH' hG' hN' (δ.I.σ v)
    have q := hC' (δ.I.σ v)
    rw [(hδ.2.1 v).2.1] at q
    exact hLf hI hp (G.D v) (VertexStabiliser₂ G v) (FlagAtVertex G v) (C v) (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) (h v) (G.gv v)
      (G'.D (δ.I.σ v)) (VertexStabiliser₂ G' (δ.I.σ v)) (FlagAtVertex G' (δ.I.σ v)) (C' (δ.I.σ v)) (inc G' (δ.I.σ v))
      (prj π' (VertexStabiliser₂ G' (δ.I.σ v))) (yAt G' (δ.I.σ v)) (G'.gv (δ.I.σ v)) ε (δ.ψ v) (as_tau δ.I v) hε (hC v)
      (curve_hypotheses_at_vertex hS hp hH hG hN v) q (curve_hypotheses_at_vertex hS hp hH' hG' hN' _)
      (le_antisymm (vertexStabiliser_range_le hS hp hH' hG' hN' (fun _ _ a => (hsat a).1) _ _)
        (vertexStabiliser_range_le hS hp hH hG hN (fun _ _ a => (hsat a.symm).2) _ _)) (hδ.2.1 v).1
      (fun e e' a => (hδ.2.1 v).2.2.1 e e' (Subtype.ext a)) fun c => (hδ.2.1 v).2.2.2 c _ (as_tau_val _ _ _)
  choose T Θ φ ho cΘ cφ hc hi hπ hy using k0
  have hπ' : ∀ (v : Fin (G.r + 1)) (e : VertexStabiliser₂ G v), π' (Θ v e) = π e := fun v e => Subtype.ext (hπ v e)
  have hLG : ∀ (v : Fin (G.r + 1)) (b : FlagAtVertex G v), IsFlagLocalIsoUpToConj₂ C C' b (as_tau δ.I v b) (δ.ψ v) (Θ v) := fun v b =>
    ⟨T v, φ v, ⟨ho v, hc v, hi v⟩, (hδ.2.1 v).1, hπ' v, (hδ.2.1 v).2.2.2 b _ (as_tau_val _ _ _), cφ v, hy v b⟩
  have k1 : ∀ e : Fin k, ∃ s : π'.ker, ∀ (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)),
      (γ : E) ∈ St G (Sum.inl (e, true)) → (η : E) = (G.t e : E)⁻¹ * γ * G.t e →
      (Θ _ γ : E') = s * Θ _ η * (s : E')⁻¹ := fun e => by
    have hE : Edge G (⟨Sum.inl (e, true), rfl⟩ : FlagAtVertex G (G.vt e)).1 (⟨Sum.inl (e, false), rfl⟩ : FlagAtVertex G (G.vo e)).1
      (G.t e) := ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩
    refine (as_edge_ex δ.I hδ.1 e).elim fun t' hE' => ?_
    refine (kummer_cocycle_at_flag hK hS hp hH hG hN hε hC (⟨Sum.inl (e, true), rfl⟩ : FlagAtVertex G (G.vt e))).1.elim fun s1 p1 => ?_
    refine (kummer_cocycle_at_flag hK hS hp hH hG hN hε hC (⟨Sum.inl (e, false), rfl⟩ : FlagAtVertex G (G.vo e))).1.elim fun s2 p2 => ?_
    refine ((hT hp Γ E π g n α β x k G ε C h hH hG hN hε hC _ _ _ _ _ hE).2.2.2.2.2 s1 s2 p1 p2).1.elim fun θ hθ => ?_
    exact as_c2 hK hS hp hH hG hN hH' hG' hN' hε hC hC' hE hE' (hLG _ _) (hLG _ _) (hδ.2.1 _).2.1 (hδ.2.1 _).2.1
      p1 p2 hθ fun θ' hθ' => hδ.2.2 _ _ _ _ _ (as_tau δ.I _ ⟨Sum.inl (e, true), rfl⟩)
        (as_tau δ.I _ ⟨Sum.inl (e, false), rfl⟩) t' s1 s2 θ θ' hE hE' (as_tau_val _ _ _) p1 p2 hθ hθ'
  choose s hs using k1
  have k9 := hX hS hLm hp Γ E π g n α β x E' π' g' α' β' x' k k' G G' δ.I Θ φ s hH hH' hG hN hG' hN' hδ.1
    (fun v => ⟨cΘ v, cφ v, hπ' v, hi v, fun b b' e => (Subtype.ext e : b' = as_tau δ.I v b) ▸ hy v b⟩) hs
  have hk := (hS hp Γ E π g n α β x k G hH hG hN).2.2.2.2.1
  have k2 : ∃ (Ψ : E ≃* E') (q : Fin (G.r + 1) → π'.ker), MkIso π π' x x' Ψ ∧
      ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v), Ψ γ = q v * Θ v γ * (q v : E')⁻¹ := by
    refine k9.elim fun Ψ a => a.elim fun q a => ?_
    refine (exists_mulEquiv_extending_flagFixing hS hp hH hG hN hH' hG' hN' hk Ψ a.1 a.2.1 fun s =>
      exists_lift_global_conj hS hLm hp hH hG hN hH' hG' hN' hk Ψ a.1 a.2.1 s
        (exists_lift_local_conj hI hIs hS hp hH hG hN hH' hG' hN' hε hC hC' hE hk T Θ ho hc Ψ q a.2.1 a.2.2.2 s)).elim fun Ψ1 b => ?_
    exact ⟨Ψ1, q, ⟨b.1, b.2.1, fun j => (a.2.2.1 j ⟨_, hk (x j).2⟩ rfl).imp fun f hf =>
      (b.2.2 ⟨_, hk (x j).2⟩).trans hf⟩, fun v γ => (b.2.2 ⟨γ, γ.2.1⟩).trans (a.2.2.2 v γ ⟨γ, γ.2.1⟩ rfl)⟩
  clear k9
  refine k2.elim fun Ψ k3 => k3.elim fun q k4 => ?_
  have hq : ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v), (Θ v γ : E') = (q v : E')⁻¹ * Ψ γ * q v := fun v γ => by
    rw [k4.2]; group
  have hInd : ∀ (Θ1 : E ≃* E') (f : π'.ker), (∀ e : E, Θ1 e = f * Ψ e * (f : E')⁻¹) → δ.Ind Θ1 := by
    intro Θ1 f hf v
    have e1 : ∀ γ : E, ((f * q v : π'.ker) : E')⁻¹ * Θ1 γ * (f * q v : π'.ker) = (q v : E')⁻¹ * Ψ γ * q v :=
      fun γ => by rw [hf, Subgroup.coe_mul]; group
    refine ⟨f * q v, T v, fun γ => ?_, ho v, fun γ γ' e => ?_⟩
    · rw [e1]
      refine ⟨fun a => hq v ⟨γ, a⟩ ▸ (Θ v ⟨γ, a⟩).2, fun a => ?_⟩
      have e2 := hq v ((Θ v).symm ⟨_, a⟩)
      rw [MulEquiv.apply_symm_apply] at e2
      have e3 : γ = ((Θ v).symm ⟨_, a⟩ : VertexStabiliser₂ G v) := Ψ.injective (mul_left_cancel (mul_right_cancel e2))
      rw [e3]
      exact ((Θ v).symm ⟨_, a⟩).2
    · have e2 : γ' = Θ v γ := Subtype.ext (by rw [e, e1, hq])
      rw [e2]
      exact hc v γ
  refine ⟨Ψ, k4.1, hInd Ψ 1 fun e => by simp, fun Θ1 hΘ1 => ⟨fun hI1 => ?_, fun a => a.elim (hInd Θ1)⟩⟩
  have hs1 : Continuous Ψ.symm := as_symm_cont Ψ k4.1.1
  have hp1 : ∀ e : E', π (Ψ.symm e) = π' e := fun e => by rw [← k4.1.2.1, MulEquiv.apply_symm_apply]
  refine (as_inj hS hLm hp Γ E π g n α β x k G (Θ1.trans Ψ.symm) hH hG hN (hs1.comp hΘ1.1)
    (fun e => by rw [MulEquiv.trans_apply, hp1, hΘ1.2.1]) fun v => ?_).elim fun f hf =>
    ⟨⟨Ψ f, by rw [MonoidHom.mem_ker, k4.1.2.1]; exact f.2⟩, fun e => ?_⟩
  · refine (hI1 v).elim fun f1 a => a.elim fun T1 a => (as_gal (hC' _) (ho v) a.2.1).elim fun c hc1 => ?_
    have q1 : π' c = 1 := Subtype.ext hc1.1
    have q2 : π' f1 = 1 := f1.2
    have q3 : π' (q v) = 1 := (q v).2
    refine ⟨⟨Ψ.symm (f1 * c * (q v : E')⁻¹), by
      rw [MonoidHom.mem_ker, hp1, map_mul, map_mul, map_inv, q1, q2, q3, inv_one, mul_one, mul_one]⟩,
      fun γ hγ => Ψ.injective ?_⟩
    have e1 := congrArg Subtype.val (hc1.2 ⟨γ, hγ⟩ ⟨_, (a.1 γ).1 hγ⟩ _ (a.2.2 _ _ rfl) (hc v _))
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hq] at e1
    change (f1 : E')⁻¹ * Θ1 γ * f1 = c * ((q v : E')⁻¹ * Ψ γ * q v) * (c : E')⁻¹ at e1
    rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, map_mul Ψ, map_mul Ψ, map_inv Ψ, Subtype.coe_mk,
      MulEquiv.apply_symm_apply]
    calc Θ1 γ = f1 * ((f1 : E')⁻¹ * Θ1 γ * f1) * (f1 : E')⁻¹ := by group
      _ = _ := by rw [e1]; group
  · have := congrArg Ψ (hf e)
    rwa [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, map_mul, map_mul, map_inv] at this

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
