import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.Surjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.ExistenceUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.UnitScaling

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
  {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ}

theorem exists_markedIso_inducing_unique_up_to_conj (hLf : NodalCurveGraphOfGroups.CurveIsoLiftsToExtensions p) (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hT : EdgeThicknessClassStatement p) (hX : Ext_Cut p) (hJ : Inj_Cut p)
    (hLm : NodalCurveGraphOfGroups.Lim_Cut) (hZ : H0_Cut p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hG' : Nod p π' x' g' G')
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) (hC' : IsCurveStabilizerProfinite C' ε h') (h1 : E1 G = ⊤) (h1' : E1 G' = ⊤)
    (δ : GraphFieldBijection C C') (u : ProfiniteInt₂ˣ) (hδ : DIs δ ε (fun v : Fin (G.r + 1) => u * h v) h') :
    ∃ Θ : E ≃* E', MkIso π π' x x' Θ ∧ δ.Ind Θ ∧
      ∀ Θ1 : E ≃* E', MkIso π π' x x' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have k0 : ∀ v : Fin (G.r + 1), ∃ (T : Fx (C v).π ≃+* Fx (C' (δ.I.σ v)).π) (Θ : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (δ.I.σ v))
      (φ : G.D v ≃* G'.D (δ.I.σ v)), (C v).OverT (C' (δ.I.σ v)) (δ.ψ v) T ∧ Continuous Θ ∧ Continuous φ ∧
      (∀ e : VertexStabiliser₂ G v, (C v).ConjugatesAction (C' (δ.I.σ v)) T e (Θ e)) ∧
      (∀ d : G.D v, Θ (inc G v d) = inc G' (δ.I.σ v) (φ d)) ∧
      (∀ e : VertexStabiliser₂ G v, prj π' (VertexStabiliser₂ G' (δ.I.σ v)) (Θ e) = prj π (VertexStabiliser₂ G v) e) ∧
      ∀ c : FlagAtVertex G v, ∃ d : G'.D (δ.I.σ v),
        PwA (yAt G' (δ.I.σ v) (as_tau δ.I v c)) u (d * φ (yAt G v c) * d⁻¹) := fun v => by
    have := compactSpace_vertexGroup_nodal hH hG v
    have := compactSpace_vertexStabiliser_nodal hS hp hH hG v
    have := compactSpace_vertexGroup_nodal hH' hG' (δ.I.σ v)
    have := compactSpace_vertexStabiliser_nodal hS hp hH' hG' (δ.I.σ v)
    have q0 := hC' (δ.I.σ v)
    rw [(hδ.2.1 v).2.1] at q0
    choose w hw using fun c : FlagAtVertex G' (δ.I.σ v) => exists_profinitePow (yAt G' (δ.I.σ v) c) u
    have q := isA_of_unit_pow_generators q0 hw
    have key := hLf hp (G.D v) (VertexStabiliser₂ G v) (FlagAtVertex G v) (C v) (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) (h v) (G.gv v)
      (G'.D (δ.I.σ v)) (VertexStabiliser₂ G' (δ.I.σ v)) (FlagAtVertex G' (δ.I.σ v)) (C' (δ.I.σ v)) (inc G' (δ.I.σ v))
      (prj π' (VertexStabiliser₂ G' (δ.I.σ v))) w (G'.gv (δ.I.σ v)) ε (δ.ψ v) (as_tau δ.I v) hε (hC v)
      (cvA_vertexStabiliser_nodal hS hp hH hG v) q (cvA_of_unit_pow_generators (cvA_vertexStabiliser_nodal hS hp hH' hG' _) hw)
      ((range_proj_vertexStabiliser_eq hS hp hH hG h1 v).trans (range_proj_vertexStabiliser_eq hS hp hH' hG' h1' _).symm) (hδ.2.1 v).1
      (fun e e' a => (hδ.2.1 v).2.2.1 e e' (Subtype.ext a)) fun c => (hδ.2.1 v).2.2.2 c _ (as_tau_val _ _ _)
    refine key.imp fun T a => a.imp fun Θ a => a.imp fun φ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1,
      a.2.2.2.2.2.1, fun c => (isConj_iff.1 (a.2.2.2.2.2.2 c)).imp fun d hd => by rw [hd]; exact hw _⟩
  choose T Θ φ ho cΘ cφ hc hi hπ hy using k0
  have hπ' : ∀ (v : Fin (G.r + 1)) (e : VertexStabiliser₂ G v), π' (Θ v e) = π e := fun v e => Subtype.ext (hπ v e)
  have hLG : ∀ (v : Fin (G.r + 1)) (b : FlagAtVertex G v), isLocalIsoAtFlagUpToConj C C' b (as_tau δ.I v b) (δ.ψ v) (Θ v) := fun v b =>
    ⟨T v, φ v, ⟨ho v, hc v, hi v⟩, (hδ.2.1 v).1, hπ' v, (hδ.2.1 v).2.2.2 b _ (as_tau_val _ _ _), cφ v,
      (hy v b).imp fun d hd => procyclic_eq_of_profinitePow_unit hd⟩
  have k1 : ∀ e : Fin k, ∃ s : π'.ker, ∀ (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)),
      (γ : E) ∈ St G (Sum.inl (e, true)) → (η : E) = (G.t e : E)⁻¹ * γ * G.t e →
      (Θ _ γ : E') = s * Θ _ η * (s : E')⁻¹ := fun e => by
    have hE : Edge G (⟨Sum.inl (e, true), rfl⟩ : FlagAtVertex G (G.vt e)).1 (⟨Sum.inl (e, false), rfl⟩ : FlagAtVertex G (G.vo e)).1
      (G.t e) := ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩
    refine (as_edge_ex δ.I hδ.1 e).elim fun t' hE' => ?_
    refine (kummer_cocycle_continuousOn_and_mul hK hS hp hH hG hε hC (⟨Sum.inl (e, true), rfl⟩ : FlagAtVertex G (G.vt e))).1.elim fun s1 p1 => ?_
    refine (kummer_cocycle_continuousOn_and_mul hK hS hp hH hG hε hC (⟨Sum.inl (e, false), rfl⟩ : FlagAtVertex G (G.vo e))).1.elim fun s2 p2 => ?_
    refine ((hT hp Γ E π g n α β x k G ε C h hH hG hε hC _ _ _ _ _ hE).2.2.2.2.2 s1 s2 p1 p2).1.elim fun θ0 hθ0 => ?_
    refine (exists_thickness_unit_mul u hθ0).elim fun θ hθ => ?_
    exact edge_agreement_of_thickness_class_up_to_conj hK hS hp hH hG hH' hG' hε hC hC' hE hE' (hLG _ _) (hLG _ _) (hδ.2.1 _).2.1 (hδ.2.1 _).2.1
      p1 p2 hθ fun θ' hθ' => hδ.2.2 _ _ _ _ _ (as_tau δ.I _ ⟨Sum.inl (e, true), rfl⟩)
        (as_tau δ.I _ ⟨Sum.inl (e, false), rfl⟩) t' s1 s2 θ θ' hE hE' (as_tau_val _ _ _) p1 p2 hθ hθ'
  choose s hs using k1
  have k2 := hX hS hLm hp Γ E π g n α β x E' π' g' α' β' x' k k' G G' δ.I Θ φ s u hH hH' hG hG' h1 h1' hδ.1
    (fun v => ⟨cΘ v, cφ v, hπ' v, hi v, fun b b' e => (Subtype.ext e : b' = as_tau δ.I v b) ▸ hy v b⟩) hs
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
  refine (hJ hS hLm hZ hp Γ E π g n α β x k G (Θ1.trans Ψ.symm) hH hG (hs1.comp hΘ1.1)
    (fun e => by rw [MulEquiv.trans_apply, hp1, hΘ1.2.1]) fun v => ?_).elim fun f hf =>
    ⟨⟨Ψ f, by rw [MonoidHom.mem_ker, k4.1.2.1]; exact f.2⟩, fun e => ?_⟩
  · refine (hI1 v).elim fun f1 a => a.elim fun T1 a => (galois_exists_conj_of_tower_isos_over (hC' _) (ho v) a.2.1).elim fun c hc1 => ?_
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

theorem nodalIsomTheoremFixedGraph_of_intermediate (hIs : NodalCurveGraphOfGroups.ExtensionIsoFromTowers p) (hLf : NodalCurveGraphOfGroups.CurveIsoLiftsToExtensions p) (hF : FunAuxiliaryStatement p) (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hT : EdgeThicknessClassStatement p)
    (hX : Ext_Cut p) (hJ : Inj_Cut p) (hLm : NodalCurveGraphOfGroups.Lim_Cut) (hZ : H0_Cut p) (hS : Stab_Cut p) : NodalIsomTheoremFixedGraph p :=
  fun hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hH hH' hG hN hG' hN' hε hC hC' h1 h1' =>
    ⟨existsUnique_induced_data_iso hIs hF hK hT hS hp hH hG hN hH' hG' hN' hε hC hC' h1 h1',
      exists_markedIso_inducing_unique_up_to_conj hLf hK hT hX hJ hLm hZ hS hp hH hG hH' hG' hε hC hC' h1 h1'⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
