import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.GluingStabiliserIsomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.FlagNormalisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.VertexCurve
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
section

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {E' : Type} [Group E'] {π' : E' →* Γ}

theorem compatible_of_stabiliser_agreement (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    {Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v →* E'} {φ : ∀ v : Fin (G.r + 1), G.D v →* π'.ker} {s : Fin k → π'.ker}
    (hφ : ∀ (v : Fin (G.r + 1)) (d : G.D v), Θ v (inc G v d) = φ v d) (h : stabiliserMapsAgreeOnEdges G Θ s) : G.Cmp φ s := fun e => by
  have h1 : (G.y (Sum.inl (e, true)) : E) ∈ St G (Sum.inl (e, true)) ⊓ π.ker := by
    rw [((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2.1 _).2.2.2.1]
    exact ⟨_, CuspGroups₂.grp_self _, rfl⟩
  have h2 := h e (inc G _ (G.yD (Sum.inl (e, true)))) (inc G _ (G.yD (Sum.inl (e, false))))⁻¹ h1.1 (by
    change (G.y (Sum.inl (e, false)) : E)⁻¹ = (G.t e : E)⁻¹ * G.y (Sum.inl (e, true)) * G.t e
    rw [eq_inv_of_mul_eq_one_right (hG.1.2.1 e)]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group)
  have h3 : (φ _ (G.yD (Sum.inl (e, true))) : E') =
      s e * (φ _ (G.yD (Sum.inl (e, false))) : E')⁻¹ * (s e : E')⁻¹ := by
    rw [← hφ, ← hφ, ← map_inv]; exact h2
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one]
  rw [h3]; group

theorem gluing_datum_of_over (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    {Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v →* E'} {φ : ∀ v : Fin (G.r + 1), G.D v →* π'.ker}
    {s : Fin k → π'.ker} (hπ : ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v), π' (Θ v γ) = π γ)
    (hφ : ∀ (v : Fin (G.r + 1)) (d : G.D v), Θ v (inc G v d) = φ v d) (h : stabiliserMapsAgreeOnEdges G Θ s) {ψ : π.ker →* π'.ker}
    {q : Fin (G.r + 1) → π'.ker} (ho : G.Over φ s ψ q) :
    ex_Dat G (E1 G) (VertexStabiliser₂ G) (fun v => (MulAut.conj (q v : E')).toMonoidHom.comp (Θ v)) ψ := by
  obtain ⟨-, -, -, -, -, hK, hE, hF, hD⟩ := hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG
  refine ⟨hK, fun _ => inf_le_left, fun v => ex_dec (hE v).2.1, fun v a ha => (inc G v ⟨a, ha⟩).2,
    fun v γ => ?_, fun v a γ e => ?_, fun e z hz => ?_⟩
  · change π' (q v * Θ v γ * (q v : E')⁻¹) = _
    rw [map_mul, map_mul, map_inv, (q v).2, hπ, one_mul, inv_one, mul_one]
  · have h2 : (a : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := ⟨e ▸ γ.2, a.2⟩
    rw [(hE v).2.2] at h2
    obtain ⟨d, hd, e1⟩ := h2
    obtain rfl : d = a := Subtype.ext e1
    obtain rfl : γ = inc G v ⟨d, hd⟩ := Subtype.ext e
    change q v * Θ v _ * (q v : E')⁻¹ = _
    rw [hφ, ho.1 v ⟨d, hd⟩]; rfl
  · obtain ⟨f, γ, e0⟩ := ex_dec (hF (Sum.inl (e, true))).2.2.1 z hz
    have h2 := ((hD _ _ _ ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩).2 γ).1 γ.2
    refine ⟨f, ⟨γ, (hF _).2.1 γ.2⟩, ⟨_, (hF _).2.1 h2⟩, e0, rfl, ?_⟩
    have h3 := h e ⟨γ, (hF _).2.1 γ.2⟩ ⟨_, (hF _).2.1 h2⟩ γ.2 rfl
    change q (G.vt e) * Θ (G.vt e) _ * (q (G.vt e) : E')⁻¹ =
      ψ (G.t e) * (q (G.vo e) * Θ (G.vo e) _ * (q (G.vo e) : E')⁻¹) * (ψ (G.t e) : E')⁻¹
    rw [h3, ho.2 e]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group

end

theorem stabiliserIsomorphismsGlue_holds : StabiliserIsomorphismsGlue₃ p := by
  intro hS hLm hp Γ E _ _ _ _ _ _ π g n α β x E' _ _ _ _ _ _ π' g' α' β' x' k k' G G' I Θ φ s u hH hH' hG hG'
    hL hv he
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have := compactSpace_vertexStabiliser_nodal hS hp hH hG 0
  have := compactSpace_vertexGroup_nodal hH hG
  have := compactSpace_vertexGroup_nodal hH' hG'
  obtain ⟨hRg, -, -, -, -, hK, hE, -, -⟩ := hS hp Γ E' π' g' n α' β' x' k' G' (isClosedSurfaceGroupExtension_transfer hH') hG'
  have hP := hLm _ k n G hG.2.2.2.1
  let Θ0 : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v →* E' := fun v => (VertexStabiliser₂ G' (I.σ v)).subtype.comp (Θ v).toMonoidHom
  let φ0 : ∀ v : Fin (G.r + 1), G.D v →* π'.ker := fun v => (G'.D (I.σ v)).subtype.comp (φ v).toMonoidHom
  have h0 : ∀ (v : Fin (G.r + 1)) (d : G.D v), Θ0 v (inc G v d) = φ0 v d := fun v d =>
    congrArg Subtype.val ((hv v).2.2.2.1 d)
  have hc : G.Cmp φ0 s := compatible_of_stabiliser_agreement hS hp hH hG h0 he
  obtain ⟨⟨ψ, q⟩, ⟨hψ, -, ho⟩, -⟩ := hP π'.ker φ0 s
    (fun v => continuous_subtype_val.comp (hv v).2.1) hc
  have hD := gluing_datum_of_over hS hp hH hG (Θ := Θ0) (fun v => (hv v).2.2.1) h0 he ho
  choose w hw using fun b : GraphFlag k' n => exists_profinitePow (G'.yD b) (u : ProfiniteInt₂)
  have hw' : ∀ b : GraphFlag k' n, PwA (G'.y b) u (w b) := fun b => profinitePow_map (G'.D _).subtype continuous_subtype_val (hw b)
  let I1 : CuspidalGraphOfGroups.Iso G (graphWithGenerators G' w) := ⟨I.σ, I.τ, I.hvx, I.hfl⟩
  have hL1 : Legs I1 := hL
  have hy : ∀ b : GraphFlag k n, ∃ a : G'.D (I.σ (G.vx b)),
      (φ _ (G.yD b) : π'.ker) = a * w (I.τ b) * (a : π'.ker)⁻¹ := fun b => by
    obtain ⟨a, ha⟩ := (hv (G.vx b)).2.2.2.2 ⟨b, rfl⟩ ⟨I.τ b, I.hvx b⟩ rfl
    have h1 : (a : π'.ker) * φ _ (G.yD b) * (a : π'.ker)⁻¹ = w (I.τ b) :=
      profinitePow_unique (profinitePow_map (G'.D _).subtype continuous_subtype_val ha) (hw' _)
    exact ⟨a⁻¹, by rw [← h1, Subgroup.coe_inv]; group⟩
  have hR := relations_graphWithGenerators hw hG'.1.2.1
  obtain ⟨A, a1, a2⟩ := exists_vertex_maps_edge_elements_eq I1 hL1 (fun b => cyc_self_normalizing_of_cyc_eq (procyclic_eq_of_profinitePow_unit (hw' b)) fun f =>
    flagGroup_self_normalizing hRg (fun w => (hG'.1.1 w).1) hG'.1.2.1) hR (fun w => (hG'.1.1 w).1) φ s hy hc
  have hb := glued_hom_bijective I1 hL1 hP (presT_graphWithGenerators hw (hLm _ k' n G' hG'.2.2.2.1)) hG.1.2.1 hR φ
    (fun v => as_symm_cont (φ v) (hv v).2.1) A a1 ψ q hψ ho.1 fun e => by rw [← a2]; exact ho.2 e
  obtain ⟨Ψ, hΨ, c⟩ := exists_continuous_glued_hom hP hG.1.2.1 hψ
    ((continuous_const.mul (continuous_subtype_val.comp (hv 0).1)).mul continuous_const) hD
  have c1 : ∀ (f : π.ker) (z : E1 G), (z : E) = f → Ψ z = ψ f := fun f z e => by
    rw [c 0 f 1 z (e.trans (mul_one _).symm), map_one, mul_one]
  have c2 : ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v) (z : E1 G), (z : E) = γ → Ψ z = q v * Θ v γ * (q v : E')⁻¹ :=
    fun v γ z e => by
      rw [c v 1 γ z (e.trans (one_mul _).symm), map_one, Subgroup.coe_one, one_mul]; rfl
  have c3 : ∀ z : E1 G, π' (Ψ z) = π z := fun z => by
    obtain ⟨f, γ, e⟩ := hD.dec 0 z z.2
    exact ex_Y_pi hD ⟨f, γ, e, c 0 f γ z e⟩
  have c4 : ∀ z : E1 G, Ψ z ∈ E1 G' := fun z => by
    obtain ⟨f, γ, e⟩ := hD.dec 0 z z.2
    rw [c 0 f γ z e]
    exact mul_mem (hK (ψ f).2) (mul_mem (mul_mem (hK (q 0).2) (Θ 0 γ).2.1) (inv_mem (hK (q 0).2)))
  have hB := ex_five hD.ker (Ψ.codRestrict (E1 G') c4) (fun y => by
    obtain ⟨f, γ, e⟩ := ex_dec (hE (I.σ 0)).2.1 y y.2
    obtain ⟨η, rfl⟩ := (Θ 0).surjective γ
    exact ⟨⟨η, η.2.1⟩, by rw [e, map_mul, f.2, one_mul]; exact ((hv 0).2.2.1 η).symm⟩) c3 c1 hb
  exact ⟨MulEquiv.ofBijective _ hB, q, hΨ.subtype_mk c4, c3, c2⟩

theorem stabiliser_isomorphisms_extend : Ext_Cut p := by
  intro hS hLm hp Γ E _ _ _ _ _ _ π g n α β x E' _ _ _ _ _ _ π' g' α' β' x' k k' G G' I Θ φ s u hH hH' hG hG'
    h1 h1' hL hv he
  obtain ⟨Ψ, q, c0, c1, c3⟩ := stabiliserIsomorphismsGlue_holds hS hLm hp Γ E π g n α β x E' π' g' α' β' x' k k' G G' I Θ φ s u
    hH hH' hG hG' hL hv he
  have m : ∀ z : E, z ∈ E1 G := fun z => h1 ▸ Subgroup.mem_top z
  have hc : Continuous fun z : E => (Ψ ⟨z, m z⟩ : E') :=
    continuous_subtype_val.comp (c0.comp (continuous_id.subtype_mk m))
  exact ⟨((Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr h1.symm)).trans Ψ).trans
    ((MulEquiv.subgroupCongr h1').trans Subgroup.topEquiv), q,
    ⟨hc, fun z => c1 ⟨z, m z⟩,
      fun j => absurd (j.2.trans_eq hH.2.2.2.1) (Nat.not_lt_zero _)⟩, fun v γ => c3 v γ ⟨γ, m _⟩ rfl⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
