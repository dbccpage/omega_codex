import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GaloisAction.SemilinearTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.ThicknessAlongEdge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.VertexIsomorphisms

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (towerIsoInducesGroupIsos as_lt tower_semilinear_of_semilinear_of_over as_cyc_iff as_tau as_res as_res_val as_flip ac_Mu conjNormal_coe_ker_apply₂ ac_inc ac_D_mul ac_pi_mul ac_mu_mv ac_NE cj_trans_of_conj ac_g_eq)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}

section
omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem ad_mu_mul (hC : IsCurveStabilizerProfinite C ε h) {a : E} {v w : Fin (G.r + 1)} {A : (C v).M ≃+* (C w).M} (H : ac_Mu C a v w A)
    {c : π.ker} (hc : c ∈ G.D w) : ac_Mu C ((c : E) * a) v w A := by
  refine H.2.2.elim fun T hT => ⟨ac_D_mul H.1 hc, by rw [ac_pi_mul]; exact H.2.1,
    T.trans ((C w).Φ (inc G w ⟨c, hc⟩)), ad_g_over (hC w) _ hT.1, fun γ γ' e => cj_trans_of_conj _ (hT.2 γ _ ?_)⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ac_inc, e]
  group

theorem ad_mv_mul (hC : IsCurveStabilizerProfinite C ε h) {a : E} {v w : Fin (G.r + 1)} {A : (C v).M ≃+* (C w).M} (H : CarriesVertexGroupInducing C a v w A)
    {c : π.ker} (hc : c ∈ G.D w) : CarriesVertexGroupInducing C ((c : E) * a) v w A := by
  refine H.2.elim fun T hT => ⟨ac_D_mul H.1 hc, T.trans ((C w).Φ (inc G w ⟨c, hc⟩)), ?_,
    ad_g_over (hC w) _ hT.2.1, fun d d' e => cj_trans_of_conj _ ?_⟩
  · exact ad_g_semi (hC w) _ (congrArg Subtype.val (ac_pi_mul c a)) hT.1
  · have e1 : (inc G w ⟨c, hc⟩)⁻¹ * inc G w d' * inc G w ⟨c, hc⟩ = inc G w ((⟨c, hc⟩ : G.D w)⁻¹ * d' * ⟨c, hc⟩) := by
      rw [MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_inv]
    rw [e1]
    refine hT.2.2 d _ ?_
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [e]
    group

theorem vertex_eq_of_same_image (hR : IsRigidProfiniteGraph G) {a e : E} (hae : π e = π a) {v w w' : Fin (G.r + 1)}
    (h1 : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal a d ∈ G.D w)
    (h2 : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w') :
    w' = w ∧ ∃ c ∈ G.D w, a = (c : E) * e := by
  obtain ⟨c, hc⟩ : ∃ c : π.ker, a = (c : E) * e :=
    ⟨⟨a * e⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hae, mul_inv_cancel]⟩, by simp⟩
  have H := hR.1 w' w c⁻¹ fun d hd => by
    obtain ⟨d, rfl⟩ := (MulAut.conjNormal e : MulAut π.ker).surjective d
    have := (h1 d).1 ((h2 d).2 hd)
    rwa [hc, map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂, ← inv_inv c, inv_inv c⁻¹] at this
  exact ⟨H.1, c, by simpa using inv_mem H.2, hc⟩

theorem ad_nat {e e0 : E} (he : π e = π e0) {I : CuspidalGraphOfGroups.Iso G G}
    (H : PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e0) (chF π e0) I) : PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) (chF π e) I := by
  obtain ⟨c, rfl⟩ : ∃ c : π.ker, e = (c : E) * e0 :=
    ⟨⟨e * e0⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩, by simp⟩
  obtain ⟨f, h1, h2⟩ := H
  have e1 : chF π ((c : E) * e0) = chF π e0 := by unfold chF; rw [he]
  have e2 : ∀ a z : π.ker, (c * a)⁻¹ * (MulAut.conjNormal ((c : E) * e0) : MulAut π.ker) z * (c * a) =
      a⁻¹ * (MulAut.conjNormal e0 : MulAut π.ker) z * a := fun a z => by
    rw [map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂]
    group
  refine ⟨fun v => c * f v, fun v d => (h1 v d).trans (by rw [e2]), fun b => (h2 b).imp fun d hd => ⟨hd.1, ?_⟩⟩
  rw [e1, mul_assoc c, e2]
  exact hd.2

end

theorem mem_cyc_iff_conjNormal_mem_of_pow (hH : MarkedSurfaceExtensionHypotheses p π α β x) {e : E} {y y' d : π.ker}
    (H : PwA y' (chF π e) (d⁻¹ * MulAut.conjNormal e y * d)) (z : π.ker) :
    z ∈ Cyc y ↔ MulAut.conjNormal (((d⁻¹ : π.ker) : E) * e) z ∈ Cyc y' := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have h1 : Cyc (d⁻¹ * MulAut.conjNormal e y * d) = Cyc y' := procyclic_eq_of_profinitePow_unit (u := profiniteCyclotomicUnit (π e : padicAbsGaloisGroup p)) H
  rw [← h1]
  refine as_cyc_iff _ (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π _) ?_ z
  rw [map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂, inv_inv]

theorem mem_cyc_iff_conj_mem_of_edge_relation (hH : MarkedSurfaceExtensionHypotheses p π α β x) {t y1 y2 : π.ker} (H : t * y2 * t⁻¹ * y1 = 1) (z : π.ker) :
    z ∈ Cyc y2 ↔ t * z * t⁻¹ ∈ Cyc y1 := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  rw [eq_inv_of_mul_eq_one_right H, MarkedGraphOfGroups.as_cyc_inv]
  refine ⟨conj_mem_cyc_conj_of_mem₂ t, fun hz => ?_⟩
  have := MarkedGraphOfGroups.inv_conj_mem_cyc_of_mem_cyc_conj₂ hz
  rwa [show t⁻¹ * (t * z * t⁻¹) * t = z by group] at this

theorem mem_cyc_iff_conjNormal_opposite_flag (hH : MarkedSurfaceExtensionHypotheses p π α β x) {a : E} {t t' y1 y2 y1' y2' : π.ker} (H : t * y2 * t⁻¹ * y1 = 1)
    (H' : t' * y2' * t'⁻¹ * y1' = 1) (hc : ∀ d : π.ker, d ∈ Cyc y1 ↔ MulAut.conjNormal a d ∈ Cyc y1')
    (z : π.ker) : z ∈ Cyc y2 ↔ MulAut.conjNormal ((t' : E)⁻¹ * a * t) z ∈ Cyc y2' := by
  rw [mem_cyc_iff_conj_mem_of_edge_relation hH H, mem_cyc_iff_conj_mem_of_edge_relation hH H', hc]
  refine iff_of_eq (congrArg (fun u : π.ker => u ∈ Cyc y1') (Subtype.ext ?_))
  simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem ad_same (hH : MarkedSurfaceExtensionHypotheses p π α β x) {a a' : E} (hae : π a' = π a) {y y' : π.ker} (hy : ∀ f : π.ker, f⁻¹ * y' * f ∈ Cyc y' → f ∈ Cyc y')
    (h1 : ∀ d : π.ker, d ∈ Cyc y ↔ MulAut.conjNormal a d ∈ Cyc y')
    (h2 : ∀ d : π.ker, d ∈ Cyc y ↔ MulAut.conjNormal a' d ∈ Cyc y') : ∃ c ∈ Cyc y', a' = (c : E) * a := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨c, hc⟩ : ∃ c : π.ker, a' = (c : E) * a :=
    ⟨⟨a' * a⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hae, mul_inv_cancel]⟩, by simp⟩
  refine ⟨c, inv_mem_iff.1 (hy c⁻¹ ?_), hc⟩
  rw [inv_inv]
  obtain ⟨d, rfl⟩ := (MulAut.conjNormal a : MulAut π.ker).surjective y'
  have := (h2 d).1 ((h1 d).2 (grp_self _))
  rwa [hc, map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂] at this

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
