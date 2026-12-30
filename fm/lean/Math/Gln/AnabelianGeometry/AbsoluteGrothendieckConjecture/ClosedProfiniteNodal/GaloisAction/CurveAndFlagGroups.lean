import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GaloisAction.ActionOnFlagGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.FlagNormalisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.ThicknessAgreement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.VertexIsomorphisms

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups)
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

theorem mem_cyc_iff_conjNormal_mem_cyc_of_unit_pow (hH : IsClosedSurfaceGroupExtension p π α β x) {e : E} {u : ProfiniteInt₂ˣ} {y y' d : π.ker}
    (H : PwA y' (u : ProfiniteInt₂) (d⁻¹ * MulAut.conjNormal e y * d)) (z : π.ker) :
    z ∈ Cyc y ↔ MulAut.conjNormal (((d⁻¹ : π.ker) : E) * e) z ∈ Cyc y' := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have h1 : Cyc (d⁻¹ * MulAut.conjNormal e y * d) = Cyc y' := procyclic_eq_of_profinitePow_unit (u := u) H
  rw [← h1]
  refine as_cyc_iff _ (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π _) ?_ z
  rw [map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂, inv_inv]

theorem natA_conjNormal_of_proj_eq {e e0 : E} (he : π e = π e0) {u : ProfiniteInt₂} {I : CuspidalGraphOfGroups.Iso G G}
    (H : PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e0) u I) : PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u I := by
  obtain ⟨c, rfl⟩ : ∃ c : π.ker, e = (c : E) * e0 :=
    ⟨⟨e * e0⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩, by simp⟩
  obtain ⟨f, h1, h2⟩ := H
  have e2 : ∀ a z : π.ker, (c * a)⁻¹ * (MulAut.conjNormal ((c : E) * e0) : MulAut π.ker) z * (c * a) =
      a⁻¹ * (MulAut.conjNormal e0 : MulAut π.ker) z * a := fun a z => by
    rw [map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂]
    group
  refine ⟨fun v => c * f v, fun v d => (h1 v d).trans (by rw [e2]), fun b => (h2 b).imp fun d hd => ⟨hd.1, ?_⟩⟩
  rw [mul_assoc c, e2]
  exact hd.2

theorem mem_cyc_iff_conj_mem_cyc_of_edge_relation (hH : IsClosedSurfaceGroupExtension p π α β x) {t y1 y2 : π.ker} (H : t * y2 * t⁻¹ * y1 = 1) (z : π.ker) :
    z ∈ Cyc y2 ↔ t * z * t⁻¹ ∈ Cyc y1 := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  rw [eq_inv_of_mul_eq_one_right H, MarkedGraphOfGroups.as_cyc_inv]
  refine ⟨conj_mem_cyc_conj_of_mem₂ t, fun hz => ?_⟩
  have := MarkedGraphOfGroups.inv_conj_mem_cyc_of_mem_cyc_conj₂ hz
  rwa [show t⁻¹ * (t * z * t⁻¹) * t = z by group] at this

theorem mem_cyc_iff_conjNormal_mem_cyc_across_edge (hH : IsClosedSurfaceGroupExtension p π α β x) {a : E} {t t' y1 y2 y1' y2' : π.ker} (H : t * y2 * t⁻¹ * y1 = 1)
    (H' : t' * y2' * t'⁻¹ * y1' = 1) (hc : ∀ d : π.ker, d ∈ Cyc y1 ↔ MulAut.conjNormal a d ∈ Cyc y1')
    (z : π.ker) : z ∈ Cyc y2 ↔ MulAut.conjNormal ((t' : E)⁻¹ * a * t) z ∈ Cyc y2' := by
  rw [mem_cyc_iff_conj_mem_cyc_of_edge_relation hH H, mem_cyc_iff_conj_mem_cyc_of_edge_relation hH H', hc]
  refine iff_of_eq (congrArg (fun u : π.ker => u ∈ Cyc y1') (Subtype.ext ?_))
  simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem ad_same (hH : IsClosedSurfaceGroupExtension p π α β x) {a a' : E} (hae : π a' = π a) {y y' : π.ker} (hy : ∀ f : π.ker, f⁻¹ * y' * f ∈ Cyc y' → f ∈ Cyc y')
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
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
