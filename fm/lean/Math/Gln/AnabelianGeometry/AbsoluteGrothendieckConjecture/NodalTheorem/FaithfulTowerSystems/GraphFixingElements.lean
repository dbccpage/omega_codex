import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.FlagAction

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.FaithfulTowerSystems
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] {π : E →* Γ} [CompactSpace π.ker] {k n : ℕ} {G : CuspidalGraphOfGroups π.ker k n}

theorem mem_procyclic_conjNormal_iff_eq (a : E) (y y' : π.ker) :
    (∀ d : π.ker, d ∈ Cyc y ↔ MulAut.conjNormal a d ∈ Cyc y') ↔ Cyc (MulAut.conjNormal a y) = Cyc y' := by
  have h0 := CuspGroups₂.grp_cyc_map ((MulAut.conjNormal a : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π a) y
  simp only [MonoidHom.coe_coe] at h0
  rw [h0]
  constructor
  · intro h
    ext d
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (h a).1 ha
    · intro hd
      exact ⟨(MulAut.conjNormal a).symm d, (h _).2 (by simpa using hd), by simp⟩
  · intro h d
    rw [← h]
    exact ⟨fun hd => ⟨d, hd, rfl⟩, fun ⟨c, hc, e1⟩ => by rwa [← (MulAut.conjNormal a).injective e1]⟩

omit [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [CompactSpace π.ker] in
theorem cn_key (e : E) (f w : π.ker) :
    MulAut.conjNormal ((f : E)⁻¹ * e) w = f⁻¹ * MulAut.conjNormal e w * f := by
  refine Subtype.ext ?_
  show ((f : E)⁻¹ * e) * w * ((f : E)⁻¹ * e)⁻¹ = (f : E)⁻¹ * (e * w * e⁻¹) * f
  group

theorem exists_flag_image_of_permutes (h : Perm π G.vx G.D (fun b : GraphFlag k n => Cyc (G.y b))) (e : E) (b : GraphFlag k n) :
    ∃ b' : GraphFlag k n, MarkedGraphOfGroups.as_C G e b b' := by
  obtain ⟨b', f, h1, h2⟩ := h e b
  refine ⟨b', (f : E)⁻¹ * e, ?_, fun d => ?_, (mem_procyclic_conjNormal_iff_eq _ _ _).1 fun d => ?_⟩
  · rw [map_mul, map_inv, f.2, inv_one, one_mul]
  · rw [cn_key]; exact h1 d
  · rw [cn_key]; exact h2 d

omit [T2Space E] [CompactSpace π.ker] in
theorem mem_vertexGroup_of_mem_normalizer (hR : NoInclusionsBetweenVertexGroups G.D) (v : Fin (G.r + 1)) (f : π.ker) (hf : (f : E) ∈ ExtensionNormaliser π (G.D v)) : f ∈ G.D v :=
  inv_mem_iff.1 (hR v v f⁻¹ fun d hd => by
    rw [inv_inv]; exact ((MarkedGraphOfGroups.as_NE _ _).1 hf d).1 hd).2
end

variable (p)

theorem graphFixingElements_statement : E1_Cut p := by
  intro Γ E _ _ _ _ _ _ π k n G hπ hcl hR hP
  have hker : IsClosed (π.ker : Set E) := isClosed_singleton.preimage hπ
  haveI : CompactSpace π.ker := isCompact_iff_compactSpace.1 hker.isCompact
  choose T hT using exists_flag_image_of_permutes hP
  have ho := MarkedGraphOfGroups.as_E1_open hπ (fun v => (hcl v).1) T hT
  refine ⟨ho, MarkedGraphOfGroups.as_E1_normal T hT, fun v => ⟨?_, ?_, ?_⟩, fun b e he => ?_⟩
  · exact (Subgroup.isClosed_of_isOpen _ ho).inter (MarkedGraphOfGroups.as_NE_closed _ (hcl v).1)
  · refine le_antisymm (Subgroup.map_mono inf_le_left) ?_
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨b, rfl⟩ := G.ev v ⟨0, (hcl v).2⟩
    obtain ⟨a, ha, h⟩ := (MarkedGraphOfGroups.as_E1 e).1 he b
    exact ⟨a, ⟨MarkedGraphOfGroups.as_E1_sat ha he, ((MarkedGraphOfGroups.as_C0_self a b).1 h).1⟩, ha⟩
  · refine le_antisymm ?_ ?_
    · rintro e ⟨he, hk⟩
      exact ⟨⟨e, hk⟩, mem_vertexGroup_of_mem_normalizer hR v ⟨e, hk⟩ he.2, rfl⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact ⟨(inc G v ⟨d, hd⟩).2, d.2⟩
  · obtain ⟨a, ha, h⟩ := (MarkedGraphOfGroups.as_E1 e).1 he.1 b
    have hk : e * a⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, ha, mul_inv_cancel]
    refine ⟨⟨e * a⁻¹, hk⟩, mem_vertexGroup_of_mem_normalizer hR _ _ (mul_mem he.2 (inv_mem ((MarkedGraphOfGroups.as_C0_self a b).1 h).1)), fun d => ?_⟩
    rw [← cn_key, show (((⟨e * a⁻¹, hk⟩ : π.ker) : E))⁻¹ * e = a by simp]
    exact (mem_procyclic_conjNormal_iff_eq a _ _).2 h.2 d

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.FaithfulTowerSystems
