import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.SemilinearIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Towers.MarkedVertexGroup

namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Tw (level_eq_conj_of_mem_levelVertexStabiliser vertex_eq_conj_of_mem_levelVertexStabiliser)
end AbsoluteGrothendieck.ClosedGroupLevels.Tw
namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw.IsMarkedVertexGroup
end AbsoluteGrothendieck.ClosedGroupLevels.Tw.IsMarkedVertexGroup

namespace AbsoluteGrothendieck.ClosedGroupLevels.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {n : ℕ}
  {x : Fin n → π.ker}
variable {N V : Subgroup π.ker} {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {q : V →* D} {g1 n1 : ℕ} {y : Fin n1 → D}
  {X : Fin n1 → Subgroup π.ker} {EU : Subgroup E} {KK : Type} [Field KK] [Algebra (Qb p) KK]
variable {N2 V2 : Subgroup π.ker} {D2 : Type} [Group D2] [TopologicalSpace D2] [IsTopologicalGroup D2] [CompactSpace D2] [T2Space D2]
  [TotallyDisconnectedSpace D2] {q2 : V2 →* D2} {g2 n2 : ℕ} {y2 : Fin n2 → D2}
  {X2 : Fin n2 → Subgroup π.ker} {EU2 : Subgroup E} {KK2 : Type} [Field KK2] [Algebra (Qb p) KK2]
variable {af : D →* RingAut KK} {S : Subgroup E} {Φ : S →* RingAut KK} {af2 : D2 →* RingAut KK2} {S2 : Subgroup E}
  {Φ2 : S2 →* RingAut KK2}

theorem IsMarkedVertexGroup.mem_vertex_of_mem_normalizer (H : IsMarkedVertexGroup x N V q g1 y X EU) {f : π.ker} (h1 : (f : E) ∈ EU) (h2 : (f : E) ∈ MarkedGraphOfGroups.ExtensionNormaliser π V) : f ∈ V :=
  H.nV ▸ ⟨(H.em f).1 h1, (coe_NE π).1 h2⟩
theorem IsMarkedVertexGroup.marked_vertex_le_level (H : IsMarkedVertexGroup x N V q g1 y X EU) : V ≤ N := H.nV ▸ inf_le_left
theorem IsMarkedVertexGroup.vS (H : IsMarkedVertexGroup x N V q g1 y X EU) (u : V) : ((u : π.ker) : E) ∈ EU ⊓ Sv π N V :=
  ⟨(H.em _).2 (H.marked_vertex_le_level u.2), H.en ((H.em _).2 (H.marked_vertex_le_level u.2)), (coe_NE π).2 (Subgroup.le_normalizer u.2)⟩

theorem tw_side (H : IsMarkedVertexGroup x N V q g1 y X EU) (hS : tw_Sd N V q EU af S Φ) :
    ProfiniteSurfaceGroupLocal.IsArithmeticSemilinearAction p af (ProfiniteSurfaceGroupLocal.FieldAction₂.subgroupGaloisProjection p π S) Φ ∧ ∃ κ : S →* MulAut D,
      (∀ (d : S) (u : V), κ d (q u) = q (vertexConjHom (vertex_eq_conj_of_mem_levelVertexStabiliser (hS.le d.2).2) u)) ∧
      ∀ (d : S) (f : D), Φ d * af f * (Φ d)⁻¹ = af (κ d f) := by
  refine ⟨⟨(continuous_subtype_val.comp H.pc).comp continuous_subtype_val, ?_, hS.semi, hS.st, fun f => ?_,
    fun d hd => ?_⟩, ?_⟩
  · rw [ProfiniteSurfaceGroupLocal.FieldAction₂.subgroupGaloisProjection, ← MonoidHom.map_range, Subgroup.range_subtype]; exact hS.op
  · obtain ⟨u, rfl, hu⟩ := hS.sj f
    exact ⟨⟨_, hu⟩, congrArg Subtype.val (show π _ = 1 from (u : π.ker).2), hS.eq u _ rfl⟩
  · exact ⟨_, hS.eq ⟨⟨d, Subtype.ext hd⟩, H.mem_vertex_of_mem_normalizer (hS.le d.2).1 (hS.le d.2).2.2⟩ d rfl⟩
  choose κ _ hκ using fun d : S => tw_phi H H (level_eq_conj_of_mem_levelVertexStabiliser (hS.le d.2).2) (vertex_eq_conj_of_mem_levelVertexStabiliser (hS.le d.2).2)
  have hm : ∀ d d' : S, κ (d * d') = κ d * κ d' := fun d d' => MulEquiv.ext fun w => by
    obtain ⟨u, rfl⟩ := H.qs w
    rw [MulAut.mul_apply, hκ, hκ, hκ]
    exact congrArg q (Subtype.ext (Subtype.ext (by simp [vertexConjHom, mul_assoc])))
  have hc : ∀ (d : S) (f : D), Φ d * af f * (Φ d)⁻¹ = af (κ d f) := fun d f => by
    obtain ⟨u, h1, hu⟩ := hS.sj f
    have h2 := hS.eq u ⟨_, hu⟩ rfl
    have h3 := hS.eq (vertexConjHom (vertex_eq_conj_of_mem_levelVertexStabiliser (hS.le d.2).2) u) (d * ⟨_, hu⟩ * d⁻¹) rfl
    rw [← h1, hκ, ← h2, ← h3, map_mul Φ, map_mul Φ, map_inv Φ]
  exact ⟨MonoidHom.mk' κ hm, hκ, hc⟩

theorem tw_keep (H : IsMarkedVertexGroup x N V q g1 y X EU) (H2 : IsMarkedVertexGroup x N2 V2 q2 g2 y2 X2 EU2) {e : E} (hN : N2 = cE π e N)
    (hV : V2 = cE π e V) {φ : D ≃* D2} (hφ : ∀ u : V, φ (q u) = q2 (vertexConjHom hV u)) : ProPCurveIsomorphisms.PreservesCuspClasses y y2 φ := by
  have key : ∀ (c : Fin n1) (c2 : Fin n2) (a : V2), cE π e (X c) = cj (a : π.ker) (X2 c2) →
      ∀ w : D, w ∈ Cyc (y c) ↔ φ w ∈ Cyc (q2 a * y2 c2 * (q2 a)⁻¹) := fun c c2 a h w => by
    obtain ⟨u, rfl⟩ := H.qs w
    rw [hφ, CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, ← map_inv, ← map_mul, ← map_mul, ← (H2.fl c2).2.2, ← (H.fl c).2.2,
      ← conjNormal_mem_cE_iff π e, h, mem_cj_iff]
    rfl
  refine ⟨fun c => ?_, fun c2 => ?_⟩
  · obtain ⟨c2, ⟨a, ha, h⟩, -⟩ := H2.ls _ (hN ▸ H.tr e _ (H.fl c).1) (hV ▸ (cE_le_cE_iff π).2 (H.fl c).2.1)
    exact ⟨c2, _, key c c2 ⟨a, ha⟩ h⟩
  · have h1 := H2.tr e⁻¹ _ (H2.fl c2).1
    rw [hN, cE_inv_cE] at h1
    obtain ⟨c, ⟨a, ha, h⟩, -⟩ := H.ls _ h1 (by
      rw [← cE_le_cE_iff π (e := e), cE_cE_inv, ← hV]; exact (H2.fl c2).2.1)
    refine ⟨c, _, key c c2 (vertexConjHom hV ⟨a, ha⟩)⁻¹ ?_⟩
    rw [← cE_cE_inv π e (X2 c2), h, cE_cj_eq_cj_conjNormal]
    exact (cj_inv_cj₂ _ _).symm

theorem tw_T (hT : towerTransportTwoGroups p) (hp : p ≠ 2) (H : IsMarkedVertexGroup x N V q g1 y X EU) (H2 : IsMarkedVertexGroup x N2 V2 q2 g2 y2 X2 EU2)
    (hG : ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1) (hG2 : ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af2 ⊥ y2 g2) (hS : tw_Sd N V q EU af S Φ)
    (hS2 : tw_Sd N2 V2 q2 EU2 af2 S2 Φ2) {e : E} (hN : N2 = cE π e N) (hV : V2 = cE π e V) :
    ∃! θ : KK ≃+* KK2, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) θ ∧
      ∀ (u : V) (z : KK), θ (af (q u) z) = af2 (q2 (vertexConjHom hV u)) (θ z) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.cl.isCompact
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 hS2.cl.isCompact
  obtain ⟨φ, hφc, hφ⟩ := tw_phi H H2 hN hV
  obtain ⟨hA, κ, k1, k2⟩ := tw_side H hS
  obtain ⟨hA2, κ2, l1, l2⟩ := tw_side H2 hS2
  obtain ⟨α, β, hM⟩ := H.mr
  obtain ⟨α2, β2, hM2⟩ := H2.mr
  have hB : IsOpen ((EU2.comap (MulAut.conj e).toMonoidHom : Subgroup E) : Set E) :=
    H2.eo.preimage (IsTopologicalGroup.continuous_conj e)
  have T := hT hp (π e : padicAbsGaloisGroup p) φ H.pro hM hG hA k2 H2.pro hM2 hG2 hA2 l2 hφc (tw_keep H H2 hN hV hφ) (by
    refine ⟨_ ⊓ (S2.map (Γ.subtype.comp π)).comap (MulAut.conj (π e : padicAbsGaloisGroup p)).toMonoidHom,
      (tw_open H.pc hS.cl hB hS.op).inter (hS2.op.preimage (IsTopologicalGroup.continuous_conj _)), ?_⟩
    rintro d ⟨⟨a, ha, h⟩, d2, hd2, h2⟩
    have h1 : (d : E) * a⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      exact Subtype.ext h.symm
    have h3 := hS.le (S.mul_mem d.2 (S.inv_mem ha.2))
    have h4 : ((vertexConjHom hV ⟨⟨_, h1⟩, H.mem_vertex_of_mem_normalizer h3.1 h3.2.2⟩ : π.ker) : E) ∈ EU2 := (H2.vS _).1
    have h5 : e * d * e⁻¹ ∈ EU2 := by
      have h6 := EU2.mul_mem h4 ha.1
      simpa [vertexConjHom, mul_assoc] using h6
    have h7 : e * d * e⁻¹ * d2⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      exact Subtype.ext (by simpa [ProfiniteSurfaceGroupLocal.FieldAction₂.subgroupGaloisProjection] using h2.symm)
    have h8 : e * d * e⁻¹ ∈ MarkedGraphOfGroups.ExtensionNormaliser π V2 := by
      rw [mem_extNormaliser_iff_conj_eq, hV, cE_mul_left, cE_mul_left, cE_inv_cE, ← vertex_eq_conj_of_mem_levelVertexStabiliser (hS.le d.2).2]
    have h9 : (⟨_, h7⟩ : π.ker) ∈ V2 := H2.mem_vertex_of_mem_normalizer (EU2.mul_mem h5 (EU2.inv_mem (hS2.le hd2).1))
      ((MarkedGraphOfGroups.ExtensionNormaliser π V2).mul_mem h8 ((MarkedGraphOfGroups.ExtensionNormaliser π V2).inv_mem (hS2.le hd2).2.2))
    refine ⟨⟨d2, hd2⟩, q2 ⟨_, h9⟩, h2, fun f => ?_⟩
    obtain ⟨u, rfl⟩ := H.qs f
    rw [k1, hφ, hφ, l1, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg q2 (Subtype.ext (Subtype.ext (by simp [vertexConjHom, mul_assoc]))))
  refine (existsUnique_congr fun θ => and_congr_right fun _ => ?_).1 T
  rw [H.qs.forall]
  simp only [hφ]

end
end AbsoluteGrothendieck.ClosedGroupLevels.Tw
