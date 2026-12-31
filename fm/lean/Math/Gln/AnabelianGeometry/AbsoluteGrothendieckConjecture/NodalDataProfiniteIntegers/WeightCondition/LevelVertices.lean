import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.CurveGroupLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.ProPWeightCondition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.EdgelessCase.ExtensionTransport

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
open AbsoluteGrothendieck.ProfiniteNodalTheorem (prV yG)
variable {p : ℕ} [Fact p.Prime] {Γ Γ1 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E]
  {E2 : Type} [Group E2] [TopologicalSpace E2] [IsTopologicalGroup E2] [CompactSpace E2] [T2Space E2]
  [TotallyDisconnectedSpace E2] {π : E →* Γ} {k n : ℕ} {G : CuspidalGraphOfGroups π.ker k n}

theorem exists_level_vertex_subgroup (hp : p ≠ 2) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π) (hs : Function.Surjective π)
    (v : Fin (G.r + 1)) (h1 : IsOpen (E1 G : Set E)) (h2 : IsClosed (VertexStabiliser₂ G v : Set E))
    (h3 : (VertexStabiliser₂ G v).map π = (E1 G).map π) (h4 : ∀ d : π.ker, (d : E) ∈ VertexStabiliser₂ G v ↔ d ∈ G.D v)
    (h5 : IsClosed (G.D v : Set π.ker)) (h6 : 1 ≤ G.nv v) (h7 : 3 ≤ 2 * G.gv v + G.nv v)
    (h8 : IsQuotE p (inc G v) (prV G v) (yG G v) (G.gv v) True) {N : Subgroup π.ker} (hN : IsOpenNormalInExtension p π N)
    {EU : Subgroup E} {π1 : E2 →* Γ1} {Q : EU →* E2} {q : N →* π1.ker} (hQ : Quo p π N EU π1 Q q) (f : π.ker)
    (hE : ∀ e ∈ EU, ∃ u ∈ N, ∃ γ ∈ cj (f : E) (VertexStabiliser₂ G v), e = (u : E) * γ) (D : Subgroup N)
    (hD : ∀ d : N, d ∈ D ↔ f⁻¹ * d * f ∈ G.D v) (hO : ∀ u ∈ D, q u = 1 ↔ CurveGroupIsomorphisms.InO p D u) (D1 : Subgroup π1.ker)
    (hD1 : D1 = D.map q) : ∃ B : Subgroup E2, IsClosed (B : Set E2) ∧ isFreeProPExtensionWithWeights (π1.comp B.subtype) ∧
      (∀ e : EU, (e : E) ∈ cj (f : E) (VertexStabiliser₂ G v) → Q e ∈ B) ∧ ∃ hc : ∀ d : π1.ker, (d : E2) ∈ B ↔ d ∈ D1,
      ∀ c : D1, HasFiniteConjClassOrbit (π1.comp B.subtype) (vertexToRestrictedKer hc c) → MaxCyc (vertexToRestrictedKer hc c) → ∃ (b : GraphFlag k n) (t : π.ker) (u : N),
        G.vx b = v ∧ t ∈ G.D v ∧ (f * t)⁻¹ * u * (f * t) ∈ Cyc (G.y b) ∧ q u = c := by
  subst hD1
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have : CompactSpace (VertexStabiliser₂ G v) := isCompact_iff_compactSpace.1 h2.isCompact
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 h5.isCompact
  have a1 : Continuous (prV G v) := (continuous_subtype_val.comp (hπ.comp continuous_subtype_val)).subtype_mk _
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p a1
  let κ0 : G.D v →* (prV G v).ker := (inc G v).codRestrict _ fun d => Subtype.ext (by
    change ((π (d : π.ker) : Γ) : padicAbsGaloisGroup p) = 1
    rw [show π (d : π.ker) = 1 from (d : π.ker).2]; rfl)
  have a2 : Continuous κ0 := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have a3 : Function.Bijective κ0 :=
    ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun c : (prV G v).ker => ((c : VertexStabiliser₂ G v) : E)) h)), fun z =>
      ⟨⟨⟨((z : VertexStabiliser₂ G v) : E), Subtype.ext (congrArg (fun c : (prj π (VertexStabiliser₂ G v)).range => (c : padicAbsGaloisGroup p)) z.2)⟩,
        (h4 _).1 (z : VertexStabiliser₂ G v).2⟩, rfl⟩⟩
  let κ := MulEquiv.ofBijective _ a3
  have a4 : IsOpen ((prj π (VertexStabiliser₂ G v)).range : Set (padicAbsGaloisGroup p)) := by
    have := hΓ.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_map_of_continuous_surjective π hπ hs h1)
    rw [← h3] at this
    convert this using 1
    ext σ
    exact ⟨by rintro ⟨e, rfl⟩; exact ⟨_, ⟨e, e.2, rfl⟩, rfl⟩, by rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; exact ⟨⟨e, he⟩, rfl⟩⟩
  have a5 : weightConditionNodesInCusps (prV G v) fun i => κ (yG G v i) := weightConditionNodesInCusps_of_curve_quotient hp _ _ a4 a1 (MonoidHom.rangeRestrict_surjective _) h6 h7
    (ProfiniteNodalTheorem.EdgelessGraphOfGroups.auxiliary_structure_property (ι := inc G v) (pr := prV G v) (pr' := prV G v) (ι' := (prV G v).ker.subtype) (x := yG G v) le_rfl κ0 a2 a3 (MonoidHom.id _) continuous_id Function.bijective_id (fun _ => rfl) (fun _ => rfl)
      (Equiv.refl _) (fun _ => IsConj.refl _) h8)
  let j : VertexStabiliser₂ G v →* E := (MulAut.conj (f : E)).toMonoidHom.comp (VertexStabiliser₂ G v).subtype
  have hj : j.range = cj (f : E) (VertexStabiliser₂ G v) := by rw [MonoidHom.range_comp, Subgroup.range_subtype]; rfl
  obtain ⟨B, U, EU', Q', q', r, b1, b2, b3, b4, b5, b6⟩ := exists_level_of_subgroup hπ hN hQ a1 j
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    ((MulAut.conj (f : E)).injective.comp Subtype.val_injective) (fun e => by
      show ((π (f * e * (f : E)⁻¹) : Γ) : padicAbsGaloisGroup p) = π e
      rw [map_mul, map_mul, map_inv, show π f = 1 from f.2, one_mul, inv_one, mul_one]) (hj ▸ hE) D
    (fun d => by rw [hj, mem_cj_iff, hD, ← h4]; rfl) hO
  have : CompactSpace B := isCompact_iff_compactSpace.1 b1.isCompact
  obtain ⟨c1, c2⟩ := level_freeProP_and_nodes_from_cusps a1 a5 b2 b3
  refine ⟨B, b1, c1, fun e he => (b5 _).2 ⟨e, hj ▸ he, rfl⟩, b6, fun c e1 e2 => ?_⟩
  obtain ⟨i, t, u, e3, e4⟩ := c2 _ e2 e1
  obtain ⟨t, rfl⟩ := κ.surjective t
  obtain ⟨u0, hu⟩ := κ.surjective u
  rw [← hu, mem_cyc_conj_iff_conj_mem_cyc, ← map_inv, ← map_mul, ← map_mul, mulEquiv_mem_procyclic_iff κ a2] at e3
  refine ⟨(G.ev v i).1, t, r u, (G.ev v i).2, t.2, ?_, Subtype.ext ((b4 u).2.symm.trans
    (congrArg (fun c : (π1.comp B.subtype).ker => ((c : B) : E2)) e4))⟩
  have e5 : (f * t)⁻¹ * r u * (f * t) = (G.D v).subtype (t⁻¹ * u0 * t) := Subtype.ext (by
    show ((f : E) * (t : π.ker))⁻¹ * (r u : π.ker) * (f * (t : π.ker)) = ((t : π.ker) : E)⁻¹ * (u0 : π.ker) * (t : π.ker)
    rw [(b4 u).1, ← hu, show j (κ u0) = (f : E) * (u0 : π.ker) * (f : E)⁻¹ from rfl]
    group)
  rw [e5, show G.y (G.ev v i).1 = (G.D v).subtype (yG G v i) from rfl, ← procyclic_map_of_continuous _ continuous_subtype_val]
  exact ⟨_, e3, rfl⟩

theorem quotient_mem_normalizer_cyc (hπ : Continuous π) {N : Subgroup π.ker} (hN : IsOpenNormalInExtension p π N) {EU : Subgroup E} {π1 : E2 →* Γ1}
    {Q : EU →* E2} {q : N →* π1.ker} (hQ : Quo p π N EU π1 Q q)
    (hcj : ∀ (e : EU) (w w' : N), (w' : π.ker) = MulAut.conjNormal (e : E) (w : π.ker) →
      q w' = MulAut.conjNormal (Q e) (q w)) {f y : π.ker} {Y : N}
    (hY : ∀ u : N, u ∈ Cyc Y ↔ f⁻¹ * u * f ∈ Cyc y) (e : EU) (he : (e : E) ∈ cj (f : E) (ExtensionNormaliser π (Cyc y))) :
    Q e ∈ ExtensionNormaliser π1 (Cyc (q Y)) := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN.1).isCompact
  have key : ∀ e : EU, (e : E) ∈ cj (f : E) (ExtensionNormaliser π (Cyc y)) → ∀ c ∈ Cyc (q Y), MulAut.conjNormal (Q e) c ∈ Cyc (q Y) := by
    intro e he c hc
    rw [← procyclic_map_of_continuous q hQ.2.2.2.2.2.2.2.2.2.1] at hc ⊢
    obtain ⟨u, hu, rfl⟩ := hc
    refine ⟨⟨_, hN.2 e u u.2⟩, (hY _).2 ?_, hcj e u _ rfl⟩
    convert ((MarkedGraphOfGroups.as_NE _ _).1 (mem_cj_iff.1 he) _).1 ((hY u).1 hu) using 1
    refine Subtype.ext ?_
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    group
  exact (MarkedGraphOfGroups.as_NE _ _).2 fun d => ⟨key e he d, fun h => by simpa using key e⁻¹ (inv_mem he) _ h⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
