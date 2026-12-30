import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.CoveringFlagsCusps

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {p : ℕ} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n k' n' : ℕ} {G : CuspidalGraphOfGroups F k n} {N : Subgroup F} {S : NodalGraphShape k' n'} {A : Grd N S}
  {pv : Fin (S.r + 1) → Fin (G.r + 1)} {fv : Fin (S.r + 1) → F} {pb : GraphFlag k' n' → GraphFlag k n} {fb : GraphFlag k' n' → F}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
  [TotallyDisconnectedSpace F1] {q : N →* F1}

theorem comap_map_conj_eq_inf_sup (hq : Up p N q) {X : Subgroup N} {Y : Subgroup F} {f : F} (h : ∀ a : N, a ∈ X ↔ f⁻¹ * a * f ∈ Y)
    (u : N) : ((cj (q u) (X.map q)).comap q).map N.subtype = (cj (u * f) Y ⊓ N) ⊔ Op p N := by
  have h1 : cj (q u) (X.map q) = (cj u X).map q := by
    rw [cj, cj, Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext a
    simp
  rw [h1, Subgroup.comap_map_eq, Subgroup.map_sup, ← Nq_eq_Op_of_Up hq]
  congr 1
  ext a
  rw [Subgroup.mem_inf, mem_cj_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨by simpa [mul_assoc] using (h _).1 (mem_cj_iff.1 ha), a.2⟩
  · rintro ⟨h2, h3⟩
    exact ⟨⟨a, h3⟩, mem_cj_iff.2 ((h _).2 (by simpa [mul_assoc] using h2)), rfl⟩

theorem covering_vertex_edge_images_iff (hN : IsOpen (N : Set F)) (hC : Cov G N S A pv fv pb fb) (hq : Up p N q) {A1 : Grd F1 S}
    {d : GraphFlag k' n' → N} (h1 : ∀ w : Fin (S.r + 1), A1.D w = (A.D w).map q)
    (h2 : ∀ b : GraphFlag k' n', A1.y b = q (d b * A.y b * (d b)⁻¹)) :
    (∀ W : Subgroup F, (∃ (v : Fin (S.r + 1)) (f : F1), W = ((cj f (A1.D v)).comap q).map N.subtype) ↔
      ∃ (v : Fin (G.r + 1)) (f : F), W = (cj f (G.D v) ⊓ N) ⊔ Op p N) ∧
    ∀ C : Subgroup F, (∃ (e : Fin k') (f : F1), C = ((cj f (Cyc (A1.gr.c e))).comap q).map N.subtype) ↔
      ∃ (e : Fin k) (f : F), C = (cj f (Cyc (G.c e)) ⊓ N) ⊔ Op p N := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  have k1 : ∀ (w : Fin (S.r + 1)) (u : N), ((cj (q u) (A1.D w)).comap q).map N.subtype =
      (cj (u * fv w) (G.D (pv w)) ⊓ N) ⊔ Op p N := fun w u => by rw [h1, comap_map_conj_eq_inf_sup hq (hC.1 w)]
  have k2 : ∀ (b : GraphFlag k' n') (u : N), ((cj (q u) (Cyc (A1.y b))).comap q).map N.subtype =
      (cj (u * (d b * fb b)) (Cyc (G.y (pb b))) ⊓ N) ⊔ Op p N := fun b u => by
    rw [h2, ← procyclic_map_of_continuous q hq.1, comap_map_conj_eq_inf_sup hq (mem_cyc_conj_cusp_iff hN (hC.2.2.1 b).2.2 (d b))]
  refine ⟨fun W => ⟨?_, ?_⟩, fun C => ⟨?_, ?_⟩⟩
  · rintro ⟨w, f, rfl⟩
    obtain ⟨u, rfl⟩ := hq.2.1 f
    exact ⟨_, _, k1 w u⟩
  · rintro ⟨v, f, rfl⟩
    obtain ⟨w, ⟨rfl, u, hu, a, ha, rfl⟩, -⟩ := hC.2.1 v f
    exact ⟨w, q ⟨u, hu⟩, by rw [k1, cj_mul_left _ a, cj_eq_self_of_mem ha]⟩
  · rintro ⟨e, f, rfl⟩
    obtain ⟨u, rfl⟩ := hq.2.1 f
    obtain ⟨e0, h3, -⟩ := hC.2.2.2.2.1 e
    have := k2 (Sum.inl (e, true)) u
    rw [h3] at this
    exact ⟨e0, _, this⟩
  · rintro ⟨e, f, rfl⟩
    obtain ⟨b, ⟨h3, u, hu, a, ha, rfl⟩, -⟩ := hC.2.2.2.1 (Sum.inl (e, true)) f
    obtain ⟨e', rfl⟩ := exists_edge_flag_of_image_edge_flag hC h3
    have := k2 (Sum.inl (e', true)) (⟨u, hu⟩ * (d (Sum.inl (e', true)))⁻¹)
    rw [h3] at this
    refine ⟨e', _, Eq.trans ?_ this.symm⟩
    rw [cj_mul_left _ a, cj_eq_self_of_mem (X := Cyc (G.c e)) ha]
    simp [mul_assoc, CuspidalGraphOfGroups.c]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
