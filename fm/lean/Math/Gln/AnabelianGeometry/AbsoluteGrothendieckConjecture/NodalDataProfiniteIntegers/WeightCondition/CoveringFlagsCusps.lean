import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.SubgroupLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProPQuotientSignature.OpenSubgroupCusps

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n k' n' : ℕ} {G : CuspidalGraphOfGroups F k n} {N : Subgroup F} {S : NodalGraphShape k' n'} {A : Grd N S}
  {pv : Fin (S.r + 1) → Fin (G.r + 1)} {fv : Fin (S.r + 1) → F} {pb : GraphFlag k' n' → GraphFlag k n} {fb : GraphFlag k' n' → F}

theorem mem_cyc_conj_cusp_iff (hN : IsOpen (N : Set F)) {f y : F} {Y : N} (hY : (Y : F) = cu N f y) (d u : N) :
    u ∈ Cyc (d * Y * d⁻¹) ↔ (d * f)⁻¹ * u * (d * f) ∈ Cyc y := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  rw [mem_cyc_conj_iff_conj_mem_cyc, ← Subgroup.mem_map_iff_mem N.subtype_injective, procyclic_map_of_continuous _ continuous_subtype_val,
    Subgroup.subtype_apply, hY, procyclic_cuspElement_eq_inf hN, Subgroup.mem_inf, mem_cyc_conj_iff_conj_mem_cyc, and_iff_left (show N.subtype (d⁻¹ * u * d) ∈ N from (d⁻¹ * u * d).2)]
  simp [mul_assoc]

theorem covering_leg_of_image_leg (hC : Cov G N S A pv fv pb fb) {b : GraphFlag k' n'} {j : Fin n} (h : pb b = Sum.inr j) :
    ∃ j' : Fin n', b = Sum.inr j' := by
  rcases b with ⟨e, _ | _⟩ | j'
  · obtain ⟨e0, -, h1, -⟩ := hC.2.2.2.2.1 e
    exact absurd (h1.symm.trans h) Sum.inl_ne_inr
  · obtain ⟨e0, h1, -⟩ := hC.2.2.2.2.1 e
    exact absurd (h1.symm.trans h) Sum.inl_ne_inr
  · exact ⟨j', rfl⟩

theorem exists_edge_flag_of_image_edge_flag (hC : Cov G N S A pv fv pb fb) {b : GraphFlag k' n'} {e : Fin k} (h : pb b = Sum.inl (e, true)) :
    ∃ e' : Fin k', b = Sum.inl (e', true) := by
  rcases b with ⟨e', _ | _⟩ | j'
  · obtain ⟨e0, -, h1, -⟩ := hC.2.2.2.2.1 e'
    simpa using h1.symm.trans h
  · exact ⟨e', rfl⟩
  · obtain ⟨j, h1⟩ := hC.2.2.2.2.2 j'
    exact absurd (h.symm.trans h1) Sum.inl_ne_inr

theorem exists_covering_flag_mem_cyc (hN : IsOpen (N : Set F)) (hC : Cov G N S A pv fv pb fb) (w : Fin (S.r + 1)) (b : GraphFlag k n)
    (hb : G.vx b = pv w) {t : F} (ht : t ∈ G.D (pv w)) (u : N) (hu : (fv w * t)⁻¹ * u * (fv w * t) ∈ Cyc (G.y b))
    (hD : IsClosed (G.D (pv w) : Set F)) :
    ∃ b' : GraphFlag k' n', S.vx b' = w ∧ ∃ a ∈ A.D w, u ∈ Cyc (a * A.y b' * a⁻¹) := by
  obtain ⟨b', ⟨rfl, a, ha, z, hz, e⟩, -⟩ := hC.2.2.2.1 b (fv w * t)
  obtain ⟨c1, c2, c3⟩ := hC.2.2.1 b'
  have hz' : z ∈ G.D (pv w) := procyclic_le_of_isClosed₄ hD (hb ▸ G.hy _) hz
  have h1 : pv (S.vx b') = pv w := c1.symm.trans hb
  have h2 : S.vx b' = w := (hC.2.1 (pv w) (fv w * t)).unique
    ⟨h1, a, ha, _, (G.D _).mul_mem (h1 ▸ c2) hz', by rw [e]; group⟩ ⟨rfl, 1, N.one_mem, t, ht, by rw [one_mul]⟩
  subst h2
  refine ⟨b', rfl, ⟨a, ha⟩, (hC.1 _ _).2 ?_, (mem_cyc_conj_cusp_iff hN c3 _ _).2 ?_⟩
  · convert (G.D _).mul_mem ((G.D _).mul_mem ht ((G.D _).inv_mem hz')) ((G.D _).inv_mem c2) using 1
    rw [show t = (fv (S.vx b'))⁻¹ * (a * fb b' * z) by rw [← e]; group]
    group
  · convert (Cyc _).mul_mem ((Cyc _).mul_mem hz hu) ((Cyc _).inv_mem hz) using 1
    rw [e]
    group

theorem exists_lst_cusp_elements_conj (hC : Cov G N S A pv fv pb fb) {x : Fin n → F} (hx : ∀ j : Fin n, IsConj (G.y (Sum.inr j)) (x j))
    (a : Fin n' → N) : ∃ (cb : Fin n' → Fin n) (tb : Fin n' → F), ListsCuspDoubleCosets x N cb tb ∧
      ∀ j : Fin n', cu N (tb j) (x (cb j)) = a j * A.y (Sum.inr j) * (a j : F)⁻¹ := by
  choose c hc using fun j => isConj_iff.1 (hx j)
  choose cb hcb using hC.2.2.2.2.2
  have hz : ∀ j z, c j * z * (c j)⁻¹ ∈ Cyc (x j) ↔ z ∈ Cyc (G.y (Sum.inr j)) := fun j z => by
    rw [← hc, mem_cyc_conj_iff_conj_mem_cyc]; simp [mul_assoc]
  refine ⟨cb, fun j => a j * fb (Sum.inr j) * (c (cb j))⁻¹, fun j f => ?_, fun j => ?_⟩
  · obtain ⟨b, ⟨h1, u, hu, z, h2, e⟩, h3⟩ := hC.2.2.2.1 (Sum.inr j) (f * c j)
    obtain ⟨j', rfl⟩ := covering_leg_of_image_leg hC h1
    obtain rfl : cb j' = j := Sum.inr_injective ((hcb j').symm.trans h1)
    refine ⟨j', ⟨rfl, _, N.mul_mem hu (N.inv_mem (a j').2), _, (hz _ z).2 h2, ?_⟩, ?_⟩
    · rw [eq_mul_inv_of_mul_eq e]; group
    · rintro i ⟨i1, u', hu', z', i2, rfl⟩
      refine Sum.inr_injective (h3 _ ⟨by rw [hcb, i1], _, N.mul_mem hu' (a i).2, (c (cb j'))⁻¹ * z' * c (cb j'),
        (hz _ _).1 (by simpa [mul_assoc] using i2), ?_⟩)
      beta_reduce
      rw [i1]; group
  · rw [(hC.2.2.1 _).2.2, hcb, ← ProfiniteSurfaceGroupLocal.ProPQuotientSignature.cu_mul_eq_conj (U' := N) _ _ _ fun i => by
      rw [N.mul_mem_cancel_right (N.inv_mem (a j).2), N.mul_mem_cancel_left (a j).2], cu, cu,
      show a j * fb (Sum.inr j) * (c (cb j))⁻¹ * x (cb j) * (a j * fb (Sum.inr j) * (c (cb j))⁻¹)⁻¹ =
        a j * fb (Sum.inr j) * G.y (Sum.inr (cb j)) * (a j * fb (Sum.inr j))⁻¹ by rw [← hc]; group]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
