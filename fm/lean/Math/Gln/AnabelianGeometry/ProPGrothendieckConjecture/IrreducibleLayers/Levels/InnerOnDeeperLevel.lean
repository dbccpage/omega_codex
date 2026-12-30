import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenKernel

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem infinite_outer_classes_iff_relIndex_eq_zero {Y : Type} [Group Y] (G : Subgroup (MulAut Y)) : (∀ S : Finset (Y → Y), ∃ k ∈ G, ∀ c ∈ S, ∀ y, (fun z => y * c z * y⁻¹) ≠ k) ↔ MulAut.conj.range.relIndex G = 0 := by
  classical
  rw [Subgroup.relIndex, Subgroup.index_eq_zero_iff_infinite, ← not_finite_iff_infinite]
  refine ⟨fun h f => ?_, fun h S => ?_⟩
  · have := Fintype.ofFinite (G ⧸ MulAut.conj.range.subgroupOf G)
    obtain ⟨k, m, a⟩ := h (Finset.univ.image fun q : G ⧸ MulAut.conj.range.subgroupOf G => q.out.1)
    obtain ⟨⟨v, y, b⟩, e⟩ := QuotientGroup.mk_out_eq_mul (MulAut.conj.range.subgroupOf G) ⟨k, m⟩
    refine a _ (Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨k, m⟩))) (k y)⁻¹ (funext fun z => ?_)
    rw [e, Subgroup.coe_mul, show v.1 = MulAut.conj y from b.symm]
    simp [mul_assoc]
  · by_contra! n
    choose c m y e using fun q : G ⧸ MulAut.conj.range.subgroupOf G => n q.out.1 q.out.2
    refine h (Finite.of_injective (fun q => (⟨c q, m q⟩ : S)) fun q q' a => ?_)
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ⟨q.out.1⁻¹ (y q' * (y q)⁻¹), MulEquiv.ext fun z => q.out.1.injective ?_⟩
    have a1 := congrFun (e q) z
    have a2 := congrFun (e q') z
    rw [← show c q = c q' from congrArg Subtype.val a] at a2
    simp [← a1, ← a2, mul_assoc]
variable {p : ℕ} [hp : Fact p.Prime]
theorem eq_one_of_centralizes_openSubgroup (Y : ClosedProPSurfaceGroup p) (V : OpenSubgroup Y.Q) (d : Y.Q) : (∀ v ∈ V, d * v = v * d) → d = 1 :=
  (OpenImageReduction.surfaceOrFreeGroupProperties_of_schreier OpenImageReduction.sc OpenImageReduction.sf p {p} Y.Q ⟨Y.odd, rfl, fun U q hq d => by
    obtain ⟨e, he⟩ := Y.pro U.toOpenSubgroup
    exact (Nat.prime_dvd_prime_iff_eq hq hp.out).1 (hq.dvd_of_dvd_pow (he ▸ d))⟩ (.inl ⟨_, Y.a, Y.b, Y.sf.1, Y.sf.2.1, fun G _ _ hG =>
      Y.sf.2.2 G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (hG _)))⟩)).2.2.1 V d
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group E] {J : Set Q} (l : ProPLevel p J) {κ : E →* MulAut Q}
theorem exists_action_on_level₂ (kc : ∀ e, Continuous (κ e)) (kp : IsStableUnderAction κ J) (ko : IsStableUnderAction κ l.O) : ∃ α : E →* MulAut l.Y.Q, ∀ e, Continuous (α e) ∧ ∀ c, l.In (κ e) c ↔ c = α e := by
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have : ∀ e, ∃ c : l.Y.Q →* l.Y.Q, ∀ u, c (l.q u) = l.q ⟨κ e u, ko e _ u.2⟩ := fun e =>
    ⟨l.q.liftOfSurjective l.sur ⟨l.q.comp (((κ e).toMonoidHom.comp l.O.toSubgroup.subtype).codRestrict _ fun u => ko e _ u.2),
      fun u => level_map_eq_one_of_level_eq_one l l (κ e).toMonoidHom (kc e) (kp e) (ko e) u⟩, fun u => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u⟩
  choose c hc using this
  have m : ∀ a b y, c (a * b) y = c a (c b y) := fun a b => l.sur.forall.2 fun u => by simp [hc]
  have o : ∀ y, c 1 y = y := l.sur.forall.2 fun u => by simp [hc]
  refine ⟨.mk' (fun e => (c e).toMulEquiv (c e⁻¹) (MonoidHom.ext fun y => (m ..).symm.trans (by simp [o])) (MonoidHom.ext fun y => (m ..).symm.trans (by simp [o])))
    fun a b => MulEquiv.ext (m a b), fun e => ⟨(l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2
      ((l.con.comp (((kc e).comp continuous_subtype_val).subtype_mk _)).congr fun u => (hc e u).symm), fun d => ⟨fun h => funext (l.sur.forall.2 fun u => (h u _ rfl).symm.trans (hc e u).symm), ?_⟩⟩⟩
  rintro rfl u v a
  exact (congrArg l.q (Subtype.ext a)).trans (hc e u).symm
theorem comap_conj_range_le_of_deeper_level (l' : ProPLevel p J) (le : l'.O ≤ l.O) (ko : IsStableUnderAction κ l'.O) {α : E →* MulAut l.Y.Q} {α' : E →* MulAut l'.Y.Q} (h : ∀ e, l.In (κ e) (α e)) (h' : ∀ e, l'.In (κ e) (α' e)) :
    MulAut.conj.range.comap α' ≤ MulAut.conj.range.comap α := by
  rintro e ⟨y, a⟩
  obtain ⟨o, rfl⟩ := l'.sur y
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  let V : OpenSubgroup l.Y.Q := ⟨(l'.O.toSubgroup.subgroupOf l.O.toSubgroup).map l.q,
    (MonoidHom.isOpenQuotientMap_of_isQuotientMap (l.con.isClosedMap.isQuotientMap l.con l.sur)).isOpenMap _ (l'.O.isOpen.preimage continuous_subtype_val)⟩
  have n : V.toSubgroup.Normal := Subgroup.Normal.map (l'.O.isNormal'.subgroupOf _) _ l.sur
  let z := l.q ⟨o, le o.2⟩
  have f : ∀ v ∈ V, α e v = z * v * z⁻¹ := by
    rintro _ ⟨u, m, rfl⟩
    have b := h' e ⟨u, m⟩ ⟨_, ko e _ m⟩ rfl
    rw [← a, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, ← inv_mul_eq_one, ← map_inv, ← map_mul] at b
    have := level_map_eq_one_of_level_eq_one l l' (.id Q) continuous_id (fun _ x => x) (fun _ x => le x) _ b
    rw [← h e u ⟨_, le (ko e _ m)⟩ rfl, ← map_inv, ← map_mul, ← map_mul, ← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact this
  refine ⟨z, MulEquiv.ext fun y => ?_⟩
  have := eq_one_of_centralizes_openSubgroup l.Y V (y⁻¹ * z⁻¹ * α e y * z) fun v m => by
    have b := f _ (n.conj_mem v m y)
    rw [map_mul, map_mul, f v m, map_inv] at b
    calc _ = y⁻¹ * z⁻¹ * (α e y * (z * v * z⁻¹) * (α e y)⁻¹) * (α e y * z) := by group
      _ = _ := by rw [b]; group
  calc _ = z * y * 1 * z⁻¹ := by simp
    _ = _ := by rw [← this]; group
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} {j : Q →* E} (π : E →* (Ω ≃ₐ[F] Ω)) {l}
omit [IsTopologicalGroup Q] [CompactSpace Q]
theorem inducesOnLevel_iff (ij : Function.Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹) (e c) : InducesOnLevel j l e c ↔ l.In (κ e) c :=
  forall₂_congr fun u v => by rw [← hκ, ij.eq_iff]
theorem hasInfiniteOuterImageOnLevel_iff {α : E →* MulAut l.Y.Q} (h : ∀ e c, InducesOnLevel j l e c ↔ c = α e) :
    HasInfiniteOuterImageOnLevel j π l ↔ MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ MulAut.conj.range.relIndex (((Ge F).comap π).map α) = 0 := by
  rw [← infinite_outer_classes_iff_relIndex_eq_zero]
  simp only [HasInfiniteOuterImageOnLevel, h]
  exact and_congr_right fun _ => forall_congr' fun S => ⟨fun ⟨e, a, b⟩ => ⟨_, ⟨e, a, rfl⟩, b⟩, by rintro ⟨_, ⟨e, a, rfl⟩, b⟩; exact ⟨e, a, b⟩⟩
theorem irreducibleOnCofinalLayers_mono {G G' : Set (Q → Q)} (le : G ⊆ G') (h : IrreducibleOnCofinalLayers p G) : IrreducibleOnCofinalLayers p G' := fun U =>
  let ⟨O, a, b, ψ, c, d, f⟩ := h U
  ⟨O, a, b, ψ, c, d, fun W u v w => f W u v fun k ⟨⟨x, y, z⟩, t⟩ => w k ⟨⟨x, le y, z⟩, t⟩⟩
end ProPGrothendieck.IR
