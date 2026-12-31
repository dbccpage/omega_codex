import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.NonvanishingPairing

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem exists_common_pow_conj_mem_of_isOpen {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) : ∃ n ≠ 0, ∀ y q : Y.Q, q * y ^ n * q⁻¹ ∈ O := by
  have := O.quotient_finite_of_isOpen o
  have := O.finiteIndex_of_finite_quotient
  exact ⟨O.normalCore.index, Subgroup.FiniteIndex.index_ne_zero, fun y q => O.normalCore_le (O.normalCore_normal.conj_mem _ (O.normalCore.pow_index_mem y) q)⟩
theorem v4l_of : V4L := by
  rintro p _ Y F U O o le ⟨y, l, h, d⟩
  obtain ⟨n, n0, pw⟩ := exists_common_pow_conj_mem_of_isOpen o
  have m : ∀ i, (y i).1 ^ n ∈ O := fun i => by simpa using pw (y i).1 1
  refine ⟨fun i => ⟨_, m i⟩, fun i => (l i).comp (Subgroup.inclusion le), fun i => ⟨pow_mem (h i).1 n, (h i).2.comp (continuous_induced_rng.2 continuous_subtype_val)⟩, ?_⟩
  exact ((congrArg Matrix.det (Matrix.ext fun i j => by
    rw [Matrix.of_apply, MonoidHom.comp_apply, show Subgroup.inclusion le ⟨_, m j⟩ = y j ^ n from rfl, map_pow, toAdd_pow]; simp)).trans
      (Matrix.det_smul (Matrix.of fun i j => (l i (y j)).toAdd) (n : ℤ_[p]))).trans_ne (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 n0)) d)
theorem v4k_of (pa : IntersectionNumbers) : V4K := by
  intro p _ Y F U q cr
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  have nm := normal_of_Cr cr
  refine ⟨fun ⟨a, ha, b, hb, z⟩ => ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, fun w => z ((pairing_zero_iff h cr.1).2 ?_)⟩, fun ⟨y, l, e, d⟩ => ?_⟩
  · simpa using ((h U cr.1).2.2.1 _ _ (hasMultiplier_conj_one q) (Ke_of_Cr cr (hasMultiplier_conj_one q).1) a b).symm.trans ((pairing_zero_iff h cr.1).1 w)
  · let κ : U →* U := ((conj q⁻¹).toMonoidHom.comp U.subtype).codRestrict U fun y => nm.conj_mem _ y.2 q⁻¹
    refine ⟨fun i => ⟨q * (y i).1 * q⁻¹, nm.conj_mem _ (y i).2 q⟩, fun i => (l i).comp κ, fun i => ⟨⟨_, (e i).1, rfl⟩, (e i).2.comp (continuous_induced_rng.2 ((hasMultiplier_conj_one q⁻¹).1.comp continuous_subtype_val))⟩, ?_⟩
    exact (congrArg Matrix.det (Matrix.ext fun i j => congrArg (fun z => (l i z).toAdd) (Subtype.ext (by simp [κ, mul_assoc])))).trans_ne d
theorem v4b_of (pa : IntersectionNumbers) (v3 : V3) : V4B := by
  rintro p _ Y G cG inf fo nr F U O v o le ⟨a, ha, b, hb, z⟩
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  have oU := Subgroup.isOpen_mono le o
  rw [pairing_zero_iff h oU] at z
  have ma : a ∈ U := by_contra fun m => z (u_off h oU m b)
  have mb : b ∈ U := by_contra fun m => z ((u_ho h oU ma).2.1 b m)
  obtain ⟨n, n0, pw⟩ := exists_common_pow_conj_mem_of_isOpen o
  have ao : a ^ n ∈ O := by simpa using pw a 1
  have e := ((h U oU).2.2.2.1 O le o (a ^ n) ao).2.2 (b ^ n) fun y _ => by simpa using pw b y⁻¹
  rw [intersectionPairing_pow_pow h oU ma mb, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor] at e
  obtain ⟨q, hq⟩ : ∃ q : U ⧸ O.subgroupOf U, I O (a ^ n) ((q.out : Y.Q)⁻¹ * b ^ n * q.out) ≠ 0 := by_contra fun w => by
    push Not at w
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 n0) (Nat.cast_ne_zero.2 n0)) z (e.trans (finsum_eq_zero_of_forall_eq_zero w))
  have mx : (q.out : Y.Q)⁻¹ * b ^ n * q.out ∈ F.map (conj (q.out : Y.Q)⁻¹).toMonoidHom := ⟨b ^ n, pow_mem hb n, by simp⟩
  by_cases c : ∀ t ∈ O, F.map (conj (q.out : Y.Q)⁻¹).toMonoidHom ≠ F.map (conj t).toMonoidHom
  · exact absurd ((pairing_zero_iff h o).1 (((v3 p Y G cG inf fo nr F _ O v (vertex_map_mulAut (k := conj (q.out : Y.Q)⁻¹) (Subgroup.le_normalizer (cG.1 ⟨_, rfl⟩)) v) o).2 c).1 _ (pow_mem ha n) _ mx)) hq
  · push Not at c
    obtain ⟨t, ht, c⟩ := c
    obtain ⟨f, hf, ef⟩ := c.le mx
    exact ⟨_, pow_mem ha n, f, hf, fun w => hq (by rw [← ef]; exact (congrFun (form_comp_conj (u_ho h o ao) ht) f).trans ((pairing_zero_iff h o).1 w))⟩
end ProPGrothendieck.SO.U
