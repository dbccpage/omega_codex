import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.SecondKindRelation.UnitLogarithm

namespace ProPGrothendieck.SO.A.B
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q}
theorem towerStable_pow {k : MulAut Y.Q} (c : Continuous k) (h : SO.U.PreservesSubgroupFamily X k) (n : ℕ) : SO.U.PreservesSubgroupFamily X (k ^ n) := by
  induction n with
  | zero => exact fun U _ y m => (congrArg X (U.map_id)).ge m
  | succ n I =>
    intro U o y m
    have := I _ ((Subgroup.map_equiv_eq_comap_symm' k U).symm ▸ o.preimage (SO.C.continuous_inv_mulAut_of_t2 c)) _ (h U o y m)
    rw [Subgroup.map_map] at this
    rw [pow_succ]; exact this
theorem j2_sH (T : SO.U.IsSubgroupTower X) (o : IsOpen (O : Set Y.Q)) {k : MulAut Y.Q} (c : Continuous k) (h : SO.U.PreservesSubgroupFamily X k) (ke : SO.C.IsOpenInvariant k O) {z : Y.Q} (hz : z ∈ SO.U.FrattiniTowerIntersection X O) : k z ∈ SO.U.FrattiniTowerIntersection X O := Subgroup.mem_iInf.2 fun i =>
  (((SO.U.t0_of p Y X O T o).1 i).2.2.2 k c h (Subgroup.ext fun y => ⟨fun ⟨w, m, e⟩ => e ▸ (ke.2 w).2 m, fun m => ⟨k.symm y, (ke.2 _).1 ((k.apply_symm_apply y).symm ▸ m), k.apply_symm_apply y⟩⟩)).le ⟨z, Subgroup.mem_iInf.1 hz i, rfl⟩
theorem rootDifference_mem_imageRootWeightZeroSubgroup {t s : MulAut Y.Q} {y : Y.Q} (h : IsRootDifference (Subgroup.zpowers t) O y) : y ∈ ImageRootWeightZeroSubgroup t s O :=
  Subgroup.subset_closure ⟨let ⟨_, _, _, c, i, j, _, _, _, e⟩ := h; e ▸ mul_mem (c i).2 ((c j)⁻¹).2, fun _ _ r _ => r y h⟩
end ProPGrothendieck.SO.A.B
