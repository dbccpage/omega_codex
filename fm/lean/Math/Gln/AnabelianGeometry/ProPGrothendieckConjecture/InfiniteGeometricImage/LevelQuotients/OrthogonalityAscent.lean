import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (PairingVanishesOn Og)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem orthogonal_of_deep_levels {N : Set Y.Q} (o : IsOpen N) (m : 1 ∈ N) {a b : Y.Q} (h : ∀ W : Subgroup Y.Q, IsOpenCharacteristicSubgroup W → (W : Set Y.Q) ⊆ N → ∀ g (n : ℕ), PairingVanishesOn W (a ^ n) (g * b ^ n * g⁻¹)) : Og a b := by
  obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist Y
  intro O c g n x y
  refine (U.pairing_zero_iff hI c.1).2 ?_ x y
  obtain ⟨W, cr, le⟩ := C.exists_Cr_subset_of_isOpen Y (c.1.inter o) ⟨O.one_mem, m⟩
  have := C.normal_of_Cr cr
  have := W.quotient_finite_of_isOpen cr.1
  have n0 : (W.index : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 W.index_ne_zero_of_finite
  have k := W.pow_index_mem
  refine mul_left_cancel₀ (mul_ne_zero n0 n0) ?_
  rw [← U.intersectionPairing_pow_pow hI c.1 x y, ((hI O c.1).2.2.2.1 W (fun _ u => (le u).1) cr.1 _ (k _)).2.2 _ fun q _ => Subgroup.Normal.conj_mem' inferInstance _ (k _) q, mul_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  generalize q.out.1 = q
  have := (U.pairing_zero_iff hI cr.1).1 (h W cr (fun _ u => (le u).2) (q⁻¹ * g) (n * W.index))
  rw [conj_pow, ← pow_mul, ← pow_mul]
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using this
theorem pz_conj_right {W : Subgroup Y.Q} {a c w : Y.Q} (m : w ∈ W) (h : PairingVanishesOn W a c) : PairingVanishesOn W a (w * c * w⁻¹) := fun x y l d => by
  have u : c ∈ W := (W.mul_mem_cancel_left m).1 ((W.mul_mem_cancel_right (inv_mem m)).1 y)
  have : (⟨_, y⟩ : W) = ⟨w, m⟩ * ⟨c, u⟩ * ⟨w, m⟩⁻¹ := rfl
  rw [this, map_mul, map_mul, h x u l d, mul_one, map_inv, mul_inv_cancel]
end
theorem orthogonalLinesFiniteClasses_of_existsDeepLevels (lv : ExistsDeepLevels₂) (cp : PairingOnDouble₂) : OrthogonalLinesFiniteClasses := by
  intro p _ M S h
  classical
  obtain ⟨-, N, hN⟩ := lv p M
  obtain ⟨-, -, ci, -, cr, ri, -⟩ := M.dbl
  obtain ⟨T, hT⟩ := U.kf_of C.intersection_numbers_exist p M.Y (M.i '' S) (by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    refine orthogonal_of_deep_levels (N.isOpen.preimage cr) (by simp) fun W c le g n => ?_
    obtain ⟨l, e⟩ := hN ⟨⟨W.comap M.i, c.1.preimage ci⟩, (C.normal_of_Cr c).comap _⟩ fun u m => ri u ▸ le m
    have k := cp p M l W c (by rw [e])
    rw [← map_pow, ← map_pow]
    by_cases d : ∀ q, g * M.i q ∉ W
    · exact (k _ _).2 g d
    obtain ⟨q, m⟩ := not_forall.1 d
    have := pz_conj_right (not_not.1 m) ((k _ _).1 (h y hy z hz l q⁻¹ n))
    simpa only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using this)
  refine ⟨T.image M.r, fun y hy => ?_⟩
  obtain ⟨t, m, q, e⟩ := hT _ ⟨y, hy, rfl⟩
  refine ⟨M.r t, Finset.mem_image_of_mem _ m, M.r q, ?_⟩
  have : M.r (q * M.i y * q⁻¹) ∈ Cyc (M.r t) := Subgroup.topologicalClosure_minimal _ (t := (Cyc (M.r t)).comap M.r) (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
    ((Subgroup.isClosed_topologicalClosure _).preimage cr) e
  rwa [map_mul, map_mul, ri, map_inv] at this
end ProPGrothendieck.SO.M
