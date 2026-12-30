import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.OneRelationCover

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.Kos2 MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f : ℕ} {L : LeafModule₂ p CC 0 h R f}

theorem k1_X_dvd {g : PS 0 CC} (hg : constantCoeff g = 0) : (X 0 : PS 0 CC) ∣ g := by
  rw [X_dvd_iff]
  intro I hI
  have : I = 0 := Finsupp.ext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; exact hI
  rw [this, coeff_zero_eq_constantCoeff_apply, hg]

theorem k1_lin_dvd {x g : PS 0 CC} (hx : constantCoeff x = 0) (h1 : coeff (Finsupp.single 0 1) x ≠ 0)
    (hg : constantCoeff g = 0) : x ∣ g := by
  obtain ⟨u, rfl⟩ := k1_X_dvd hx
  rw [mul_comm, k2_coeff_lin _ _ (constantCoeff_X _)] at h1
  have hu : IsUnit u := isUnit_iff_constantCoeff.mpr (left_ne_zero_of_mul h1).isUnit
  exact (hu.mul_right_dvd).mpr (k1_X_dvd hg)

theorem k1_loc_line [CharZero CC] (H : torsionPointLeafProperties L)
    {ι : Type} [Fintype ι] [DecidableEq ι] {v ε : ι → Fin R → PS 0 CC} {wa : ι → ℤ} {c : ι → PS 0 CC}
    (Cv : k2_Cov L v wa ε c) (c0 : ∀ a, constantCoeff (c a) = 0) (hc : ∀ a, isWeightHomogeneous L.w (c a) (1 - wa a))
    (hu : ∀ r, ∃ u : ι → PS 0 CC, L.d r = ∑ a, u a * c a) (d0 : ∀ r, constantCoeff (L.d r) = 0)
    (d1 : ∃ r, coeff (Finsupp.single 0 1) (L.d r) ≠ 0) {n : ℕ} (hn : Fintype.card ι = n + 2) :
    ∃ wt : Fin n → ℤ, L.Loc wt := by
  obtain ⟨r, hr⟩ := d1
  have l0 : ∀ a, constantCoeff (integralRowFunctional L.d (v a)) = 0 := fun a => by simp [integralRowFunctional_apply, d0]
  obtain ⟨a0, ha0⟩ := k2_lin_ex l0 (Cv.d_eq H r) hr
  obtain ⟨B, K1, hB⟩ := exists_gradedKernelBasis_of_dvd (w := L.w) wa (fun a => integralRowFunctional L.d (v a)) 0 a0
    (fun a => isWeightHomogeneous_of_eq (isWeightHomogeneous_d_of_eigenvector H (Cv.eig a)) (add_zero _).symm) (fun e => ha0 (by rw [e, map_zero]))
    (fun a => k1_lin_dvd (l0 a0) ha0 (l0 a))
  obtain ⟨σ, hσ⟩ := K1.gen c (by simpa using k2_d_N H Cv.rel)
  have e : ∀ j : {a // a ≠ a0}, σ j = c j := fun j => by rw [hσ, hB]
  have s0 : ∀ j, constantCoeff (σ j) = 0 := fun j => by rw [e, c0]
  obtain ⟨u, hu⟩ := hu r
  obtain ⟨a, ha⟩ := k2_lin_ex c0 hu hr
  obtain ⟨j0, hj0⟩ := k2_lin_ex (u := fun j => B j a) s0 ((hσ a).trans (by simp only [mul_comm])) ha
  obtain ⟨B2, K2, -⟩ := exists_gradedKernelBasis_of_dvd (w := L.w) (fun j : {a // a ≠ a0} => -wa j) σ 1 j0
    (fun j => by rw [e]; exact isWeightHomogeneous_of_eq (hc j) (by ring)) (fun e => hj0 (by rw [e, map_zero]))
    (fun j => k1_lin_dvd (s0 j0) hj0 (s0 j))
  exact ⟨_, k2_bridge H ⟨r, fun e => hr (by rw [e, map_zero])⟩ Cv K1 hσ K2
    (Fintype.equivFinOfCardEq (by simp; omega)).symm⟩

end
end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
