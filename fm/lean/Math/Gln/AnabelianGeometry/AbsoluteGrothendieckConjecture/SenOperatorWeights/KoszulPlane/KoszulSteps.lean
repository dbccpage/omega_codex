import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.OneRelationCover
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.RegularPairs

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f : ℕ} {L : LeafModule₂ p CC 1 h R f}

theorem k2_sum_opt {ι : Type} [Fintype ι] [DecidableEq ι] {a0 a1 : ι} (h01 : a0 ≠ a1) (wa : ι → ℤ) (k : ℤ)
    (F : ℤ → ℕ) : ∑ j : Option {a // a ≠ a0 ∧ a ≠ a1}, F (j.elim k fun i => wa i) + F (wa a0) + F (wa a1) =
      ∑ a, F (wa a) + F k := by
  rw [Fintype.sum_option, ← Finset.add_sum_erase _ _ (Finset.mem_univ a0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ a1⟩),
    Finset.sum_subtype (p := fun a => a ≠ a0 ∧ a ≠ a1) ((Finset.univ.erase a0).erase a1) (by simp [and_comm])]
  simp only [Option.elim]
  ring

theorem k2_loc_two [CharZero CC] (H : torsionPointLeafProperties L) {b : ℕ} (hb : 1 ≤ b) (hw0 : L.w 0 = 1) (hw1 : L.w 1 = -(b : ℤ))
    {ι : Type} [Fintype ι] [DecidableEq ι] {v ε : ι → Fin R → PS 1 CC} {wa : ι → ℤ} {c : ι → PS 1 CC}
    (Cv : k2_Cov L v wa ε c) (c0 : ∀ a, constantCoeff (c a) = 0) (hc : ∀ a, isWeightHomogeneous L.w (c a) (1 - wa a))
    (hu : ∀ r, ∃ u : ι → PS 1 CC, L.d r = ∑ a, u a * c a) (d0 : ∀ r, constantCoeff (L.d r) = 0)
    (d1 : ∀ i, ∃ r, coeff (Finsupp.single i 1) (L.d r) ≠ 0) {n : ℕ} (hn : Fintype.card ι = n + 2) :
    ∃ wt : Fin n → ℤ, L.Loc wt ∧ (Finset.univ.filter fun k => wt k = b).card + 1 =
      (Finset.univ.filter fun a => wa a = -(b : ℤ)).card := by
  have hw : L.w 0 ≠ L.w 1 := by omega
  have l0 : ∀ a, constantCoeff (integralRowFunctional L.d (v a)) = 0 := fun a => by simp [integralRowFunctional_apply, d0]
  have l1 : ∀ i, ∃ a, coeff (Finsupp.single i 1) (integralRowFunctional L.d (v a)) ≠ 0 := fun i => by
    obtain ⟨r, hr⟩ := d1 i
    exact k2_lin_ex l0 (Cv.d_eq H r) hr
  obtain ⟨a0, a1, h01, e0, e1, B, K1, hB⟩ := exists_gradedKernelBasis_of_maximalIdeal hw wa (fun a => integralRowFunctional L.d (v a)) 0
    (fun a => isWeightHomogeneous_of_eq (isWeightHomogeneous_d_of_eigenvector H (Cv.eig a)) (add_zero _).symm) l0 (l1 0) (l1 1)
  obtain ⟨σ, hσ⟩ := K1.gen c (by simpa using k2_d_N H Cv.rel)
  have hσ1 := K1.coord hc hσ
  have s0 : ∀ j, constantCoeff (σ j) = 0 := fun j => by
    cases j with
    | none => exact constantCoeff_eq_zero_of_isWeightHomogeneous (hσ1 none) (by simp only [Option.elim]; omega)
    | some j => rw [← hB σ j, ← hσ, c0]
  have s1 : ∀ i, ∃ j, coeff (Finsupp.single i 1) (σ j) ≠ 0 := fun i => by
    obtain ⟨r, hr⟩ := d1 i
    obtain ⟨u, hu⟩ := hu r
    obtain ⟨a, ha⟩ := k2_lin_ex c0 hu hr
    exact k2_lin_ex (u := fun j => B j a) s0 (by rw [hσ]; simp only [mul_comm]) ha
  obtain ⟨wj, hwj⟩ : ∃ wj : Option {a // a ≠ a0 ∧ a ≠ a1} → ℤ,
    ∀ j, (j.elim (wa a0 + wa a1 + 0) fun i => wa i) = wj j := ⟨_, fun _ => rfl⟩
  have S1 := k2_sum_opt h01 wa (wa a0 + wa a1 + 0)
  simp only [hwj] at K1 hσ1 S1
  obtain ⟨j0, j1, g01, g0, g1, B2, K2, -⟩ := exists_gradedKernelBasis_of_maximalIdeal hw (fun j => -wj j) σ 1
    (fun j => isWeightHomogeneous_of_eq (hσ1 j) (by ring)) s0 (s1 0) (s1 1)
  have S2 := k2_sum_opt g01 (fun j => -wj j) (-wj j0 + -wj j1 + 1)
  have hcard : Fintype.card (Option {j // j ≠ j0 ∧ j ≠ j1}) = n := by
    have h1 := S1 fun _ => 1
    have h2 := S2 fun _ => 1
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1 h2
    omega
  obtain ⟨r, hr⟩ := d1 0
  refine ⟨_, k2_bridge H ⟨r, fun e => hr (by rw [e, map_zero])⟩ Cv K1 hσ K2
    (Fintype.equivFinOfCardEq hcard).symm, ?_⟩
  have h1 := S1 fun z => if z = -(b : ℤ) then 1 else 0
  have h2 := S2 fun z => if z = (b : ℤ) then 1 else 0
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)] at h1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h2
  simp only [neg_eq_iff_eq_neg] at h2
  rw [Finset.card_filter, Finset.card_filter, (Fintype.equivFinOfCardEq hcard).symm.sum_comp
    (fun i : Option {j // j ≠ j0 ∧ j ≠ j1} =>
      if (i.elim (-wj j0 + -wj j1 + 1) fun i => -wj i) = (b : ℤ) then 1 else 0)]
  omega

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
