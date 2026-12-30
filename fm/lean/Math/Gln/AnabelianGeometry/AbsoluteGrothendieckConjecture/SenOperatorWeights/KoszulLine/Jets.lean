import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.LeafModuleProperties

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Finsupp
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem k1_ord_iff (j : ℕ) (g : PS m CC) : (j : ℕ∞) ≤ order g ↔ ∀ I, degree I < j → coeff I g = 0 :=
  ⟨fun h I hI => coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hI) h), nat_le_order⟩

def k1_J (m : ℕ) (CC : Type) [NontriviallyNormedField CC] (j : ℕ) : Ideal (PS m CC) where
  carrier := {g | ∀ I, degree I < j → coeff I g = 0}
  zero_mem' := fun I _ => by simp
  add_mem' := fun ha hb I hI => by rw [map_add, ha I hI, hb I hI, add_zero]
  smul_mem' := fun c x hx => (k1_ord_iff j _).mp (by
    rw [smul_eq_mul, order_mul]
    exact le_add_left ((k1_ord_iff j x).mpr hx))

theorem k1_J_mem {j : ℕ} {g : PS m CC} : g ∈ k1_J m CC j ↔ ∀ I, degree I < j → coeff I g = 0 := Iff.rfl

theorem k1_J_mono {j k : ℕ} (h : j ≤ k) {g : PS m CC} (hg : g ∈ k1_J m CC k) : g ∈ k1_J m CC j :=
  fun I hI => hg I (lt_of_lt_of_le hI h)

theorem seriesEuler_mem_jetIdeal (w : Fin (m + 1) → ℤ) {j : ℕ} {g : PS m CC} (hg : g ∈ k1_J m CC j) : WeightedEulerOperator w g ∈ k1_J m CC j :=
  fun I hI => by rw [coeff_seriesEuler, hg I hI, mul_zero]

theorem k1_J_one {g : PS m CC} : g ∈ k1_J m CC 1 ↔ constantCoeff g = 0 := by
  rw [k1_J_mem, ← k1_ord_iff, Nat.cast_one, one_le_order_iff_constCoeff_eq_zero]

theorem k1_J_all {g : PS m CC} (hg : ∀ j, g ∈ k1_J m CC j) : g = 0 := by
  ext I
  rw [hg (degree I + 1) I (Nat.lt_succ_self _), map_zero]

theorem k1_J_cancel {d : PS m CC} (hd : d ≠ 0) : ∃ a : ℕ, ∀ (j : ℕ) (g : PS m CC),
    g * d ∈ k1_J m CC (j + a) → g ∈ k1_J m CC j := by
  refine ⟨(order d).toNat, fun j g h => ?_⟩
  rw [k1_J_mem, ← k1_ord_iff] at h ⊢
  rw [order_mul, ← ne_zero_iff_order_finite.mp hd, ENat.toNat_natCast, Nat.cast_add] at h
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h

theorem k1_J_lim (g : ℕ → PS m CC) (hg : ∀ j, g (j + 1) - g j ∈ k1_J m CC j) :
    ∃ G : PS m CC, ∀ j, G - g j ∈ k1_J m CC j := by
  have h1 : ∀ j k, j ≤ k → g k - g j ∈ k1_J m CC j := by
    intro j k hk
    induction k, hk using Nat.le_induction with
    | base => rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      have := add_mem (k1_J_mono hk (hg k)) ih
      rwa [sub_add_sub_cancel] at this
  obtain ⟨G, hG⟩ : ∃ G : PS m CC, ∀ I, coeff I G = coeff I (g (degree I + 1)) :=
    ⟨fun I => coeff I (g (degree I + 1)), fun _ => rfl⟩
  refine ⟨G, fun j I hI => ?_⟩
  have h2 := h1 (degree I + 1) j hI I (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at h2 ⊢
  rw [hG, h2]

theorem k1_J_trunc (j : ℕ) (g : PS m CC) :
    g - ∑ I ∈ (finite_of_degree_lt (σ := Fin (m + 1)) j).toFinset, coeff I g • (monomial I (1 : CC) : PS m CC) ∈
      k1_J m CC j := by
  classical
  intro I hI
  rw [map_sub, map_sum, Finset.sum_eq_single I]
  · simp
  · intro J _ hJ
    simp [coeff_monomial, hJ.symm]
  · intro h
    exact absurd (by simpa using hI) h

theorem seriesEuler_monomial (w : Fin (m + 1) → ℤ) (I : Fin (m + 1) →₀ ℕ) :
    WeightedEulerOperator w (monomial I (1 : CC) : PS m CC) = ((∑ i, w i * (I i : ℤ) : ℤ) : CC) • (monomial I (1 : CC) : PS m CC) := by
  classical
  ext J
  rw [coeff_seriesEuler, coeff_smul, coeff_monomial]
  split_ifs with h
  · rw [h]
  · simp

end
end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
