import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.MultiIndexWeights

set_option autoImplicit false

namespace AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ} {w : Fin (m + 1) → ℤ} {x y : LeafSeriesFractionField m CC} {n n' : ℤ}
  {i i' : ℕ}

theorem weightVanishing_of_le (hx : Van w x n i) (hn : n' ≤ n) : Van w x n' i := by
  obtain ⟨B, g, e, h⟩ := hx
  exact ⟨B, g, e, fun I h1 h2 => h I h1 (by linarith)⟩

theorem Van_mono_i (hx : Van w x n i) (hi : i' ≤ i) : Van w x n i' := by
  obtain ⟨B, g, e, h⟩ := hx
  exact ⟨B, g, e, fun I h1 h2 => h I (by omega) h2⟩

theorem weightVanishing_zero : Van w (0 : LeafSeriesFractionField m CC) n i := ⟨0, 0, by simp, by simp⟩

theorem Van_neg (hx : Van w x n i) : Van w (-x) n i := by
  obtain ⟨B, g, e, h⟩ := hx
  exact ⟨B, -g, by rw [neg_mul, e, map_neg], fun I h1 h2 => by rw [map_neg, h I h1 h2, neg_zero]⟩

theorem weightVanishing_add (hw : w 0 = 1) (hx : Van w x n i) (hy : Van w y n i) : Van w (x + y) n i := by
  rcases id hx with ⟨B, g, e, -⟩
  rcases id hy with ⟨B', g', e', -⟩
  have e1 := mul_s_pow_add_eq_X_pow_mul e B'
  have e2 := mul_s_pow_add_eq_X_pow_mul e' B
  rw [add_comm B' B] at e2
  refine ⟨B + B', _ + _, by rw [add_mul, e1, e2, map_add], fun I hI h2 => ?_⟩
  rw [map_add, (weightVanishing_iff_coeff_eq_zero hw e1).mp hx I hI h2, (weightVanishing_iff_coeff_eq_zero hw e2).mp hy I hI h2, add_zero]

theorem weightVanishing_sub (hw : w 0 = 1) (hx : Van w x n i) (hy : Van w y n i) : Van w (x - y) n i := by
  rw [sub_eq_add_neg]; exact weightVanishing_add hw hx (Van_neg hy)

theorem weightVanishing_sum {ι : Type} (hw : w 0 = 1) (s : Finset ι) (F : ι → LeafSeriesFractionField m CC) (hF : ∀ k ∈ s, Van w (F k) n i) :
    Van w (∑ k ∈ s, F k) n i :=
  Finset.sum_induction F (fun z => Van w z n i) (fun _ _ h1 h2 => weightVanishing_add hw h1 h2) weightVanishing_zero hF

theorem weightVanishing_mul (hx : Van w x n i) (hy : Van w y n' i) : Van w (x * y) (n + n') i := by
  obtain ⟨B, g, e, h⟩ := hx
  obtain ⟨B', g', e', h'⟩ := hy
  refine ⟨B + B', g * g', by rw [map_mul, ← e, ← e']; ring, fun I hI hw => ?_⟩
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hd : dg q.1 + dg q.2 = dg I := by rw [← hq, dg_map_add]
  have hwt : multiIndexWeight w q.1 + multiIndexWeight w q.2 = multiIndexWeight w I := by rw [← hq, multiIndexWeight_add]
  have hw' : multiIndexWeight w I < ((B + B' : ℕ) : ℤ) + (n + n') := hw
  push_cast at hw'
  by_cases h1 : multiIndexWeight w q.1 < B + n
  · rw [h q.1 (by omega) h1, zero_mul]
  · have h2 : multiIndexWeight w q.2 < B' + n' := by linarith
    rw [h' q.2 (by omega) h2, mul_zero]

theorem Van_monomial (w : Fin (m + 1) → ℤ) (J : Fin (m + 1) →₀ ℕ) (c : CC) (i : ℕ) :
    Van w (ik (MvPowerSeries.monomial J c : PS m CC)) (multiIndexWeight w J) i := by
  refine ⟨0, MvPowerSeries.monomial J c, by simp, fun I _ h => ?_⟩
  rw [MvPowerSeries.coeff_monomial]
  split_ifs with hI
  · subst hI
    have h' : multiIndexWeight w I < ((0 : ℕ) : ℤ) + multiIndexWeight w I := h
    simp at h'
  · rfl

theorem Van_X (w : Fin (m + 1) → ℤ) (j : Fin (m + 1)) (i : ℕ) :
    Van w (ik (MvPowerSeries.X j : PS m CC)) (w j) i := by
  have := Van_monomial w (Finsupp.single j 1) (1 : CC) i
  rw [multiIndexWeight_single] at this
  simpa [MvPowerSeries.X_def] using this

theorem boundedPoles_Van_C (w : Fin (m + 1) → ℤ) (c : CC) (i : ℕ) : Van w (ik (MvPowerSeries.C c : PS m CC)) 0 i := by
  have := Van_monomial w 0 c i
  simpa [multiIndexWeight] using this

theorem Van_one : Van w (1 : LeafSeriesFractionField m CC) 0 i := by simpa using boundedPoles_Van_C w (1 : CC) i

theorem weightVanishing_C_mul (c : CC) (hx : Van w x n i) : Van w (ik (MvPowerSeries.C c : PS m CC) * x) n i := by
  simpa using weightVanishing_mul (boundedPoles_Van_C w c i) hx

theorem Van_zpow_mul (hw : w 0 = 1) (k : ℤ) (hx : Van w x n i) : Van w (sK m CC ^ k * x) (n + k) i := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have := Van_monomial w (Finsupp.single 0 k) (1 : CC) i
    rw [multiIndexWeight_single, hw, one_mul, ← MvPowerSeries.X_pow_eq, map_pow, ← fractionCoord_eq_algebraMap_X] at this
    rw [zpow_natCast, add_comm n]; exact weightVanishing_mul this hx
  · obtain ⟨B, g, e, h⟩ := hx
    refine ⟨B + k, g, ?_, fun I h1 h2 => h I h1 (by push_cast at h2; linarith)⟩
    have := fractionCoord_ne_zero (m := m) (CC := CC)
    rw [← e, zpow_neg, zpow_natCast]; field_simp; ring

theorem Van_zpow_iff (hw : w 0 = 1) (k : ℤ) : Van w (sK m CC ^ k * x) (n + k) i ↔ Van w x n i := by
  refine ⟨fun h => ?_, Van_zpow_mul hw k⟩
  have := Van_zpow_mul hw (-k) h
  rwa [← mul_assoc, ← zpow_add₀ fractionCoord_ne_zero, neg_add_cancel, zpow_zero, one_mul, add_neg_cancel_right] at this

theorem Van_inv_mul (hw : w 0 = 1) (hx : Van w x n i) : Van w ((sK m CC)⁻¹ * x) (n - 1) i := by
  simpa [sub_eq_add_neg] using Van_zpow_mul hw (-1) hx

theorem euler_X_zero_pow (w : Fin (m + 1) → ℤ) (B : ℕ) : WeightedEulerOperator w (MvPowerSeries.X 0 ^ B : PS m CC) =
    MvPowerSeries.C ((w 0 * B : ℤ) : CC) * MvPowerSeries.X 0 ^ B := by
  ext I
  rw [coeff_seriesEuler, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
  change ((multiIndexWeight w I : ℤ) : CC) * _ = _
  split_ifs with hI
  · subst hI; rw [multiIndexWeight_single]
  · simp

theorem euler_s_pow (w : Fin (m + 1) → ℤ) (B : ℕ) :
    EulerDerivationFractionField w (sK m CC ^ B) = ik (MvPowerSeries.C ((w 0 * B : ℤ) : CC)) * sK m CC ^ B := by
  rw [fractionCoord_eq_algebraMap_X, ← map_pow, fractionEuler_toFraction, euler_X_zero_pow, map_mul]

theorem euler_mul_s_pow (w : Fin (m + 1) → ℤ) {B : ℕ} {g : PS m CC} (e : x * sK m CC ^ B = ik g) :
    EulerDerivationFractionField w x * sK m CC ^ B = ik (WeightedEulerOperator w g - MvPowerSeries.C ((w 0 * B : ℤ) : CC) * g) := by
  have h1 : EulerDerivationFractionField w (x * sK m CC ^ B) = EulerDerivationFractionField w x * sK m CC ^ B + x * EulerDerivationFractionField w (sK m CC ^ B) := by rw [fractionEuler_mul]
  rw [e, fractionEuler_toFraction, euler_s_pow] at h1
  rw [map_sub, map_mul, ← e, h1]; ring

theorem coeff_euler_sub_weight_mul (w : Fin (m + 1) → ℤ) (B : ℕ) (g : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff I (WeightedEulerOperator w g - MvPowerSeries.C ((w 0 * B : ℤ) : CC) * g) =
      ((multiIndexWeight w I - w 0 * B : ℤ) : CC) * MvPowerSeries.coeff I g := by
  rw [map_sub, coeff_seriesEuler, MvPowerSeries.coeff_C_mul]
  change ((multiIndexWeight w I : ℤ) : CC) * _ - _ = _
  push_cast; ring

theorem Van_euler (w' : Fin (m + 1) → ℤ) (hx : Van w x n i) : Van w (EulerDerivationFractionField w' x) n i := by
  obtain ⟨B, g, e, h⟩ := hx
  exact ⟨B, _, euler_mul_s_pow w' e, fun I h1 h2 => by rw [coeff_euler_sub_weight_mul, h I h1 h2, mul_zero]⟩

theorem multiIndexWeight_le_apply_zero (hw : w 0 = 1) (hneg : ∀ j : Fin m, w j.succ ≤ 0) (I : Fin (m + 1) →₀ ℕ) : multiIndexWeight w I ≤ I 0 := by
  rw [multiIndexWeight, Fin.sum_univ_succ, hw, one_mul]
  have : ∑ j : Fin m, w j.succ * (I j.succ : ℤ) ≤ 0 := Finset.sum_nonpos fun j _ => by
    have := hneg j; have : (0 : ℤ) ≤ I j.succ := by positivity
    nlinarith
  linarith

theorem sub_mul_transverseDegree_le_multiIndexWeight (hw : w 0 = 1) {b : ℕ} (hb : ∀ j : Fin m, -(b : ℤ) ≤ w j.succ) (I : Fin (m + 1) →₀ ℕ) :
    (I 0 : ℤ) - b * dg I ≤ multiIndexWeight w I := by
  rw [multiIndexWeight, Fin.sum_univ_succ, hw, one_mul]
  have : -(b : ℤ) * dg I ≤ ∑ j : Fin m, w j.succ * (I j.succ : ℤ) := by
    simp only [dg]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb j) (by positivity)
  linarith

theorem Ord_of_Van (hw : w 0 = 1) (hneg : ∀ j : Fin m, w j.succ ≤ 0) (hx : Van w x n i) : Ord x n i := by
  obtain ⟨B, g, e, h⟩ := hx
  exact ⟨B, g, e, fun I h1 h2 => h I h1 ((multiIndexWeight_le_apply_zero hw hneg I).trans_lt h2)⟩

theorem Van_of_Ord (hw : w 0 = 1) {b : ℕ} (hb : ∀ j : Fin m, -(b : ℤ) ≤ w j.succ) (hx : Ord x n i) :
    Van w x (n - b * i) i := by
  obtain ⟨B, g, e, h⟩ := hx
  refine ⟨B, g, e, fun I h1 h2 => h I h1 ?_⟩
  have h3 := sub_mul_transverseDegree_le_multiIndexWeight hw hb I
  have h4 : multiIndexWeight w I < B + (n - b * i) := h2
  have : (b : ℤ) * dg I ≤ b * i := mul_le_mul_of_nonneg_left (by exact_mod_cast h1.le) (by positivity)
  linarith

theorem exists_nat_neg_le_weight_succ (w : Fin (m + 1) → ℤ) : ∃ b : ℕ, ∀ j : Fin m, -(b : ℤ) ≤ w j.succ := by
  refine ⟨∑ j, (w j).natAbs, fun j => ?_⟩
  have := Finset.single_le_sum (f := fun j => (w j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.succ)
  omega

end
end AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
