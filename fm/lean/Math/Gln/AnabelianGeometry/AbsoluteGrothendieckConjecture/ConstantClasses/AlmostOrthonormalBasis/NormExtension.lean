import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthogonalBases.Main

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice
noncomputable section

variable {T : Type} [CommRing T] {Φ : Type} [NormedField Φ] {m : ℕ}

structure NormedLatticeData (ι : T →+* Φ) (n : T → ℝ) (N : (Fin m → T) → ℝ) : Prop where
  inj : Function.Injective ι
  frac : ∀ x : Φ, ∃ a b : T, ι b ≠ 0 ∧ x = ι a / ι b
  nrm : ∀ t, ‖ι t‖ = n t
  smul : ∀ (f : T) v, N (f • v) = n f * N v
  ultra : ∀ v w, N (v + w) ≤ max (N v) (N w)
  low : ∃ c1 : ℝ, 0 < c1 ∧ ∀ v i, c1 * n (v i) ≤ N v

variable {ι : T →+* Φ} {n : T → ℝ} {N : (Fin m → T) → ℝ}

theorem normedLatticeData_exists_common_denominator (H : NormedLatticeData ι n N) (w : Fin m → Φ) :
    ∃ (d : T) (v : Fin m → T), ι d ≠ 0 ∧ ∀ i, ι (v i) = ι d * w i := by
  classical
  choose a b hb hw using fun i => H.frac (w i)
  refine ⟨∏ j, b j, fun i => a i * ∏ j ∈ Finset.univ.erase i, b j, ?_, ?_⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hb j
  · intro i
    rw [map_mul, map_prod, map_prod, hw i, ← Finset.mul_prod_erase _ (fun j => ι (b j)) (Finset.mem_univ i)]
    field_simp [hb i]

theorem normedLatticeData_norm_nonneg (H : NormedLatticeData ι n N) (v : Fin m → T) : 0 ≤ N v := by
  have h0 : N 0 = 0 := by
    have := H.smul 0 0
    rw [zero_smul, ← H.nrm, map_zero, norm_zero, zero_mul] at this
    exact this
  have h1 : N (-v) = N v := by
    have := H.smul (-1) v
    rw [neg_one_smul, ← H.nrm, map_neg, map_one, norm_neg, norm_one, one_mul] at this
    exact this
  have := H.ultra v (-v)
  rw [add_neg_cancel, h0, h1, max_self] at this
  exact this

theorem normedLatticeData_ringNorm_pos (H : NormedLatticeData ι n N) {d : T} (hd : ι d ≠ 0) : 0 < n d := by
  rw [← H.nrm]; exact norm_pos_iff.mpr hd

open Classical in
def laN (ι : T →+* Φ) (n : T → ℝ) (N : (Fin m → T) → ℝ) (w : Fin m → Φ) : ℝ :=
  if h : ∃ (d : T) (v : Fin m → T), ι d ≠ 0 ∧ ∀ i, ι (v i) = ι d * w i then
    N h.choose_spec.choose / n h.choose else 0

theorem extendedNorm_eq_div (H : NormedLatticeData ι n N) {w : Fin m → Φ} {d : T} {v : Fin m → T} (hd : ι d ≠ 0)
    (hv : ∀ i, ι (v i) = ι d * w i) : laN ι n N w = N v / n d := by
  have h : ∃ (d : T) (v : Fin m → T), ι d ≠ 0 ∧ ∀ i, ι (v i) = ι d * w i := ⟨d, v, hd, hv⟩
  rw [laN, dif_pos h]
  obtain ⟨hd0, hv0⟩ := h.choose_spec.choose_spec
  have key : h.choose • v = d • h.choose_spec.choose := by
    funext i
    apply H.inj
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hv, hv0]
    ring
  have h2 := congrArg N key
  rw [H.smul, H.smul] at h2
  have p1 := normedLatticeData_ringNorm_pos H hd
  have p2 := normedLatticeData_ringNorm_pos H hd0
  rw [div_eq_div_iff p2.ne' p1.ne']
  linarith

theorem la_ι (H : NormedLatticeData ι n N) (v : Fin m → T) : laN ι n N (fun i => ι (v i)) = N v := by
  rw [extendedNorm_eq_div H (d := 1) (v := v) (by rw [map_one]; exact one_ne_zero) (fun i => by rw [map_one, one_mul]),
    ← H.nrm, map_one, norm_one, div_one]

theorem extendedNorm_smul (H : NormedLatticeData ι n N) (x : Φ) (w : Fin m → Φ) : laN ι n N (x • w) = ‖x‖ * laN ι n N w := by
  obtain ⟨a, b, hb, rfl⟩ := H.frac x
  obtain ⟨d, v, hd, hv⟩ := normedLatticeData_exists_common_denominator H w
  have hbd : ι (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
  rw [extendedNorm_eq_div H (d := b * d) (v := a • v) hbd (fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, hv]; field_simp), extendedNorm_eq_div H hd hv,
    H.smul, ← H.nrm a, ← H.nrm (b * d), ← H.nrm d, map_mul, norm_mul, norm_div]
  have p1 : 0 < ‖ι b‖ := norm_pos_iff.mpr hb
  have p2 : 0 < ‖ι d‖ := norm_pos_iff.mpr hd
  field_simp

theorem extendedNorm_add_le_max (H : NormedLatticeData ι n N) (w w' : Fin m → Φ) :
    laN ι n N (w + w') ≤ max (laN ι n N w) (laN ι n N w') := by
  obtain ⟨d, v, hd, hv⟩ := normedLatticeData_exists_common_denominator H w
  obtain ⟨d', v', hd', hv'⟩ := normedLatticeData_exists_common_denominator H w'
  have hdd : ι (d * d') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hd hd'
  rw [extendedNorm_eq_div H (d := d * d') (v := d' • v + d • v') hdd (fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, hv, hv']; ring),
    extendedNorm_eq_div H hd hv, extendedNorm_eq_div H hd' hv']
  have p1 := normedLatticeData_ringNorm_pos H hd
  have p2 := normedLatticeData_ringNorm_pos H hd'
  have hn : n (d * d') = n d * n d' := by rw [← H.nrm, ← H.nrm, ← H.nrm, map_mul, norm_mul]
  rw [div_le_iff₀ (by rw [hn]; positivity)]
  refine (H.ultra _ _).trans (max_le ?_ ?_)
  · rw [H.smul]
    calc n d' * N v = N v / n d * n (d * d') := by rw [hn]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by rw [hn]; positivity)
  · rw [H.smul]
    calc n d * N v' = N v' / n d' * n (d * d') := by rw [hn]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by rw [hn]; positivity)

theorem exists_mul_norm_le_extendedNorm (H : NormedLatticeData ι n N) : ∃ c1 : ℝ, 0 < c1 ∧ ∀ w : Fin m → Φ, c1 * ‖w‖ ≤ laN ι n N w := by
  obtain ⟨c1, hc1, hlow⟩ := H.low
  refine ⟨c1, hc1, fun w => ?_⟩
  obtain ⟨d, v, hd, hv⟩ := normedLatticeData_exists_common_denominator H w
  rw [extendedNorm_eq_div H hd hv]
  have p1 := normedLatticeData_ringNorm_pos H hd
  have hN := normedLatticeData_norm_nonneg H v
  rw [mul_comm, ← le_div_iff₀ hc1]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hw : w i = ι (v i) / ι d := by rw [hv i]; field_simp
  rw [hw, norm_div, H.nrm, H.nrm, le_div_iff₀ hc1, div_mul_eq_mul_div, div_le_div_iff_of_pos_right p1]
  linarith [hlow v i]

end
end AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice
