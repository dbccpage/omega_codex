import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.CharacterInversion

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
section
variable {C : Type} [NormedField C] [IsUltrametricDist C]

private def Dom (r : ℝ) (f : C⟦X⟧) (j : ℕ) (x : ℝ) : Prop :=
  Bd r x f ∧ x ≤ ‖coeff j f‖ * r ^ j ∧ ∀ k < j, ‖coeff k f‖ * r ^ k < x

private theorem dom_mul {r x y : ℝ} {f g : C⟦X⟧} {i j : ℕ} (hr : 0 ≤ r) (hx : 0 < x) (hy : 0 < y)
    (hf : Dom r f i x) (hg : Dom r g j y) : Dom r (f * g) (i + j) (x * y) := by
  classical
  have key : ∀ k, ∀ z ∈ Finset.HasAntidiagonal.antidiagonal k, z.1 < i ∨ z.2 < j →
      ‖coeff z.1 f * coeff z.2 g‖ * r ^ k < x * y := by
    intro k z hz hlt
    rw [norm_coeff_mul_coeff_mul_pow r f g hz]
    rcases hlt with h1 | h1
    · exact (mul_le_mul_of_nonneg_left (hg.1 _) (by positivity)).trans_lt (mul_lt_mul_of_pos_right (hf.2.2 _ h1) hy)
    · exact (mul_le_mul_of_nonneg_right (hf.1 _) (by positivity)).trans_lt (mul_lt_mul_of_pos_left (hg.2.2 _ h1) hx)
  refine ⟨series_bounded_mul hr hf.1 hg.1, ?_, fun k hk => ?_⟩
  · have hm : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hm]
    set S := ∑ z ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), coeff z.1 f * coeff z.2 g with hS
    have h1 : ‖-S‖ * r ^ (i + j) < x * y := by
      rw [norm_neg]
      refine norm_sum_mul_lt_ultrametric _ _ (pow_nonneg hr _) (mul_pos hx hy) fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := Finset.mem_erase.1 hz
      refine key _ z hz2 ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hz2
      by_contra hc
      exact hz1 (Prod.ext (by simp only; omega) (by simp only; omega))
    by_contra hc
    have h2 := norm_add_mul_lt_ultrametric (pow_nonneg hr _) (not_le.1 hc) h1
    rw [add_neg_cancel_right, norm_coeff_mul_coeff_mul_pow r f g hm] at h2
    exact absurd (mul_le_mul hf.2.1 hg.2.1 hy.le (by positivity)) (not_le.2 h2)
  · rw [coeff_mul]
    refine norm_sum_mul_lt_ultrametric _ _ (pow_nonneg hr _) (mul_pos hx hy) fun z hz => key _ z hz ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hz
    omega

private theorem dom_pow {r x : ℝ} {f : C⟦X⟧} {i : ℕ} (hr : 0 ≤ r) (hx : 0 < x) (hf : Dom r f i x) (k : ℕ) :
    Dom r (f ^ k) (k * i) (x ^ k) := by
  induction k with
  | zero => exact ⟨by simpa using series_bounded_one, by simp, by simp⟩
  | succ k ih => rw [pow_succ, pow_succ, add_mul, one_mul]; exact dom_mul hr (pow_pos hx k) hx ih hf

omit [IsUltrametricDist C] in
private theorem dom_exists {r R B : ℝ} {f : C⟦X⟧} (hr : 0 < r) (hR : r < R) (hf : Bd R B f) (j : ℕ)
    (hj : 0 < ‖coeff j f‖ * r ^ j) : ∃ i x, Dom r f i x := by
  classical
  have hR0 : 0 < R := hr.trans hR
  have ht : Tendsto (fun k => ‖coeff k f‖ * r ^ k) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => B * (r / R) ^ k) atTop (nhds (B * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hR0).2 hR)).const_mul B
    rw [mul_zero] at h1
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) h1
    calc ‖coeff k f‖ * r ^ k = (‖coeff k f‖ * R ^ k) * (r / R) ^ k := by rw [div_pow]; field_simp
      _ ≤ B * (r / R) ^ k := mul_le_mul_of_nonneg_right (hf k) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hj))
  have hjN : j ∈ Finset.range N := Finset.mem_range.2 (not_le.1 fun h => lt_irrefl _ (hN j h))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.range N) (fun k => ‖coeff k f‖ * r ^ k) ⟨j, hjN⟩
  have hex : ∃ k, ‖coeff i f‖ * r ^ i ≤ ‖coeff k f‖ * r ^ k := ⟨i, le_rfl⟩
  refine ⟨Nat.find hex, ‖coeff i f‖ * r ^ i, fun k => ?_, Nat.find_spec hex, fun k hk => not_le.1 (Nat.find_min hex hk)⟩
  by_cases hk : k < N
  · exact hi k (Finset.mem_range.2 hk)
  · exact (hN k (not_lt.1 hk)).le.trans (hi j hjN)

theorem series_bounded_of_pow {R L M : ℝ} {f : C⟦X⟧} (hR : 0 < R) (hM : 0 ≤ M) (H : ∀ k, Bd R (L * M ^ k) (f ^ k)) : Bd R M f := by
  have h1 : ∀ r, 0 < r → r < R → Bd r M f := by
    intro r hr hrR j
    by_contra hc
    have hc := not_le.1 hc
    obtain ⟨i, x, hD⟩ := dom_exists hr hrR (by simpa using H 1) j (hM.trans_lt hc)
    have hx : M < x := hc.trans_le (hD.1 j)
    have hx0 : 0 < x := hM.trans_lt hx
    have h2 : ∀ k, 1 ≤ L * (M / x) ^ k := fun k => by
      have := (dom_pow hr.le hx0 hD k).2.1.trans (series_bounded_mono (H k) hr.le hrR.le le_rfl _)
      rw [div_pow, ← mul_div_assoc]
      exact (one_le_div (pow_pos hx0 k)).2 this
    have h3 : Tendsto (fun k : ℕ => L * (M / x) ^ k) atTop (nhds (L * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hx0).2 hx)).const_mul L
    have := ge_of_tendsto' h3 h2
    norm_num at this
  intro j
  have hc : Continuous fun t : ℝ => ‖coeff j f‖ * t ^ j := by fun_prop
  refine le_of_tendsto ((hc.tendsto R).mono_left (nhdsWithin_le_nhds (s := Set.Iio R))) ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr using h1 r hr.1 hr.2 j
end

section
variable {p : ℕ} {h : ℕ} {C : Type} [NormedField C] [CharZero C] [Algebra Ab C]

theorem tr_eq_mul_tr_of_eq_mul (hp : p.Prime) (α : Ix h → C) (n : ℕ) (a : Ix h → ℕ) (c : C⟦X⟧) {F G : (Ix h → Ab) → C⟦X⟧}
    (H : ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), F ζ = c * G ζ) : tr p α n a F = c * tr p α n a G := by
  rw [tr_eq_expSeries_mul_sum hp, tr_eq_expSeries_mul_sum hp, mul_left_comm, Finset.mul_sum (f := fun ζ => monomialCharacter C a ζ • G ζ)]
  congr 1
  refine Finset.sum_congr rfl fun ζ hζ => ?_
  rw [H ζ (by simpa using hζ), mul_smul_comm]

theorem tr_sub₂ (hp : p.Prime) (α : Ix h → C) (n : ℕ) (a : Ix h → ℕ) (F G : (Ix h → Ab) → C⟦X⟧) :
    tr p α n a (F - G) = tr p α n a F - tr p α n a G := by
  simp only [tr_eq_expSeries_mul_sum hp, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, mul_sub]

theorem tr_dd_add_one_mul (α : Ix h → C) (n : ℕ) (a : Ix h → ℕ) (i : Ix h) (G : (Ix h → Ab) → C⟦X⟧) :
    tr p α n a (fun ζ => (dd α ζ i + 1) * G ζ) = tr p α n (a + Pi.single i 1) G := by
  unfold tr
  refine finsum_congr fun ζ => finsum_congr fun _ => ?_
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

omit [Algebra Ab C] in
theorem expSeries_neg_mul (u : C) : ex (-u) * ex u = 1 := by rw [← expSeries_add₂, neg_add_cancel, expSeries_zero₃]

theorem character_sum_eq_expSeries_mul_tr (hp : p.Prime) (α : Ix h → C) (n : ℕ) (a : Ix h → ℕ) (F : (Ix h → Ab) → C⟦X⟧) :
    ∑ ζ ∈ (torsion_tuples_finite (h := h) hp (n + 2)).toFinset, monomialCharacter C a ζ • F ζ = ex (-∑ i, (a i : C) * α i) * tr p α n a F := by
  rw [tr_eq_expSeries_mul_sum hp, ← mul_assoc, expSeries_neg_mul, one_mul]

omit [CharZero C] [Algebra Ab C] in
theorem pairing_sum_add_pow_sub_one_smul (hp : p.Prime) (α : Ix h → C) (m : ℕ) (a b : Ix h → ℕ) :
    ∑ i, ((a + (p ^ m - 1) • b) i : C) * α i = ∑ i, (a i : C) * α i + ((p : C) ^ m - 1) * ∑ i, (b i : C) * α i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (pow_pos hp.pos m)]
  push_cast
  ring

theorem tr_rescale_inv (hp : p.Prime) (α : Ix h → C) (n : ℕ) (a : Ix h → ℕ) (F : (Ix h → Ab) → C⟦X⟧) :
    tr p α n a (fun ζ => rescale (-1) (F ζ⁻¹)) =
      rescale (-1) (ex ((p : C) ^ (n + 2) * -∑ i, (a i : C) * α i) * tr p α n (0 + (p ^ (n + 2) - 1) • a) F) := by
  rw [tr_eq_expSeries_mul_sum hp, tr_eq_expSeries_mul_sum hp, ← mul_assoc, ← expSeries_add₂, pairing_sum_add_pow_sub_one_smul hp, map_mul, growth_rescale_ex, map_sum]
  congr 1
  · congr 1; simp; ring
  · refine Finset.sum_nbij' (·⁻¹) (·⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro ζ hζ; simpa using torsion_tuple_inv_mem (by simpa using hζ)
    · intro ζ hζ; simpa using torsion_tuple_inv_mem (by simpa using hζ)
    · intro ζ _; simp
    · intro ζ _; simp
    · intro ζ hζ
      rw [zero_add, ← monomialCharacter_inv₂ hp a (torsion_tuple_inv_mem (by simpa using hζ)), inv_inv]
      ext k
      simp only [coeff_smul, coeff_rescale, smul_eq_mul]
      ring

theorem tr_mul_eq_convolution (hp : p.Prime) (α : Ix h → C) (n : ℕ) (a : Ix h → ℕ) (F G : (Ix h → Ab) → C⟦X⟧) :
    (((p : C) ^ (n + 2)) ^ Fintype.card (Ix h)) • tr p α n a (F * G) =
      ∑ b ∈ Fintype.piFinset fun _ : Ix h => Finset.range (p ^ (n + 2)),
        ex ((p : C) ^ (n + 2) * -∑ i, (b i : C) * α i) * (tr p α n b F * tr p α n (a + (p ^ (n + 2) - 1) • b) G) := by
  rw [tr_eq_expSeries_mul_sum hp, ← mul_smul_comm, Finset.smul_sum]
  have h1 : ∀ ζ ∈ (torsion_tuples_finite (h := h) hp (n + 2)).toFinset,
      (((p : C) ^ (n + 2)) ^ Fintype.card (Ix h)) • monomialCharacter C a ζ • (F * G) ζ =
      ∑ b ∈ Fintype.piFinset fun _ : Ix h => Finset.range (p ^ (n + 2)),
        (∑ η ∈ (torsion_tuples_finite (h := h) hp (n + 2)).toFinset, monomialCharacter C b η • F η) *
          monomialCharacter C (a + (p ^ (n + 2) - 1) • b) ζ • G ζ := by
    intro ζ hζ
    have hζ' : ζ ∈ PrimePowerTorsionTuples p (n + 2) := by simpa using hζ
    rw [smul_comm, Pi.mul_apply, ← smul_mul_assoc, finite_fourier_inversion_torsion hp _ F hζ', Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [monomialCharacter_add, monomialCharacter_inv₂ hp b hζ', smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, tr_eq_expSeries_mul_sum hp, tr_eq_expSeries_mul_sum hp, pairing_sum_add_pow_sub_one_smul hp, mul_mul_mul_comm, ← mul_assoc (ex _) (ex _ * ex _),
    ← expSeries_add₂, ← expSeries_add₂]
  congr 2
  ring
end
end ProPGrothendieck.SeriesGrowthTranscendence
