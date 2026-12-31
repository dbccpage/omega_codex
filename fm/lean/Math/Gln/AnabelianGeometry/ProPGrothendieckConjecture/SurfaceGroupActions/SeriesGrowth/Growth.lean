import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.DominantCoefficient

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
section
variable {p : ℕ} {h : ℕ} {C : Type} [NormedField C] [IsUltrametricDist C] [CharZero C] [Algebra Ab C]

omit [IsUltrametricDist C] [CharZero C] [Algebra Ab C] in
theorem bd_unsmul {r M : ℝ} {c : C} (hc : c ≠ 0) {f : C⟦X⟧} (H : Bd r M (c • f)) : Bd r (‖c⁻¹‖ * M) f := by
  have := series_bounded_smul c⁻¹ H
  rwa [inv_smul_smul₀ hc] at this

theorem bounded_tr_one (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {α : Ix h → C} (hα : ‖α‖ ≤ 1) (n : ℕ) (a : Ix h → ℕ) :
    Bd (p ^ n : ℝ) 1 (tr p α n a 1) := by
  rw [tr_eq_expSeries_mul_sum hp]
  by_cases hd : ∀ i, p ^ (n + 2) ∣ a i
  · choose b hb using hd
    have : ∑ i, (a i : C) * α i = (p : C) ^ (n + 2) * ∑ i, (b i : C) * α i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb i]; push_cast; ring
    rw [this]
    refine bd_one_mul (by positivity) (bd_ex_q hp hn n (norm_pairing_sum_le_one hα b)) ?_
    refine series_bounded_sum _ _ (by positivity) zero_le_one fun ζ hζ => ?_
    exact bd_smul_le (norm_monomialCharacter hp a (by simpa using hζ)).le series_bounded_one
  · obtain ⟨i, hi⟩ := not_forall.1 hd
    simp only [Pi.one_apply]
    rw [← Finset.sum_smul, orth_to hp _ a i hi, zero_smul, mul_zero]
    exact series_bounded_zero zero_le_one

theorem gr_dd_of_norm_le_one (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {α : Ix h → C} (hα : ‖α‖ ≤ 1) (n : ℕ) (i : Ix h) :
    GermsBoundedOnDisc p α 1 n 1 (dd α · i) := by
  intro a k
  rw [one_pow, one_mul]
  induction k generalizing a with
  | zero => rw [pow_zero]; exact bounded_tr_one hp hn hα n a
  | succ k ih =>
    have : (fun ζ => dd α ζ i) ^ (k + 1) =
        (fun ζ => (dd α ζ i + 1) * ((fun ζ => dd α ζ i) ^ k) ζ) - (fun ζ => dd α ζ i) ^ k := by
      funext ζ
      simp only [Pi.pow_apply, Pi.sub_apply]
      ring
    rw [this, tr_sub₂ hp, tr_dd_add_one_mul]
    exact series_bounded_sub (by positivity) (ih _) (ih _)

omit [IsUltrametricDist C] [Algebra Ab C] in
theorem prime_pow_pow_card_ne_zero (hp : p.Prime) (m : ℕ) : ((p : C) ^ m) ^ Fintype.card (Ix h) ≠ 0 :=
  pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))

theorem bounded_germ_of_mem_torsion (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {α : Ix h → C} (hα : ‖α‖ ≤ 1) (n : ℕ) {B : ℝ}
    {F : (Ix h → Ab) → C⟦X⟧} (H : ∀ a, Bd (p ^ n : ℝ) B (tr p α n a F)) {ζ : Ix h → Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p (n + 2)) :
    Bd (p ^ 2 : ℝ)⁻¹ (‖(((p : C) ^ (n + 2)) ^ Fintype.card (Ix h))⁻¹‖ * B) (F ζ) := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  refine bd_unsmul (prime_pow_pow_card_ne_zero hp _) ?_
  rw [finite_fourier_inversion_torsion hp _ F hζ]
  refine series_bounded_sum _ _ (by positivity) (nonneg_of_series_bounded (H 0)) fun b _ => ?_
  refine bd_smul_le (norm_monomialCharacter hp b (torsion_tuple_inv_mem hζ)).le ?_
  rw [character_sum_eq_expSeries_mul_tr hp α]
  refine bd_one_mul (by positivity) (bd_ex_small hp hn (by rw [norm_neg]; exact norm_pairing_sum_le_one hα b)) ?_
  exact series_bounded_mono (H b) (by positivity) ((inv_le_one_of_one_le₀ (one_le_pow₀ h1)).trans (one_le_pow₀ h1)) le_rfl

theorem bounded_tr_mul (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {α : Ix h → C} (hα : ‖α‖ ≤ 1) (n : ℕ) {B B' : ℝ}
    {F G : (Ix h → Ab) → C⟦X⟧} (H : ∀ a, Bd (p ^ n : ℝ) B (tr p α n a F)) (H' : ∀ a, Bd (p ^ n : ℝ) B' (tr p α n a G))
    (a : Ix h → ℕ) : Bd (p ^ n : ℝ) (‖(((p : C) ^ (n + 2)) ^ Fintype.card (Ix h))⁻¹‖ * (B * B')) (tr p α n a (F * G)) := by
  refine bd_unsmul (prime_pow_pow_card_ne_zero hp _) ?_
  rw [tr_mul_eq_convolution hp]
  refine series_bounded_sum _ _ (by positivity) (mul_nonneg (nonneg_of_series_bounded (H 0)) (nonneg_of_series_bounded (H' 0))) fun b _ => ?_
  exact bd_one_mul (by positivity) (bd_ex_q hp hn n (by rw [norm_neg]; exact norm_pairing_sum_le_one hα b))
    (series_bounded_mul (by positivity) (H _) (H' _))
end

theorem growthClosure_holds : GrowthClosure := by
  intro p h C _ _ _ _ hp hn α n hα
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨gr_dd_of_norm_le_one hp hn hα n, fun L M F hM H => ⟨fun ζ hζ => ?_, fun a k => ?_, fun e G hG a k => ?_, fun L' M' F' hM' H' => ?_⟩⟩
  · refine series_bounded_of_pow (L := ‖(((p : C) ^ (n + 2)) ^ Fintype.card (Ix h))⁻¹‖ * L) (by positivity) hM fun k => ?_
    rw [mul_assoc]
    exact bounded_germ_of_mem_torsion hp hn hα n (fun a => H a k) hζ
  · have : (fun ζ => rescale (-1) (F ζ⁻¹)) ^ k = fun ζ => rescale (-1) ((F ^ k) ζ⁻¹) := by
      funext ζ
      simp only [Pi.pow_apply, map_pow]
    rw [this, tr_rescale_inv hp]
    exact bd_rescale_neg (bd_one_mul (by positivity)
      (bd_ex_q hp hn n (by rw [norm_neg]; exact norm_pairing_sum_le_one hα a)) (H _ k))
  · have h1 := H a k
    rw [tr_eq_mul_tr_of_eq_mul hp α n a (X ^ (e * k)) (G := G ^ k) (fun ζ hζ => by
      rw [Pi.pow_apply, Pi.pow_apply, hG ζ hζ, mul_pow, pow_mul])] at h1
    have h2 := series_bounded_of_X_pow_mul (by positivity) _ h1
    convert h2 using 1
    rw [div_pow, ← pow_mul, ← pow_mul, mul_assoc, mul_div_assoc]
  · set N := ‖(((p : C) ^ (n + 2)) ^ Fintype.card (Ix h))⁻¹‖ with hN
    have hL : 0 ≤ L := by simpa using nonneg_of_series_bounded (H 0 0)
    have hL' : 0 ≤ L' := by simpa using nonneg_of_series_bounded (H' 0 0)
    have hN0 : 0 ≤ N := norm_nonneg _
    have key : ∀ i j a, Bd (p ^ n : ℝ) (N * L * L' * (M ^ i * M' ^ j)) (tr p α n a (F ^ i * F' ^ j)) := fun i j a => by
      convert bounded_tr_mul hp hn hα n (fun a => H a i) (fun a => H' a j) a using 1
      ring
    refine ⟨N * L * L', fun a k => ?_, fun a k => ?_⟩
    · rw [mul_pow, mul_pow]
      exact key k k a
    · have h1 : ∀ k i j, Bd (p ^ n : ℝ) (N * L * L' * max M M' ^ (i + j + k)) (tr p α n a (F ^ i * F' ^ j * (F - F') ^ k)) := by
        intro k
        induction k with
        | zero =>
          intro i j
          rw [pow_zero, mul_one, add_zero, pow_add]
          refine series_bounded_mono (key i j a) (by positivity) le_rfl ?_
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        | succ k ih =>
          intro i j
          have : F ^ i * F' ^ j * (F - F') ^ (k + 1) =
              F ^ (i + 1) * F' ^ j * (F - F') ^ k - F ^ i * F' ^ (j + 1) * (F - F') ^ k := by ring
          rw [this, tr_sub₂ hp]
          refine series_bounded_sub (by positivity) ?_ ?_
          · convert ih (i + 1) j using 3
            ring
          · convert ih i (j + 1) using 3
            ring
      simpa using h1 k 0 0
end ProPGrothendieck.SeriesGrowthTranscendence
