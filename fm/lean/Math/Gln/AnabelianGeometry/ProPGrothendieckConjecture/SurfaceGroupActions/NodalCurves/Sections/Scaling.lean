import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Growth

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {p : ℕ} {h : ℕ} {C : Type} [NormedField C] [CharZero C] [Algebra SeriesGrowthTranscendence.Ab C]

theorem ringHom_map_sy₂ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (u v : Ix h → R) :
    φ (sy u v) = sy (fun i => φ (u i)) (fun i => φ (v i)) := by
  simp [sy, map_sum]

theorem sy_const_mul_left {R : Type} [CommRing R] (c : R) (u v : Ix h → R) : sy (fun i => c * u i) v = c * sy u v := by
  simp only [sy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem rescale_dd_eq_dd_smul (c : C) (α : Ix h → C) (ζ : Ix h → SeriesGrowthTranscendence.Ab) (i : Ix h) :
    PowerSeries.rescale c (dd α ζ i) = dd (c • α) ζ i := by
  rw [dd, dd, map_sub, map_one, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, growth_rescale_ex, mul_comm (α i) c]
  congr 2
  ext k
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with hk
  · simp [hk]
  · simp

theorem tr_smul_rescale (hp : p.Prime) (c : C) (α : Ix h → C) (n : ℕ) (a : Ix h → ℕ) (F : (Ix h → SeriesGrowthTranscendence.Ab) → PowerSeries C) :
    tr p (c • α) n a (fun ζ => PowerSeries.rescale c (F ζ)) = PowerSeries.rescale c (tr p α n a F) := by
  rw [tr, tr, finsum_mem_eq_finite_toFinset_sum _ (torsion_tuples_finite hp (n + 2)),
    finsum_mem_eq_finite_toFinset_sum _ (torsion_tuples_finite hp (n + 2)), map_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  simp only [map_mul, map_prod, map_pow, map_add, map_one, rescale_dd_eq_dd_smul]

theorem tr_eq_sum_ex_mul_tr_succ (hp : p.Prime) (α : Ix h → C) (n : ℕ) (a : Ix h → ℕ) (F : (Ix h → SeriesGrowthTranscendence.Ab) → PowerSeries C) :
    (((p : C) ^ 1) ^ Fintype.card (Ix h)) • tr p α n a F =
      ∑ b ∈ Fintype.piFinset fun _ : Ix h => Finset.range (p ^ 1),
        ex ((p : C) ^ (n + 2) * -∑ i, (b i : C) * α i) * tr p α (n + 1) (a + p ^ (n + 2) • b) F := by
  have h1 : ∀ b : Ix h → ℕ, ex ((p : C) ^ (n + 2) * -∑ i, (b i : C) * α i) * tr p α (n + 1) (a + p ^ (n + 2) • b) F =
      ex (∑ i, (a i : C) * α i) * ∑ ζ ∈ (torsion_tuples_finite (h := h) hp (n + 1 + 2)).toFinset,
        monomialCharacter C b (ζ ^ p ^ (n + 2)) • monomialCharacter C a ζ • F ζ := by
    intro b
    rw [tr_eq_expSeries_mul_sum hp, ← mul_assoc, ← expSeries_add₂]
    congr 1
    · congr 1
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    · refine Finset.sum_congr rfl fun ζ _ => ?_
      rw [monomialCharacter_add, smul_smul, mul_comm]
      congr 2
      simp [monomialCharacter, pow_mul]
  simp only [h1]
  rw [← Finset.mul_sum, tr_eq_expSeries_mul_sum hp, ← mul_smul_comm, Finset.sum_comm, Finset.smul_sum]
  congr 1
  have h2 : ∀ ζ ∈ (torsion_tuples_finite (h := h) hp (n + 1 + 2)).toFinset,
      ∑ b ∈ Fintype.piFinset fun _ : Ix h => Finset.range (p ^ 1), monomialCharacter C b (ζ ^ p ^ (n + 2)) • monomialCharacter C a ζ • F ζ =
      if ζ ∈ PrimePowerTorsionTuples p (n + 2) then (((p : C) ^ 1) ^ Fintype.card (Ix h)) • monomialCharacter C a ζ • F ζ else 0 := by
    intro ζ hζ
    have hζ' : ζ ∈ PrimePowerTorsionTuples p (n + 1 + 2) := by simpa using hζ
    have h3 : ζ ^ p ^ (n + 2) ∈ PrimePowerTorsionTuples p 1 := fun i => by
      rw [Pi.pow_apply, ← pow_mul, ← pow_add]; exact hζ' i
    rw [← Finset.sum_smul, sum_monomialCharacter_eq_ite 1 h3]
    by_cases hm : ζ ∈ PrimePowerTorsionTuples p (n + 2)
    · rw [if_pos hm, if_pos (show ζ ^ p ^ (n + 2) = 1 from funext hm)]
    · rw [if_neg hm, if_neg (fun e : ζ ^ p ^ (n + 2) = 1 => hm (congrFun e)), zero_smul]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ζ
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  refine ⟨fun hm => ⟨fun i => ?_, hm⟩, fun hm => hm.2⟩
  rw [show n + 1 + 2 = n + 2 + 1 from rfl, pow_succ, pow_mul, hm i, one_pow]

theorem row_smul₂ (hp : p.Prime) {α y : Ix h → C} {Φ : (Ix h → SeriesGrowthTranscendence.Ab) → Submodule C (Ix h → C)} {θ c : ℝ} {F} (u : C)
    (H : Row p α y Φ θ c F) : Row p α (u • y) Φ θ (‖u‖ * c) fun i j ζ => PowerSeries.C u * F i j ζ where
  gr i j n a k := by
    rw [tr_eq_mul_tr_of_eq_mul hp α n a (PowerSeries.C (u ^ k)) (G := F i j ^ k) (fun ζ _ => by
      simp only [Pi.pow_apply, mul_pow, map_pow]), ← PowerSeries.smul_eq_C_mul]
    have := series_bounded_smul (u ^ k) (H.gr i j n a k)
    convert this using 1
    rw [norm_pow, mul_assoc, mul_pow]; ring
  alt m ζ hζ i j := by rw [H.alt m ζ hζ i j, mul_neg]
  ker m ζ hζ i := by rw [sy_const_mul_left, H.ker m ζ hζ i, mul_zero]
  tor m ζ hζ i v hv := by
    simp only [PowerSeries.coeff_C_mul]
    rw [sy_const_mul_left, H.tor m ζ hζ i v hv, mul_zero]
  kos i j k := by linear_combination PowerSeries.C u * H.kos i j k
  one i j := by
    simp only [PowerSeries.coeff_C_mul, (H.one i j).1, (H.one i j).2, Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_zero _, by ring⟩

variable [IsUltrametricDist C]

theorem gr_rescale_inv (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {α : Ix h → C} (hα : ‖α‖ ≤ 1) (n : ℕ) {M : ℝ}
    {F : (Ix h → SeriesGrowthTranscendence.Ab) → PowerSeries C} (H : GermsBoundedOnDisc p ((p : C) • α) 1 (n + 1) M F) :
    GermsBoundedOnDisc p α 1 n ((p : ℝ) ^ Fintype.card (Ix h) * M) fun ζ => PowerSeries.rescale (p : C)⁻¹ (F ζ) := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have h0 : (p : C) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hM : 0 ≤ M := by simpa using nonneg_of_series_bounded (H 0 1)
  intro a k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using bounded_tr_one hp hn hα n a
  have h2 : Bd ((p : ℝ) ^ (n + 1)) (‖(((p : C) ^ 1) ^ Fintype.card (Ix h))⁻¹‖ * (1 * M ^ k)) (tr p ((p : C) • α) n a (F ^ k)) := by
    refine bd_unsmul (prime_pow_pow_card_ne_zero hp 1) ?_
    rw [tr_eq_sum_ex_mul_tr_succ hp]
    refine series_bounded_sum _ _ (by positivity) (by positivity) fun b _ => ?_
    refine bd_one_mul (by positivity) ?_ (H _ k)
    have := bd_ex_q hp hn (n + 1) (u := -∑ i, (b i : C) * α i) (by rw [norm_neg]; exact norm_pairing_sum_le_one hα b)
    convert this using 2
    rw [show n + 1 + 2 = n + 2 + 1 from rfl, pow_succ _ (n + 2), mul_assoc, mul_neg (p : C), Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h3 : (fun ζ => PowerSeries.rescale (p : C)⁻¹ (F ζ)) ^ k = fun ζ => PowerSeries.rescale (p : C)⁻¹ ((F ^ k) ζ) := by
    funext ζ
    simp only [Pi.pow_apply, map_pow]
  have h4 := tr_smul_rescale hp (p : C)⁻¹ ((p : C) • α) n a (F ^ k)
  rw [inv_smul_smul₀ h0] at h4
  rw [h3, h4]
  intro e
  have h5 := h2 e
  rw [norm_inv, norm_pow, pow_one, hn, inv_pow, inv_inv, one_mul] at h5
  rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, norm_inv, hn, inv_inv, one_mul, mul_pow]
  refine le_trans (le_of_eq ?_) (h5.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ h1) hk.ne') (by positivity)))
  rw [pow_succ, mul_pow]; ring

theorem row_rescale_inv (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {α y : Ix h → C} (hα : ‖α‖ ≤ 1)
    {Φ : (Ix h → SeriesGrowthTranscendence.Ab) → Submodule C (Ix h → C)} {θ c : ℝ} {F} (H : Row p ((p : C) • α) y Φ θ c F) :
    Row p α y Φ θ ((p : ℝ) ^ Fintype.card (Ix h) * (p : ℝ) ^ θ * c) fun i j ζ => PowerSeries.rescale (p : C)⁻¹ (F i j ζ) := by
  have h1 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h0 : (p : C) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hd : ∀ ζ i, PowerSeries.rescale (p : C)⁻¹ (dd ((p : C) • α) ζ i) = dd α ζ i := fun ζ i => by
    rw [rescale_dd_eq_dd_smul, inv_smul_smul₀ h0]
  refine ⟨fun i j n => ?_, fun m ζ hζ i j => ?_, fun m ζ hζ i => ?_, fun m ζ hζ i v hv => ?_, fun i j k => ?_, fun i j => ?_⟩
  · have := gr_rescale_inv hp hn hα n (H.gr i j (n + 1))
    convert this using 1
    push_cast
    rw [add_mul, one_mul, Real.rpow_add h1]; ring
  · rw [H.alt m ζ hζ i j, map_neg]
  · have := congrArg (PowerSeries.rescale (p : C)⁻¹) (H.ker m ζ hζ i)
    rw [ringHom_map_sy₂, map_zero] at this
    simpa only [hd] using this
  · simp only [PowerSeries.coeff_rescale, pow_zero, one_mul]
    exact H.tor m ζ hζ i v hv
  · have := congrArg (PowerSeries.rescale (p : C)⁻¹) (H.kos i j k)
    simpa only [map_add, map_mul, map_zero, hd] using this
  · simp only [PowerSeries.coeff_rescale, (H.one i j).1, (H.one i j).2, Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_zero _, by field_simp⟩

omit [IsUltrametricDist C] in
theorem bn_rescale_inv (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {α : Ix h → C} {B : ℝ} {n : ℕ}
    {F : Fin n → Ix h → Ix h → (Ix h → SeriesGrowthTranscendence.Ab) → PowerSeries C} (H : SmallRowsForceNearMultiple ((p : C) • α) B F) :
    SmallRowsForceNearMultiple α (p * B) fun l i j ζ => PowerSeries.rescale (p : C)⁻¹ (F l i j ζ) := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have h0 : (p : C) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  intro v δ hδ hv hF i j
  have := H (fun i => PowerSeries.rescale (p : C) (v i)) δ hδ ?_ ?_ i j
  · simp only [PowerSeries.coeff_rescale, pow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_assoc, mul_assoc, ← mul_sub, norm_mul, hn, inv_mul_le_iff₀ (by linarith)] at this
    rwa [mul_assoc]
  · have := congrArg (PowerSeries.rescale (p : C)) hv
    rw [ringHom_map_sy₂, map_zero] at this
    simpa only [rescale_dd_eq_dd_smul] using this
  · intro l i k hk
    have h2 := ringHom_map_sy₂ (PowerSeries.rescale (p : C)) (fun j => PowerSeries.rescale (p : C)⁻¹ (F l i j 1)) v
    simp only [PowerSeries.rescale_rescale, inv_mul_cancel₀ h0, PowerSeries.rescale_one, RingHom.id_apply] at h2
    rw [← h2, PowerSeries.coeff_rescale, norm_mul, norm_pow, hn]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1))).trans (hF l i k hk)
end

theorem changeOfScale_holds₂ : ChangeOfScale := by
  intro p h C _ _ _ _ hp hn α y Φ b
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  refine ⟨fun u ⟨F, H⟩ => ⟨_, row_smul₂ hp u H⟩, fun hα => ⟨fun ⟨F, H⟩ => ⟨_, _, row_rescale_inv hp hn hα H⟩,
    fun n B ⟨z, F, H, hz, hB⟩ => ⟨_, _, z, _, fun l => row_rescale_inv hp hn hα (H l), fun l i => ?_, bn_rescale_inv hp hn hB⟩⟩⟩
  refine (hz l i).trans (le_mul_of_one_le_left ((norm_nonneg _).trans (hz l i)) ?_)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (Real.one_le_rpow h1 (by norm_num))
end ProPGrothendieck.NodalCurveReduction
