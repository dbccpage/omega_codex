import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Defs
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
open NumberField IsDedekindDomain MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
theorem one_lt_residueCard₇ : 1 < qv v := by
  unfold qv; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
theorem two_le_residueCard₃ : 2 ≤ qv v := by
  unfold qv; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
theorem residueCard_pos₃ : 0 < qv v := one_pos.trans (one_lt_residueCard₇ v)
theorem residueCard_ne_zero₄ : qv v ≠ 0 := (residueCard_pos₃ v).ne'
theorem residueCard_eq_card_quotient₂ : qv v = Nat.card (𝓞 F ⧸ v.asIdeal) := by
  unfold qv; rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
theorem norm_of_val {x : Fv F v} {k : ℤ} (h : Valued.v x = WithZero.exp k) : ‖x‖ = qv v ^ k := by
  rw [FinitePlace.norm_def, h, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp [qv, WithZero.exp]
variable {v} in
theorem exists_norm_zpow {x : Fv F v} (hx : x ≠ 0) : ∃ k : ℤ, ‖x‖ = qv v ^ k :=
  ⟨_, norm_of_val v (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
theorem norm_unif : ‖(unif v).val‖ = (qv v)⁻¹ := by
  have : ∃ x : (Fv F v)ˣ, ‖x.val‖ = (qv v)⁻¹ := by
    obtain ⟨x, hx⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp (-1))
    have h := norm_of_val v hx
    rw [zpow_neg_one] at h
    exact ⟨Units.mk0 x (norm_pos_iff.1 (h ▸ inv_pos.2 (residueCard_pos₃ v))), h⟩
  exact Classical.epsilon_spec this
theorem norm_unif_zpow (k : ℤ) : ‖(unif v ^ k).val‖ = qv v ^ (-k) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif, inv_zpow']
variable {v}
theorem exists_unif_zpow (x : (Fv F v)ˣ) :
    ∃ (k : ℤ) (u : (Fv F v)ˣ), ‖u.val‖ = 1 ∧ x = unif v ^ k * u := by
  obtain ⟨k, hk⟩ := exists_norm_zpow x.ne_zero
  refine ⟨-k, unif v ^ k * x, ?_, by group⟩
  rw [Units.val_mul, norm_mul, norm_unif_zpow, hk, ← zpow_add₀ (residueCard_ne_zero₄ v)]; simp
theorem norm_lt_zpow_iff (x : Fv F v) (k : ℤ) : ‖x‖ < qv v ^ (k + 1) ↔ ‖x‖ ≤ qv v ^ k := by
  by_cases hx : x = 0
  · simp [hx, zpow_pos (residueCard_pos₃ v), (zpow_pos (residueCard_pos₃ v) _).le]
  obtain ⟨j, hj⟩ := exists_norm_zpow hx
  rw [hj, zpow_lt_zpow_iff_right₀ (one_lt_residueCard₇ v), zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)]; omega
theorem norm_lt_one_iff (x : Fv F v) : ‖x‖ < 1 ↔ ‖x‖ ≤ (qv v)⁻¹ := by
  simpa using norm_lt_zpow_iff x (-1)
theorem one_lt_norm_iff (x : Fv F v) : 1 < ‖x‖ ↔ qv v ≤ ‖x‖ := by
  rw [← not_le, ← not_lt]; simpa using (norm_lt_zpow_iff x 0).not.symm
theorem mem_int_iff (x : Fv F v) : x ∈ v.adicCompletionIntegers F ↔ ‖x‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valued.toNormedField.norm_le_one_iff]
theorem norm_add_le_of_le_local {x y : Fv F v} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
theorem norm_sub_le_of_le_local {x y : Fv F v} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le_local hx (by rwa [norm_neg])
theorem norm_add_lt_of_lt_local {x y : Fv F v} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
theorem norm_sum_le_of_le_local {ι : Type*} (s : Finset ι) (f : ι → Fv F v) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr h
theorem norm_toCompletion_integer_le_one (a : 𝓞 F) : ‖toV v (a : F)‖ ≤ 1 := FinitePlace.norm_le_one F v a
theorem norm_toCompletion_lt_one_iff₂ (a : 𝓞 F) : ‖toV v (a : F)‖ < 1 ↔ a ∈ v.asIdeal :=
  FinitePlace.norm_lt_one_iff_mem F v a
variable (v)
instance localField_nontriviallyNormedField : NontriviallyNormedField (Fv F v) where
  non_trivial := ⟨(unif v ^ (-1 : ℤ)).val, by rw [norm_unif_zpow]; simpa using one_lt_residueCard₇ v⟩
instance fvBorel : BorelSpace (Fv F v) := ⟨rfl⟩
theorem denseRange_toCompletion₃ : DenseRange (toV v) := HeightOneSpectrum.denseRange_algebraMap F v
variable {v}
theorem exists_int_approx {x : Fv F v} (hx : ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : 𝓞 F, ‖x - toV v (a : F)‖ < ε := by
  obtain ⟨y, hy⟩ := (denseRange_toCompletion₃ v).exists_dist_lt x (lt_min hε one_pos)
  rw [dist_eq_norm, lt_min_iff] at hy
  have h1 : ‖toV v y‖ ≤ 1 := by simpa using norm_sub_le_of_le_local hx hy.2.le
  have h2 : v.valuation F y ≤ 1 := by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (mem_int_iff _).2 h1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v))
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer v h2
    (Units.mk0 (WithZero.exp (-k : ℤ)) WithZero.exp_ne_zero)
  refine ⟨a, ?_⟩
  have h3 : ‖toV v y - toV v (a : F)‖ < ε := by
    rw [norm_sub_rev, ← map_sub]
    by_cases h0 : toV v ((a : F) - y) = 0
    · rwa [h0, norm_zero]
    have e := (WithZero.exp_log ((Valuation.ne_zero_iff (Valued.v)).2 h0)).symm
    rw [norm_of_val v e]
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at ha
    have ha' : Valued.v (toV v ((a : F) - y)) < WithZero.exp (-k : ℤ) := ha
    rw [e, WithZero.exp_lt_exp] at ha'
    refine lt_trans ((zpow_lt_zpow_iff_right₀ (one_lt_residueCard₇ v)).2 ha') ?_
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  simpa using norm_add_lt_of_lt_local hy.1 h3
variable (v)
theorem exists_reps : ∃ R : Finset (Fv F v), (R.card : ℝ) = qv v ∧ (∀ r ∈ R, ‖r‖ ≤ 1) ∧
    (∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ < 1 → r = r') ∧ ∀ x, ‖x‖ ≤ 1 → ∃ r ∈ R, ‖x - r‖ < 1 := by
  classical
  have : Finite (𝓞 F ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let f : (𝓞 F ⧸ v.asIdeal) → Fv F v := fun c => toV v ((Quotient.out c : 𝓞 F) : F)
  have key : ∀ (a : 𝓞 F) c, ‖toV v (a : F) - f c‖ < 1 ↔ Ideal.Quotient.mk _ a = c := fun a c => by
    have e : ((a - Quotient.out c : 𝓞 F) : F) = (a : F) - ((Quotient.out c : 𝓞 F) : F) := by simp
    rw [← map_sub, ← e, norm_toCompletion_lt_one_iff₂, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
  have inj : ∀ c c', ‖f c - f c'‖ < 1 → c = c' := fun c c' h => by
    rw [← (key _ _).1 h, Ideal.Quotient.mk_out]
  refine ⟨Finset.univ.image f, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [Finset.card_image_of_injective _ fun c c' h => inj c c' (by simp [h]), residueCard_eq_card_quotient₂]; simp
  · simp only [Finset.mem_image]; rintro _ ⟨c, -, rfl⟩; exact norm_toCompletion_integer_le_one _
  · simp only [Finset.mem_image]; rintro _ ⟨c, -, rfl⟩ _ ⟨c', -, rfl⟩ h; rw [inj c c' h]
  · obtain ⟨a, ha⟩ := exists_int_approx hx one_pos
    refine ⟨f (Ideal.Quotient.mk _ a), by simp, ?_⟩
    simpa using norm_add_lt_of_lt_local ha ((key a _).2 rfl)
theorem isCompact_int : IsCompact {x : Fv F v | ‖x‖ ≤ 1} := by
  classical
  obtain ⟨R, -, hR, -, h⟩ := exists_reps v
  have key : ∀ k : ℕ, ∃ T : Finset (Fv F v), ∀ x, ‖x‖ ≤ 1 → ∃ t ∈ T, ‖x - t‖ ≤ (qv v)⁻¹ ^ k := by
    intro k
    induction k with
    | zero => exact ⟨{0}, fun x hx => ⟨0, by simp, by rwa [sub_zero, pow_zero]⟩⟩
    | succ k ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨(R ×ˢ T).image fun p => p.1 + (unif v).val * p.2, fun x hx => ?_⟩
      obtain ⟨r, hr, h1⟩ := h x hx
      rw [norm_lt_one_iff] at h1
      obtain ⟨t, ht, h2⟩ := hT (((unif v)⁻¹).val * (x - r)) (by
        rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_unif, inv_inv]
        exact (mul_le_mul_of_nonneg_left h1 (residueCard_pos₃ v).le).trans_eq (mul_inv_cancel₀ (residueCard_ne_zero₄ v)))
      refine ⟨_, Finset.mem_image.2 ⟨(r, t), by simp [hr, ht], rfl⟩, ?_⟩
      have e : x - (r + (unif v).val * t) = (unif v).val * (((unif v)⁻¹).val * (x - r) - t) := by
        rw [mul_sub, Units.mul_inv_cancel_left]; ring
      rw [e, norm_mul, norm_unif, pow_succ']
      exact mul_le_mul_of_nonneg_left h2 (inv_pos.2 (residueCard_pos₃ v)).le
  refine TotallyBounded.isCompact_of_isClosed ?_ (isClosed_le continuous_norm continuous_const)
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v))
  obtain ⟨T, hT⟩ := key k
  refine ⟨T, T.finite_toSet, fun x hx => ?_⟩
  obtain ⟨t, ht, h1⟩ := hT x hx
  simp only [Set.mem_iUnion]
  exact ⟨t, ht, by rw [Metric.mem_ball, dist_eq_norm]; exact h1.trans_lt hk⟩
theorem isClopen_ball (r : ℝ) (hr : r ≠ 0) : IsClopen {x : Fv F v | ‖x‖ ≤ r} := by
  have := IsUltrametricDist.isClopen_closedBall (0 : Fv F v) hr
  convert this using 1; ext; simp
theorem isOpen_int : IsOpen {x : Fv F v | ‖x‖ ≤ 1} := (isClopen_ball v 1 one_ne_zero).isOpen
theorem isClopen_sphere (r : ℝ) (hr : r ≠ 0) : IsClopen {x : Fv F v | ‖x‖ = r} := by
  have := IsUltrametricDist.isClopen_sphere (0 : Fv F v) hr
  convert this using 1; ext; simp
instance fvProper : ProperSpace (Fv F v) := by
  have : LocallyCompactSpace (Fv F v) := (isCompact_int v).locallyCompactSpace_of_mem_nhds_of_addGroup
    (x := 0) ((isOpen_int v).mem_nhds (by simp))
  exact .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
example : IsUltrametricDist (Fv F v) := inferInstance
example : SecondCountableTopology (Fv F v) := inferInstance
instance localField_charZero : CharZero (Fv F v) := charZero_of_injective_algebraMap (algebraMap F _).injective
theorem summable_residueCard_rpow_neg₂ {σ : ℝ} (hσ : 1 < σ) : Summable fun v : Pl F => qv v ^ (-σ) :=
  (DirichletSeriesPositivity.ideal_summable F hσ).comp_injective (i := fun v : Pl F => v.asIdeal)
    fun _ _ h => HeightOneSpectrum.ext h
theorem summable_residueCard_rpow_neg_subtype (p : Pl F → Prop) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun v : {v // p v} => qv v.1 ^ (-σ) := (summable_residueCard_rpow_neg₂ hσ).subtype _
theorem tendsto_residueCard_cofinite_atTop : Tendsto (qv : Pl F → ℝ) cofinite atTop := by
  have h := (summable_residueCard_rpow_neg₂ (F := F) one_lt_two).tendsto_cofinite_zero
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos :
    0 < max b 1) (-2)))] with v hv
  by_contra hb
  exact absurd hv (not_lt.2 (Real.rpow_le_rpow_of_nonpos (residueCard_pos₃ v)
    ((not_le.1 hb).le.trans (le_max_left _ _)) (by norm_num)))
end SymplecticTransfer
