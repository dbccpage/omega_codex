import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial
noncomputable section

variable {CC : Type} [NormedField CC] [CharZero CC] (K : Subfield CC)

theorem exists_map_eq_of_coeff_mem_subfield (q : CC[X]) (hq : ∀ n, q.coeff n ∈ K) :
    ∃ q' : K[X], q'.map (algebraMap K CC) = q := by
  have h : q ∈ Polynomial.lifts (algebraMap K CC) :=
    (lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hq n⟩, rfl⟩
  exact (mem_lifts q).1 h

theorem range_algebraMap_subfield : Set.range (algebraMap K CC) = (K : Set CC) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact z.2
  · intro hy
    exact ⟨⟨y, hy⟩, rfl⟩

theorem isIntegral_of_isAlgebraicOverSubfield {s : CC} (h : isAlgebraicOverSubfield K s) : IsIntegral K s := by
  obtain ⟨q, hq0, hqK, hqs⟩ := h
  obtain ⟨q', rfl⟩ := exists_map_eq_of_coeff_mem_subfield K q hqK
  refine IsAlgebraic.isIntegral ⟨q', ?_, ?_⟩
  · rintro rfl
    exact hq0 (Polynomial.map_zero _)
  · rw [aeval_def, eval₂_eq_eval_map]
    exact hqs

theorem isAlgebraicOverSubfield_of_isIntegral {s : CC} (h : IsIntegral K s) : isAlgebraicOverSubfield K s := by
  refine ⟨(minpoly K s).map (algebraMap K CC), (Polynomial.map_ne_zero (minpoly.ne_zero h)),
    fun n => ?_, ?_⟩
  · rw [coeff_map]
    exact ((minpoly K s).coeff n).2
  · rw [eval_map, ← aeval_def]
    exact minpoly.aeval K s

theorem isAlgebraicOverSubfield_mono {H : Subfield CC} (hH : H ≤ K) {s : CC} (h : isAlgebraicOverSubfield H s) : isAlgebraicOverSubfield K s := by
  obtain ⟨q, h0, h1, h2⟩ := h
  exact ⟨q, h0, fun n => hH (h1 n), h2⟩

theorem mem_subfield_closure_of_mem_adjoin {T : Set CC} {x : CC} (h : x ∈ IntermediateField.adjoin K T) :
    x ∈ Subfield.closure ((K : Set CC) ∪ T) := by
  have h' : x ∈ (IntermediateField.adjoin K T).toSubfield := h
  rwa [IntermediateField.adjoin_toSubfield, range_algebraMap_subfield] at h'

theorem exists_small_prime_pow_in_subfield (p : ℕ) [Fact p.Prime] (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (B : ℝ) (hB : 0 < B) :
    ∃ (N : ℕ) (c : K), algebraMap K CC c = (p : CC) ^ N ∧ c ≠ 0 ∧ ‖algebraMap K CC c‖ ≤ 1 ∧
      B * ‖algebraMap K CC c‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hpos : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hB) hlt
  have hp0 : (p : K) ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap K CC) h0
    rw [map_natCast, map_zero] at h1
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h1
  refine ⟨N, (p : K) ^ N, by rw [map_pow, map_natCast], pow_ne_zero _ hp0, ?_, ?_⟩
  · rw [map_pow, map_natCast, norm_pow, hp]
    exact pow_le_one₀ hpos hlt.le
  · rw [map_pow, map_natCast, norm_pow, hp]
    calc B * (p : ℝ)⁻¹ ^ N < B * B⁻¹ := mul_lt_mul_of_pos_left hN hB
      _ = 1 := mul_inv_cancel₀ hB.ne'

end
end AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
