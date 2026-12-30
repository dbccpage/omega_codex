import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.AlmostPurity₂ Polynomial

section V

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NormedField CC] [IsUltrametricDist CC]

theorem negLogNormValuation_zero_or (z : CC) :
    (z = 0 ∧ negLogNormValuation p CC z = ⊤) ∨
      (z ≠ 0 ∧ negLogNormValuation p CC z = (((-Real.logb p ‖z‖ : ℝ)) : WithTop ℝ)) := by
  classical
  by_cases hz : z = 0
  · left; refine ⟨hz, ?_⟩
    simp only [negLogNormValuation, AddValuation.of_apply, hz]; simp
  · right; refine ⟨hz, ?_⟩
    simp only [negLogNormValuation, AddValuation.of_apply]; simp [hz]

theorem negLogNormValuation_congr {a b : CC} (h : ‖a‖ = ‖b‖) : negLogNormValuation p CC a = negLogNormValuation p CC b := by
  rcases negLogNormValuation_zero_or (p := p) a with ⟨ha, hva⟩ | ⟨ha, hva⟩ <;>
    rcases negLogNormValuation_zero_or (p := p) b with ⟨hb, hvb⟩ | ⟨hb, hvb⟩
  · rw [hva, hvb]
  · exact absurd (by rw [← norm_eq_zero, ← h, ha, norm_zero]) hb
  · exact absurd (by rw [← norm_eq_zero, h, hb, norm_zero]) ha
  · rw [hva, hvb, h]

theorem negLogNormValuation_nonneg_iff (z : CC) : 0 ≤ negLogNormValuation p CC z ↔ ‖z‖ ≤ 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases negLogNormValuation_zero_or (p := p) z with ⟨hz, hv⟩ | ⟨hz, hv⟩
  · rw [hv, hz, norm_zero]; simp
  · rw [hv, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg,
      Real.logb_nonpos_iff hp (norm_pos_iff.mpr hz)]

theorem negLogNormValuation_lt_one {z : CC} (h : negLogNormValuation p CC z < (((1 : ℝ)) : WithTop ℝ)) :
    (p : ℝ)⁻¹ < ‖z‖ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases negLogNormValuation_zero_or (p := p) z with ⟨hz, hv⟩ | ⟨hz, hv⟩
  · rw [hv] at h; exact absurd h (not_lt.mpr le_top)
  · rw [hv, WithTop.coe_lt_coe] at h
    have h2 : (-1 : ℝ) < Real.logb p ‖z‖ := by linarith
    rw [Real.lt_logb_iff_rpow_lt hp (norm_pos_iff.mpr hz), Real.rpow_neg_one] at h2
    exact h2

end V

section K

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem FF0_le_K (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) : S.FF0 ≤ baseAdjoinAllRoots S r :=
  fun _ ha => Subfield.subset_closure (Or.inl ha)

theorem r_mem_K (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (i : Fin S.g) (n : ℕ) :
    r i n ∈ baseAdjoinAllRoots S r :=
  Subfield.subset_closure (Or.inr ⟨(i, n), rfl⟩)

theorem gaussFieldSetting_constants_le_baseField (S : gaussFieldSetting p CC) : S.C' ≤ S.FF0 := by
  intro a ha
  have : a ∈ (S.FF0 : Set CC) := by
    rw [S.FF0_eq]
    exact subset_closure (Subfield.subset_closure (Or.inl ha))
  exact this

theorem gaussFieldSetting_FF0_le_FF (S : gaussFieldSetting p CC) : S.FF0 ≤ S.FF := by
  rw [S.FF_eq]; exact fun _ ha => Subfield.subset_closure (Or.inl ha)

theorem gaussFieldSetting_x_mem_FF (S : gaussFieldSetting p CC) : S.x ∈ S.FF := by
  rw [S.FF_eq]; exact Subfield.subset_closure (Or.inr rfl)

theorem isIntegral_generator_baseAdjoinAllRoots (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) :
    IsIntegral (baseAdjoinAllRoots S r) S.x := by
  have hl : S.F ∈ Polynomial.lifts (algebraMap (baseAdjoinAllRoots S r) CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, FF0_le_K S r (S.F_coeff n).1⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl S.F_monic
  refine ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hq]
  exact S.F_root

theorem FF_le_adjoin_baseAdjoinAllRoots (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) :
    S.FF ≤ (IntermediateField.adjoin (baseAdjoinAllRoots S r) {S.x}).toSubfield := by
  rw [S.FF_eq, Subfield.closure_le]
  rintro a (ha | ha)
  · exact (IntermediateField.adjoin (baseAdjoinAllRoots S r) {S.x}).algebraMap_mem
      (⟨a, FF0_le_K S r ha⟩ : baseAdjoinAllRoots S r)
  · rw [Set.mem_singleton_iff.mp ha]
    exact IntermediateField.mem_adjoin_simple_self _ _

theorem isAlgebraic_baseAdjoinAllRoots_of_gaussField (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (s : CC)
    (hs : isAlgebraicOverSubfield S.FF s) : IsAlgebraic (baseAdjoinAllRoots S r) s := by
  obtain ⟨q, hq0, hqc, hqs⟩ := hs
  set M := IntermediateField.adjoin (baseAdjoinAllRoots S r) {S.x}
  have : FiniteDimensional (baseAdjoinAllRoots S r) M :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_generator_baseAdjoinAllRoots S r)
  have hl : q ∈ Polynomial.lifts (algebraMap M CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, FF_le_adjoin_baseAdjoinAllRoots S r (hqc n)⟩, rfl⟩
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).mp hl
  have hM : IsAlgebraic M s := by
    refine ⟨q', ?_, ?_⟩
    · rintro rfl; apply hq0; rw [← hq', Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq']; exact hqs
  exact hM.restrictScalars (baseAdjoinAllRoots S r)

theorem fixes_baseAdjoinAllRoots_of_fixes_roots (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (σ : CC ≃+* CC)
    (h0 : ∀ a ∈ S.FF0, σ a = a) (hr : ∀ i n, σ (r i n) = r i n) :
    ∀ a ∈ baseAdjoinAllRoots S r, σ a = a := by
  have hle : baseAdjoinAllRoots S r ≤ RingHom.eqLocusField σ.toRingHom (RingHom.id CC) := by
    rw [baseAdjoinAllRoots, Subfield.closure_le]
    rintro a (ha | ⟨⟨i, n⟩, rfl⟩)
    · exact h0 a ha
    · exact hr i n
  intro a ha
  exact hle ha

end K

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
