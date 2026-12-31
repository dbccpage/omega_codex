import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.PolydiscBundle

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G]

def shiftedCoeffLowerSum (m k : ℕ) (δ : C') (c : ℕ → MvPowerSeries (Fin g) C') :
    MvPowerSeries (Fin g) C' :=
  ∑ j ∈ Finset.range k, MvPowerSeries.C (((m - j).choose (k - j) : C') * δ ^ (k - j)) * c j

theorem ringAction_C_eq_C_actC (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (hsemi : ∀ σ a f, act σ (MvPowerSeries.C a * f) = MvPowerSeries.C (actC σ a) * act σ f)
    (σ : G) (a : C') : act σ (MvPowerSeries.C a) = MvPowerSeries.C (actC σ a) := by
  have h := hsemi σ a 1
  rw [mul_one, map_one, mul_one] at h
  exact h

theorem shiftedCoeffLowerSum_le (m k : ℕ) (δ : C') (c : ℕ → MvPowerSeries (Fin g) C') (la ε : ℝ)
    (hla : 0 ≤ la) (hε : 0 ≤ ε) (hδ : ‖δ‖ ≤ la) (I : Fin g →₀ ℕ)
    (hc : ∀ j < k, ‖coeff I (c j)‖ ≤ ε * la ^ j) :
    ‖coeff I (shiftedCoeffLowerSum m k δ c)‖ ≤ ε * la ^ k := by
  unfold shiftedCoeffLowerSum
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hε (pow_nonneg hla _)) fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  rw [coeff_C_mul, norm_mul, norm_mul, norm_pow]
  have h1 : ‖(((m - j).choose (k - j) : ℕ) : C')‖ ≤ 1 :=
    IsUltrametricDist.norm_natCast_le_one C' _
  have h2 : ‖δ‖ ^ (k - j) ≤ la ^ (k - j) := pow_le_pow_left₀ (norm_nonneg _) hδ _
  have h3 := hc j hjk
  calc ‖(((m - j).choose (k - j) : ℕ) : C')‖ * ‖δ‖ ^ (k - j) * ‖coeff I (c j)‖
      ≤ 1 * la ^ (k - j) * (ε * la ^ j) := by
        gcongr
    _ = ε * la ^ k := by
        rw [one_mul, mul_left_comm, ← mul_assoc, mul_assoc, pow_sub_mul_pow _ hjk.le]

theorem norm_coeff_le_of_iterated_invariance (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (hsemi : ∀ σ a f, act σ (MvPowerSeries.C a * f) = MvPowerSeries.C (actC σ a) * act σ f)
    (hconst : ∀ σ f, constantCoeff (act σ f) = actC σ (constantCoeff f))
    (hINV : invariantsBoundAllOpenSubgroups act) (e1 : ℝ) (he1 : e1 < 1) (m : ℕ) :
    ∃ ε' : ℝ, ε' < 1 ∧ e1 ≤ ε' ∧ 0 ≤ ε' ∧ ∀ la' : C', la' ≠ 0 →
      ∀ c : ℕ → MvPowerSeries (Fin g) C', (∀ k I, ‖coeff I (c k)‖ ≤ ‖la'‖ ^ k) → c 0 = 1 →
      (∀ σ : G, ∃ δ : C', ‖δ‖ ≤ ‖la'‖ ∧ ∀ k, 1 ≤ k → k ≤ m → ∀ I, I ≠ 0 →
        ‖coeff I (act σ (c k) - c k - shiftedCoeffLowerSum m k δ c)‖ ≤ e1 * ‖la'‖ ^ k) →
      ∀ k ≤ m, ∀ I, I ≠ 0 → ‖coeff I (c k)‖ ≤ ε' * ‖la'‖ ^ k := by
  classical
  suffices H : ∀ n : ℕ, ∃ ε' : ℝ, ε' < 1 ∧ e1 ≤ ε' ∧ 0 ≤ ε' ∧ ∀ la' : C', la' ≠ 0 →
      ∀ c : ℕ → MvPowerSeries (Fin g) C', (∀ k I, ‖coeff I (c k)‖ ≤ ‖la'‖ ^ k) → c 0 = 1 →
      (∀ σ : G, ∃ δ : C', ‖δ‖ ≤ ‖la'‖ ∧ ∀ k, 1 ≤ k → k ≤ m → ∀ I, I ≠ 0 →
        ‖coeff I (act σ (c k) - c k - shiftedCoeffLowerSum m k δ c)‖ ≤ e1 * ‖la'‖ ^ k) →
      ∀ k ≤ n, k ≤ m → ∀ I, I ≠ 0 → ‖coeff I (c k)‖ ≤ ε' * ‖la'‖ ^ k by
    obtain ⟨ε', h1, h2, h3, h4⟩ := H m
    exact ⟨ε', h1, h2, h3, fun la' hla c hc hc0 hσ k hk I hI => h4 la' hla c hc hc0 hσ k hk hk I hI⟩
  intro n
  induction n with
  | zero =>
    refine ⟨max e1 0, max_lt he1 one_pos, le_max_left _ _, le_max_right _ _, ?_⟩
    intro la' _ c _ hc0 _ k hk _ I hI
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    rw [hc0, coeff_one, if_neg hI, norm_zero]
    exact mul_nonneg (le_max_right _ _) (pow_nonneg (norm_nonneg _) _)
  | succ n ih =>
    obtain ⟨εn, hεn1, hεne, hεn0, hn⟩ := ih
    obtain ⟨ε'', hε''1, hε''⟩ := hINV ⊤ isOpen_univ εn hεn1
    refine ⟨max ε'' εn, max_lt hε''1 hεn1, le_trans hεne (le_max_right _ _),
      le_trans hεn0 (le_max_right _ _), ?_⟩
    intro la' hla c hc hc0 hσ k hk hkm I hI
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · exact le_trans (hn la' hla c hc hc0 hσ k (Nat.lt_succ_iff.mp hlt) hkm I hI)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg _) _))
    set f : MvPowerSeries (Fin g) C' := c k - MvPowerSeries.C (constantCoeff (c k)) with hf
    have hκ : la' ^ k ≠ 0 := pow_ne_zero _ hla
    have hfκ : ∀ J, ‖coeff J f‖ ≤ ‖la' ^ k‖ := by
      intro J
      rw [norm_pow, hf, map_sub, coeff_C]
      by_cases hJ : J = 0
      · subst hJ
        rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply, sub_self, norm_zero]
        exact pow_nonneg (norm_nonneg _) _
      · rw [if_neg hJ, sub_zero]
        exact hc k J
    have hσf : ∀ σ ∈ (⊤ : Subgroup G), ∀ J, ‖coeff J (act σ f - f)‖ ≤ εn * ‖la' ^ k‖ := by
      intro σ _ J
      obtain ⟨δ, hδ, hδk⟩ := hσ σ
      have hact : act σ f = act σ (c k) - MvPowerSeries.C (actC σ (constantCoeff (c k))) := by
        rw [hf, map_sub, ringAction_C_eq_C_actC actC act hsemi]
      rw [hact, norm_pow]
      by_cases hJ : J = 0
      · subst hJ
        rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_sub, hf, map_sub,
          constantCoeff_C, constantCoeff_C, hconst]
        simp
        exact mul_nonneg hεn0 (pow_nonneg (norm_nonneg _) _)
      · have e : coeff J (act σ (c k) - MvPowerSeries.C (actC σ (constantCoeff (c k))) - f) =
            coeff J (act σ (c k) - c k - shiftedCoeffLowerSum m k δ c) +
              coeff J (shiftedCoeffLowerSum m k δ c) := by
          rw [hf]
          simp only [map_sub, coeff_C, if_neg hJ, sub_zero]
          ring
        rw [e]
        refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
        · refine le_trans (hδk k (by omega) hkm J hJ) ?_
          exact mul_le_mul_of_nonneg_right hεne (pow_nonneg (norm_nonneg _) _)
        · refine shiftedCoeffLowerSum_le m k δ c ‖la'‖ εn (norm_nonneg _) hεn0 hδ J ?_
          intro j hj
          exact hn la' hla c hc hc0 hσ j (by omega) (by omega) J hJ
    have := hε'' (la' ^ k) hκ f hfκ hσf I hI
    rw [hf, map_sub, coeff_C, if_neg hI, sub_zero, norm_pow] at this
    exact le_trans this (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
