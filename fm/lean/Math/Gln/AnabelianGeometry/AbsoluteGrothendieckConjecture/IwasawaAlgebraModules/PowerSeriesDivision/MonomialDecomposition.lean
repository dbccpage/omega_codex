import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.PowerSeriesDivision₂
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def boundedExponentFinsupp {h N : ℕ} (M : Fin h → Fin N) : Fin h →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (M i : ℕ)

theorem div_mono {h N : ℕ} (M : Fin h → Fin N) :
    ∏ i, (X i : padicIntMvPowerSeries p h) ^ (M i : ℕ) = monomial (boundedExponentFinsupp M) 1 := by
  rw [monomial_one_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

def firstLargeExponentQuotient {h : ℕ} (N : ℕ) (f : padicIntMvPowerSeries p h) (i : Fin h) : padicIntMvPowerSeries p h :=
  fun K => if ∀ j, j < i → K j < N then coeff (K + Finsupp.single i N) f else 0

theorem div_coeff_Q {h : ℕ} (N : ℕ) (f : padicIntMvPowerSeries p h) (i : Fin h) (K : Fin h →₀ ℕ) :
    coeff K (firstLargeExponentQuotient p N f i) =
      if ∀ j, j < i → K j < N then coeff (K + Finsupp.single i N) f else 0 :=
  rfl

theorem coeff_X_pow_mul_firstLargeExponentQuotient {h : ℕ} (N : ℕ) (f : padicIntMvPowerSeries p h) (i : Fin h) (K : Fin h →₀ ℕ) :
    coeff K ((X i : padicIntMvPowerSeries p h) ^ N * firstLargeExponentQuotient p N f i) =
      if N ≤ K i ∧ ∀ j, j < i → K j < N then coeff K f else 0 := by
  rw [X_pow_eq, coeff_monomial_mul, one_mul]
  by_cases hi : N ≤ K i
  · have hle : Finsupp.single i N ≤ K := by rw [Finsupp.single_le_iff]; exact hi
    rw [if_pos hle, div_coeff_Q, tsub_add_cancel_of_le hle]
    have hiff : (∀ j, j < i → (K - Finsupp.single i N) j < N) ↔ (∀ j, j < i → K j < N) := by
      refine forall_congr' fun j => imp_congr_right fun hj => ?_
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by omega), Nat.sub_zero]
    by_cases h2 : ∀ j, j < i → K j < N
    · rw [if_pos (hiff.2 h2), if_pos ⟨hi, h2⟩]
    · rw [if_neg (fun h' => h2 (hiff.1 h')), if_neg (fun h' => h2 h'.2)]
  · have : ¬ Finsupp.single i N ≤ K := by rw [Finsupp.single_le_iff]; exact hi
    rw [if_neg this, if_neg (fun h' => hi h'.1)]

theorem div_coeff_low {h N : ℕ} (c : (Fin h → Fin N) → ℤ_[p]) (K : Fin h →₀ ℕ) :
    coeff K (∑ M, c M • (monomial (boundedExponentFinsupp M) 1 : padicIntMvPowerSeries p h)) =
      if h' : ∀ i, K i < N then c (fun i => ⟨K i, h' i⟩) else 0 := by
  classical
  rw [map_sum]
  simp only [coeff_smul, coeff_monomial, mul_ite, mul_one, mul_zero]
  split_ifs with h'
  · rw [Finset.sum_eq_single (fun i => (⟨K i, h' i⟩ : Fin N))]
    · rw [if_pos]
      exact Finsupp.ext fun i => rfl
    · intro M _ hM
      rw [if_neg]
      intro hK
      apply hM
      funext i
      apply Fin.ext
      show (M i : ℕ) = K i
      rw [hK]
      rfl
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun M _ => ?_
    rw [if_neg]
    rintro rfl
    exact h' fun i => (M i).2

theorem div_split {h : ℕ} (N : ℕ) (f : padicIntMvPowerSeries p h) :
    f = ∑ M : Fin h → Fin N, coeff (boundedExponentFinsupp M) f • ∏ i, (X i : padicIntMvPowerSeries p h) ^ (M i : ℕ) +
      ∑ i, (X i : padicIntMvPowerSeries p h) ^ N * firstLargeExponentQuotient p N f i := by
  classical
  simp_rw [div_mono]
  ext K
  rw [map_add, div_coeff_low, map_sum]
  simp only [coeff_X_pow_mul_firstLargeExponentQuotient]
  by_cases hK : ∀ i, K i < N
  · rw [dif_pos hK, Finset.sum_eq_zero (fun i _ => if_neg (fun h' => absurd h'.1 (not_le.2 (hK i)))),
      add_zero]
    have e : boundedExponentFinsupp (fun i => (⟨K i, hK i⟩ : Fin N)) = K := Finsupp.ext fun i => rfl
    rw [e]
  · rw [dif_neg hK, zero_add]
    simp only [not_forall, not_lt] at hK
    obtain ⟨i1, hi1⟩ := hK
    have hne : (Finset.univ.filter fun j : Fin h => N ≤ K j).Nonempty := ⟨i1, by simpa using hi1⟩
    set i0 := (Finset.univ.filter fun j : Fin h => N ≤ K j).min' hne with hi0
    have hi0m : N ≤ K i0 := by
      have := Finset.min'_mem _ hne
      rw [← hi0] at this
      simpa using this
    have hbelow : ∀ j, j < i0 → K j < N := by
      intro j hj
      by_contra hc
      rw [not_lt] at hc
      have : i0 ≤ j := Finset.min'_le _ j (by simpa using hc)
      exact absurd hj (not_lt.2 this)
    rw [Finset.sum_eq_single i0]
    · rw [if_pos ⟨hi0m, hbelow⟩]
    · intro i _ hne'
      rw [if_neg]
      rintro ⟨hi, hb⟩
      rcases lt_trichotomy i i0 with hh | hh | hh
      · exact absurd hi (not_le.2 (hbelow i hh))
      · exact hne' hh
      · exact absurd hi0m (not_le.2 (hb i0 hh))
    · intro hn
      exact absurd (Finset.mem_univ _) hn

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.PowerSeriesDivision₂
