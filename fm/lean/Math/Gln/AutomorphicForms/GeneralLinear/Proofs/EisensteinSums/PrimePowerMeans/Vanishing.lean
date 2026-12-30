import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.PrimePowerMeans.ThinExponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical ComplexConjugate NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerMeanVanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.PrimePowerMeans GeneralLinearForms.EisensteinSums

variable {F : Type} [Field F] [NumberField F]

lemma M1_J (hq : ∀ v : Pl F, 2 ≤ q v) (hsm : PrimePowerSums.PrimePowerLogSumsConverge) (hd : PrimePowerMeans.PrimePowerMeanOfSummable) (S : Finset (Pl F)) (G : PlaceExponentPair F → ℝ≥0) (A l : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hl : l < 1 / 2) (hJ : 2 ≤ J * (1 - 2 * l)) (hb : ∀ p, p.1 ∉ S → (G p : ℝ) ≤ A * Qp p ^ (2 * l)) :
    M1 S (fun p => if J ≤ (p.2 : ℕ) then G p else 0) = 0 := by
  refine hd F S _ ?_
  have h0 := ((hsm F).2 (1 - 2 * l) J (by linarith) hJ).mul_left A
  have hlog : ∀ p : PlaceExponentPair F, 0 ≤ Real.log (q p.1) := fun p => Real.log_nonneg (by linarith [hq p.1])
  have hQ : ∀ p : PlaceExponentPair F, 0 < Qp p := fun p => by unfold Qp; exact pow_pos (by linarith [hq p.1]) _
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) h0
  · split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hlog p)) (hQ p).le
    · exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hlog p)) (hQ p).le
  · by_cases hj : J ≤ (p.2 : ℕ)
    · simp only [hj, if_true]
      have e : Qp p ^ (-(1 - 2 * l)) = Qp p ^ (2 * l) / Qp p := by
        rw [show -(1 - 2 * l) = 2 * l - 1 by ring, Real.rpow_sub (hQ p), Real.rpow_one]
      have hn : 0 ≤ A * (Real.log (q p.1) * Qp p ^ (-(1 - 2 * l))) :=
        mul_nonneg hA (mul_nonneg (hlog p) (Real.rpow_nonneg (hQ p).le _))
      split_ifs with hp
      · exact hn
      · rw [e]
        calc (G p : ℝ) * Real.log (q p.1) / Qp p ≤ (A * Qp p ^ (2 * l)) * Real.log (q p.1) / Qp p := by
              gcongr
              · exact (hQ p).le
              · exact hlog p
              · exact hb p hp
          _ = _ := by ring
    · simp [hj]

theorem main : NumberFieldPlaces.St_q1 → EulerProductPoles.ClosedFamilyHeightsConstant → EulerProductPoles.St_lev → PrimeOrderCharacters.St_z1 → PrimePowerSums.PrimePowerLogSumsConverge → PrimePowerMeans.PrimePowerMeanLinearCombination → PrimePowerMeans.PrimePowerMeanOfSummable → PrimePowerMeans.PrimePowerMeanFinitePlacesInvariance → St_j2 := by
  intro hq hhts hlev hz1 hsm h1a h1d h1e Θ F _ _ S C c hOk hChr
  obtain ⟨h, hh⟩ := hhts Θ F S C (hOk.api F) c
  obtain ⟨l, η, hl0, hl, -, hL, -⟩ := hlev Θ F S C (hOk.api F) c
  have hq2 := (hq F).1
  set G : PlaceExponentPair F → ℝ≥0 := fun p => ‖ps 1 (C.sys c) p‖₊ ^ 2 with hG
  have hQ : ∀ p : PlaceExponentPair F, 0 < Qp p := fun p => by unfold Qp; exact pow_pos (by linarith [hq2 p.1]) _
  have hb : ∀ p : PlaceExponentPair F, p.1 ∉ S → (G p : ℝ) ≤ (h.card : ℝ) ^ 2 * Qp p ^ (2 * l) := by
    intro p hp
    have h1 := ps_le (C.sys c) p h.card l (by linarith [hq2 p.1])
      (by have := congrArg Multiset.card (hh p.1 hp); simpa using this)
      (fun z hz => (hL p.1 hp).2 ⟨z, hz, rfl⟩)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, ← Real.rpow_natCast (Qp p ^ l), ← Real.rpow_mul (hQ p).le, mul_comm l] at h2
    simpa [hG] using h2
  obtain ⟨J, hJ⟩ := exists_nat_ge (2 / (1 - 2 * l))
  have hJ' : 2 ≤ J * (1 - 2 * l) := (div_le_iff₀ (by linarith)).1 hJ
  have hA := M1_J hq2 hsm h1d S G _ l J (by positivity) hl hJ' hb
  have hB := M1_sum h1a h1d S ((Finset.range J).filter Nat.Prime) (fun r p => if r ∣ (p.2 : ℕ) then G p else 0) fun r hr => by
    refine M1_r h1a h1e S G _ (2 * l) r (by linarith) hb ?_
    have := hz1 Θ F S C c r hOk hChr (Finset.mem_filter.1 hr).2
    convert this using 2 with x
    rw [Complex.mul_conj']
    simp [hG]
  have hs := (h1a F S).1 1 (fun p => if J ≤ (p.2 : ℕ) then G p else 0)
    (fun p => ∑ r ∈ (Finset.range J).filter Nat.Prime, if r ∣ (p.2 : ℕ) then G p else 0)
  rw [hA, hB] at hs
  refine le_antisymm ?_ zero_le
  refine ((h1a F S).2.1 _ _ fun p _ => ?_).trans (hs.le.trans (by simp))
  split_ifs with h2 hj hj
  · rw [one_mul]; exact le_self_add
  · rw [mul_zero, zero_add]
    have hp := Nat.minFac_prime (n := (p.2 : ℕ)) (by omega)
    have hm : Nat.minFac (p.2 : ℕ) ∈ (Finset.range J).filter Nat.Prime :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_le_of_lt (Nat.minFac_le p.2.pos) (by omega)), hp⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun r => if r ∣ (p.2 : ℕ) then G p else 0) (fun _ _ => zero_le) hm)
    simp [Nat.minFac_dvd, hG]
  · exact zero_le
  · exact zero_le

end GeneralLinearForms.Proofs₂.PrimePowerMeanVanishing
