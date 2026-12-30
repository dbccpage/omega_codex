import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumIndependence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical ComplexConjugate NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerMeanVanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.PrimePowerMeans GeneralLinearForms.EisensteinSums

variable {F : Type} [Field F] [NumberField F]

lemma ps_le (a : Sys F) (p : PlaceExponentPair F) (n : ℕ) (l : ℝ) (hq : 0 < q p.1) (hc : (a p.1).card = n)
    (hz : ∀ z ∈ a p.1, ‖z‖ ≤ q p.1 ^ l) : ‖ps 1 a p‖ ≤ n * Qp p ^ l := by
  unfold ps Qp
  refine (norm_multiset_sum_le _).trans ?_
  have := Multiset.sum_le_card_nsmul (((a p.1).map (· ^ (1 * (p.2 : ℕ)))).map fun x => ‖x‖) ((q p.1 ^ (p.2 : ℕ)) ^ l) ?_
  · simpa [hc] using this
  · intro x hx
    simp only [Multiset.mem_map, exists_exists_and_eq_and] at hx
    obtain ⟨z, hz', rfl⟩ := hx
    rw [one_mul, norm_pow, ← Real.rpow_natCast_mul hq.le, mul_comm, Real.rpow_mul_natCast hq.le]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz z hz') _

lemma M1_zero (hd : PrimePowerMeans.PrimePowerMeanOfSummable) (S : Finset (Pl F)) : M1 S (fun _ => 0) = 0 :=
  hd F S _ (by simpa using summable_zero)

lemma M1_sum (h1 : PrimePowerMeans.PrimePowerMeanLinearCombination) (hd : PrimePowerMeans.PrimePowerMeanOfSummable) (S : Finset (Pl F)) {ι : Type} (T : Finset ι) (f : ι → PlaceExponentPair F → ℝ≥0)
    (h : ∀ i ∈ T, M1 S (f i) = 0) : M1 S (fun p => ∑ i ∈ T, f i p) = 0 := by
  induction T using Finset.induction_on with
  | empty => simpa using M1_zero hd S
  | insert i T hi ih =>
    have h2 := (h1 F S).1 1 (f i) (fun p => ∑ i ∈ T, f i p)
    rw [h i (Finset.mem_insert_self _ _), ih fun j hj => h j (Finset.mem_insert_of_mem hj)] at h2
    simpa [Finset.sum_insert hi] using h2

lemma M1_r (h1 : PrimePowerMeans.PrimePowerMeanLinearCombination) (he : PrimePowerMeans.PrimePowerMeanFinitePlacesInvariance) (S : Finset (Pl F)) (G : PlaceExponentPair F → ℝ≥0) (A t : ℝ) (r : ℕ) (ht : t < 1)
    (hb : ∀ p, p.1 ∉ S → (G p : ℝ) ≤ A * Qp p ^ t) (hT : PrimeOrderCharacters.Thin S r fun x => ((G x : ℝ) : ℂ)) :
    M1 S (fun p => if r ∣ (p.2 : ℕ) then G p else 0) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨S', hS, w, r0, hw, hr, hP⟩ := hT ε hε
  rw [he F S S' _ A t hS ht fun p hp => by
    split_ifs
    · exact hb p hp
    · exact (NNReal.coe_nonneg (G p)).trans (hb p hp)]
  have hm : M1 S' (fun p => if r ∣ (p.2 : ℕ) then G p else 0) ≤ M1 S' fun p => (w p).toNNReal * G p := by
    refine (h1 F S').2.1 _ _ fun p hp => ?_
    split_ifs with hd
    · simp [(hw p hp).2 hd]
    · exact zero_le
  have hP' : HasSimplePoleOnLogDerivSeries (Ici 1) S' (fun p => ((((w p).toNNReal * G p : ℝ≥0) : ℝ) : ℂ)) r0 := by
    unfold HasSimplePoleOnLogDerivSeries at hP ⊢
    convert hP using 1
    funext p
    unfold lw
    split_ifs with hp
    · rfl
    · simp only [NNReal.coe_mul, Real.coe_toNNReal _ (hw p hp).1]; push_cast; rfl
  obtain ⟨r', hr', hM⟩ := (h1 F S').2.2 _ _ hP'
  refine hm.trans ?_
  rw [hM, zero_add]
  have : (r' : ℝ) ≤ ε := by
    rw [← hr'] at hr
    simpa using hr
  exact_mod_cast this

end GeneralLinearForms.Proofs₂.PrimePowerMeanVanishing
