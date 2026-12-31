import Gln.ArtinConjecture.GaloisFields.Families.EulerFactors.ProductCoefficients
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic
set_option maxHeartbeats 800000

lemma strictAnti_add_indicator_of_gapTwo {N : ℕ} {m : Fin N → ℤ} (hm : DecreasingWithGapTwo m) (T : Finset (Fin N)) : StrictAnti (m + ind T) := by
  intro i j hij
  have := hm i j hij
  simp only [Pi.add_apply, ind]
  split_ifs <;> omega

lemma strictAnti_of_gapTwo {N : ℕ} {m : Fin N → ℤ} (hm : DecreasingWithGapTwo m) : StrictAnti m := by
  intro i j hij
  have := hm i j hij
  omega

section gen
set_option linter.unusedSectionVars false
variable {R : Type} [CommRing R] [IsDomain R] {K : Type} [NormedField K] [CharZero K] {N : ℕ}
  (W : Finset (Equiv.Perm (Fin N))) (J : Finset (Fin N)) (Rn Rd : (Fin N → ℤ) → R)

def SubsetSumNumerator (k : ℕ) (m : Fin N → ℤ) : R := sumFracNumerator (J.powersetCard k) (fun T => Rn (m + ind T)) (fun T => Rd (m + ind T))
def SubsetSumDenominator (k : ℕ) (m : Fin N → ℤ) : R := ∏ T ∈ J.powersetCard k, Rd (m + ind T)

variable {W J Rn Rd}

lemma lim_id {UF' : Filter ℕ} (hJ : ∀ s ∈ W, ∀ j, s j ∈ J ↔ j ∈ J) (α : ℕ → Fin N → K) (hα0 : ∀ᶠ n in (UF' : Filter ℕ), ∀ j, α n j ≠ 0)
    [UF'.NeBot] (L : (Fin N → ℤ) → K) (hL : ∀ m, StrictAnti m → Tendsto (fun n => MonomialOrbitSum W (α n) m) UF' (𝓝 (L m)))
    {m m' : Fin N → ℤ} (hm : DecreasingWithGapTwo m) (hm' : DecreasingWithGapTwo m') (k : ℕ) :
    (∑ T ∈ J.powersetCard k, L (m + ind T)) * L m' = (∑ T ∈ J.powersetCard k, L (m' + ind T)) * L m := by
  have h1 : Tendsto (fun n => (∑ T ∈ J.powersetCard k, MonomialOrbitSum W (α n) (m + ind T)) * MonomialOrbitSum W (α n) m') UF'
      (𝓝 ((∑ T ∈ J.powersetCard k, L (m + ind T)) * L m')) :=
    (tendsto_finsetSum _ fun T _ => hL _ (strictAnti_add_indicator_of_gapTwo hm T)).mul (hL _ (strictAnti_of_gapTwo hm'))
  have h2 : Tendsto (fun n => (∑ T ∈ J.powersetCard k, MonomialOrbitSum W (α n) (m' + ind T)) * MonomialOrbitSum W (α n) m) UF'
      (𝓝 ((∑ T ∈ J.powersetCard k, L (m' + ind T)) * L m)) :=
    (tendsto_finsetSum _ fun T _ => hL _ (strictAnti_add_indicator_of_gapTwo hm' T)).mul (hL _ (strictAnti_of_gapTwo hm))
  refine tendsto_nhds_unique h1 (h2.congr' (hα0.mono fun n hn => ?_))
  show _ = (∑ T ∈ J.powersetCard k, MonomialOrbitSum W (α n) (m + ind T)) * MonomialOrbitSum W (α n) m'
  rw [← esymmOnSubset_mul_monomialOrbitSum W J hJ (α n) hn k m, ← esymmOnSubset_mul_monomialOrbitSum W J hJ (α n) hn k m']
  ring

lemma tendsto_esymmOnSubset {UF' : Filter ℕ} (hJ : ∀ s ∈ W, ∀ j, s j ∈ J ↔ j ∈ J) (α : ℕ → Fin N → K) (hα0 : ∀ᶠ n in (UF' : Filter ℕ), ∀ j, α n j ≠ 0)
    (L : (Fin N → ℤ) → K) (hL : ∀ m, StrictAnti m → Tendsto (fun n => MonomialOrbitSum W (α n) m) UF' (𝓝 (L m)))
    {m : Fin N → ℤ} (hm : DecreasingWithGapTwo m) (hLm : L m ≠ 0) (k : ℕ) :
    Tendsto (fun n => esymmOnSubset J k (α n)) UF' (𝓝 ((∑ T ∈ J.powersetCard k, L (m + ind T)) / L m)) := by
  have h1 := (tendsto_finsetSum (J.powersetCard k) fun T _ => hL _ (strictAnti_add_indicator_of_gapTwo hm T)).div
    (hL _ (strictAnti_of_gapTwo hm)) hLm
  have hne : ∀ᶠ n in UF', MonomialOrbitSum W (α n) m ≠ 0 := (hL _ (strictAnti_of_gapTwo hm)).eventually_ne hLm
  refine h1.congr' ((hα0.and hne).mono fun n hn => ?_)
  simp only [Pi.div_apply]
  rw [← esymmOnSubset_mul_monomialOrbitSum W J hJ (α n) hn.1 k m]
  field_simp [hn.2]

variable {F : Type} [Field F]

lemma ratioValue_subsetSum (x : R →+* F) (L : (Fin N → ℤ) → F) (hRV : ∀ m, StrictAnti m → IsRegularWithValue x (Rn m) (Rd m) (L m))
    {m : Fin N → ℤ} (hm : DecreasingWithGapTwo m) (k : ℕ) :
    IsRegularWithValue x (SubsetSumNumerator J Rn Rd k m) (SubsetSumDenominator J Rd k m) (∑ T ∈ J.powersetCard k, L (m + ind T)) :=
  IsRegularWithValue.sum _ _ _ _ fun T _ => hRV _ (strictAnti_add_indicator_of_gapTwo hm T)

lemma ratioValue_subsetSum_div (x : R →+* F) (L : (Fin N → ℤ) → F) (hRV : ∀ m, StrictAnti m → IsRegularWithValue x (Rn m) (Rd m) (L m))
    {m : Fin N → ℤ} (hm : DecreasingWithGapTwo m) (hLm : L m ≠ 0) (k : ℕ) :
    IsRegularWithValue x (SubsetSumNumerator J Rn Rd k m * Rd m) (SubsetSumDenominator J Rd k m * Rn m) ((∑ T ∈ J.powersetCard k, L (m + ind T)) / L m) :=
  (ratioValue_subsetSum x L hRV hm k).div (hRV m (strictAnti_of_gapTwo hm)) hLm

lemma DA_ne_zero (hRd : ∀ m, Rd m ≠ 0) (k : ℕ) (m : Fin N → ℤ) : SubsetSumDenominator J Rd k m ≠ 0 :=
  prod_ne _ _ fun T _ => hRd _

lemma cross_eval (x : R →+* F) (L : (Fin N → ℤ) → F) (hRV : ∀ m, StrictAnti m → IsRegularWithValue x (Rn m) (Rd m) (L m))
    {m m' : Fin N → ℤ} (hm : DecreasingWithGapTwo m) (hm' : DecreasingWithGapTwo m') (k : ℕ)
    (hid : (∑ T ∈ J.powersetCard k, L (m + ind T)) * L m' = (∑ T ∈ J.powersetCard k, L (m' + ind T)) * L m) :
    x (SubsetSumNumerator J Rn Rd k m * Rd m * (SubsetSumDenominator J Rd k m' * Rn m')) * x (SubsetSumDenominator J Rd k m * SubsetSumDenominator J Rd k m' * Rd m * Rd m') =
      x (SubsetSumNumerator J Rn Rd k m' * Rd m' * (SubsetSumDenominator J Rd k m * Rn m)) * x (SubsetSumDenominator J Rd k m * SubsetSumDenominator J Rd k m' * Rd m * Rd m') := by
  by_cases hq : x (SubsetSumDenominator J Rd k m * SubsetSumDenominator J Rd k m' * Rd m * Rd m') = 0
  · rw [hq, mul_zero, mul_zero]
  congr 1
  simp only [map_mul] at hq ⊢
  have e1 := (ratioValue_subsetSum x L hRV hm k).eval (by intro h; apply hq; rw [h]; ring)
  have e2 := (ratioValue_subsetSum x L hRV hm' k).eval (by intro h; apply hq; rw [h]; ring)
  have e3 := (hRV m (strictAnti_of_gapTwo hm)).eval (by intro h; apply hq; rw [h]; ring)
  have e4 := (hRV m' (strictAnti_of_gapTwo hm')).eval (by intro h; apply hq; rw [h]; ring)
  rw [e1, e2, e3, e4]
  linear_combination (x (SubsetSumDenominator J Rd k m) * x (Rd m) * x (SubsetSumDenominator J Rd k m') * x (Rd m')) * hid

end gen
end ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic
