import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.InducedSquareBound
set_option autoImplicit false
open NumberField Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4d
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def dK (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) : ℕ := letI := ArtinGalois.alg (hS.le1.trans hS.le2); Module.finrank (𝓞 k) (𝓞 K)

lemma absNorm_wOf (p : (places k).P) : Ideal.absNorm (wOf p).asIdeal = (places k).q (pl p) := by
  unfold wOf
  split_ifs
  · exact ArtinGaloisProofs.g1true.absNorm_conjOf _
  · rfl

lemma primePowerNorm_eq_absNorm_pow (p : (places k).P) : nm p = Ideal.absNorm (wOf p).asIdeal ^ deg p := by
  rw [absNorm_wOf]; rfl

lemma phi_sq_le (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (hsum : ∀ m, Summable fun x : RamanujanSelberg.Pl K × ℕ => if PrimePowerNorm x = m then cx (ArtinGalois.Pair.cuspFormDatum T.B) x else 0)
    (p : (places k).P) :
    ‖(base T).φ p‖ ^ 2 ≤ (dK T : ℝ) * ∑' x : RamanujanSelberg.Pl K × ℕ,
      (letI := ArtinGalois.alg (hS.le1.trans hS.le2)
       if HeightOneSpectrum.under (𝓞 k) x.1 = wOf p ∧ PrimePowerNorm x = nm p then cx (ArtinGalois.Pair.cuspFormDatum T.B) x else 0) := by
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  have hnn : 0 ≤ ∑' x : RamanujanSelberg.Pl K × ℕ,
      (if HeightOneSpectrum.under (𝓞 k) x.1 = wOf p ∧ PrimePowerNorm x = nm p then cx (ArtinGalois.Pair.cuspFormDatum T.B) x else 0) :=
    tsum_nonneg fun x => by split_ifs <;> simp [zero_le_cx]
  show ‖(base T).φ p‖ ^ 2 ≤ (Module.finrank (𝓞 k) (𝓞 K) : ℝ) * _
  simp only [base]
  split_ifs with hSig
  · simp only [norm_zero]; rw [zero_pow two_ne_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hnn
  · have hdeg : 0 < deg p := p.1.2.2.pos
    have hQ : (0 : ℝ) < Ideal.absNorm (wOf p).asIdeal := by
      have := two_le_absNorm (wOf p); exact_mod_cast (show 0 < Ideal.absNorm (wOf p).asIdeal by omega)
    have hX : (0 : ℝ) < (deg p : ℝ) * (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ deg p := by
      have : (0:ℝ) < deg p := by exact_mod_cast hdeg
      positivity
    have key := ind_sq_le (F := k) (K := K) (ArtinGalois.Pair.cuspFormDatum T.B) (wOf p) (deg p) hdeg (by rw [← primePowerNorm_eq_absNorm_pow]; exact hsum _)
    rw [← primePowerNorm_eq_absNorm_pow] at key
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hX.le]
    exact key


lemma majorant (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (W : TowerWithFamilies (base T))
    (hsum : ∀ m, Summable fun x : RamanujanSelberg.Pl K × ℕ => if PrimePowerNorm x = m then cx (ArtinGalois.Pair.cuspFormDatum T.B) x else 0) (m : ℕ) :
    ∑ᶠ (p) (_ : nm p = m), ‖W.φ p‖ ^ 2 ≤ (dK T : ℝ) * grp (cx (ArtinGalois.Pair.cuspFormDatum T.B)) PrimePowerNorm m := by
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  set a := ArtinGalois.Pair.cuspFormDatum T.B with ha
  have hgrp : 0 ≤ grp (cx a) PrimePowerNorm m := grp_nonneg _ (zero_le_cx a) _ _
  have hD : (0 : ℝ) ≤ dK T := Nat.cast_nonneg _
  set g : (base T).P → ℝ := fun p => ∑ᶠ (_ : nm p = m), ‖W.φ p‖ ^ 2 with hg
  by_cases hfin : (Function.support g).Finite
  swap
  · rw [finsum_of_infinite_support hfin]; exact mul_nonneg hD hgrp
  rw [finsum_eq_sum g hfin]
  set s := hfin.toFinset
  have hmem : ∀ p ∈ s, nm p = m := by
    intro p hp
    rw [Set.Finite.mem_toFinset, Function.mem_support] at hp
    by_contra hc
    exact hp (by simp [g, hc])
  set E : (base T).P → RamanujanSelberg.Pl K × ℕ → ℝ := fun p x =>
    if HeightOneSpectrum.under (𝓞 k) x.1 = wOf p ∧ PrimePowerNorm x = nm p then cx a x else 0 with hE
  have hEs : ∀ p ∈ s, Summable (E p) := by
    intro p hp
    refine (hsum m).of_nonneg_of_le (fun x => by rw [hE]; dsimp only; split_ifs <;> simp [zero_le_cx]) (fun x => ?_)
    rw [hE]; dsimp only
    by_cases h : HeightOneSpectrum.under (𝓞 k) x.1 = wOf p ∧ PrimePowerNorm x = nm p
    · rw [if_pos h, if_pos (h.2.trans (hmem p hp))]
    · rw [if_neg h]; split_ifs <;> simp [zero_le_cx]
  have step1 : ∀ p ∈ s, g p ≤ (dK T : ℝ) * ∑' x, E p x := by
    intro p hp
    have h1 : g p = ‖W.φ p‖ ^ 2 := by simp [g, hmem p hp]
    rw [h1]
    have h2 : ‖W.φ p‖ ^ 2 ≤ ‖(base T).φ p‖ ^ 2 := by
      unfold TowerWithFamilies.φ off
      split_ifs
      · simp
      · exact le_rfl
    exact h2.trans (phi_sq_le T hsum p)
  have step2 : ∀ x : RamanujanSelberg.Pl K × ℕ, ∑ p ∈ s, E p x ≤ if PrimePowerNorm x = m then cx a x else 0 := by
    intro x
    have hcard : (s.filter fun p : (base T).P => HeightOneSpectrum.under (𝓞 k) x.1 = wOf p).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp p' hp'
      rw [Finset.mem_filter] at hp hp'
      have hw : wOf p = wOf p' := hp.2.symm.trans hp'.2
      have hn : nm p = nm p' := (hmem p hp.1).trans (hmem p' hp'.1).symm
      have hn2 := (primePowerNorm_eq_absNorm_pow (k := k) p).symm.trans (hn.trans (primePowerNorm_eq_absNorm_pow (k := k) p'))
      rw [hw] at hn2
      have hd := Nat.pow_right_injective (two_le_absNorm (wOf p')) hn2
      apply ArtinGaloisProofs.g1true.toPlaceNat_bij.1
      simp only [ArtinGaloisProofs.g1true.toPlaceNat, hw, hd]
    by_cases hN : PrimePowerNorm x = m
    · rw [if_pos hN]
      have : ∀ p ∈ s, E p x = if HeightOneSpectrum.under (𝓞 k) x.1 = wOf p then cx a x else 0 := by
        intro p hp
        rw [hE]; dsimp only
        have : PrimePowerNorm x = nm p := hN.trans (hmem p hp).symm
        simp only [this, and_true]
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc := zero_le_cx a x
      have : ((s.filter fun p : (base T).P => HeightOneSpectrum.under (𝓞 k) x.1 = wOf p).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      calc _ ≤ (1 : ℝ) * cx a x := mul_le_mul_of_nonneg_right this hc
        _ = cx a x := one_mul _
    · rw [if_neg hN]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro p hp
      rw [hE]; dsimp only
      rw [if_neg]
      rintro ⟨-, h⟩
      exact hN (h.trans (hmem p hp))
  calc ∑ p ∈ s, g p ≤ ∑ p ∈ s, (dK T : ℝ) * ∑' x, E p x := Finset.sum_le_sum step1
    _ = (dK T : ℝ) * ∑' x, ∑ p ∈ s, E p x := by
        rw [← Finset.mul_sum, Summable.tsum_finsetSum hEs]
    _ ≤ (dK T : ℝ) * grp (cx a) PrimePowerNorm m := by
        apply mul_le_mul_of_nonneg_left _ hD
        unfold grp
        apply Summable.tsum_le_tsum step2 _ (hsum m)
        exact summable_sum hEs

end ArtinGaloisProofs.a4d
