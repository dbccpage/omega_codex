import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.IteratedDerivative
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Primitive

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem frobeniusCoeffRegularAtBase_holds : FrobeniusCoeffRegularAtBase := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Q hQ τ hτ l hl i j m
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  obtain ⟨Δ⟩ := PadicSections.G.Mv.derivationStatement_holds p K k Ω hp hU C hC
  have hDe2 := PadicSections.G.Mv.derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hτ0 : (Q i).1.valuation (τ i) ≠ 0 := B.Voc_unif_ne_zero (Q i) (hτ i).2
  have hdτ : Δ.dr (τ i) ≠ 0 := by
    intro h0
    have := Δ.hK (Q i) (τ i) (hτ i).2
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ hτ0 this.symm
  set G := FrobeniusBasisCoeff p (τ i) (l m) with hGd
  have hex : ∃ a : Fin p → C.F, τ i ^ p * l m = ∑ t, a t ^ p * τ i ^ (t : ℕ) :=
    (hDe2.2.1 (τ i) hdτ (τ i ^ p * l m)).exists
  have hGdef : τ i ^ p * l m = ∑ t, G t ^ p * τ i ^ (t : ℕ) := by
    rw [hGd]; unfold FrobeniusBasisCoeff; rw [dif_pos hex]; exact Classical.choose_spec hex
  have hdap : ∀ x : C.F, Δ.dr (x ^ p) = 0 := fun x => by
    rw [Derivation.leibniz_pow]; simp [CharP.cast_eq_zero]
  constructor
  ·
    have hEQ : C.PlaceSumDivisor₂ Q (Q i) = 1 := by
      unfold Cv.PlaceSumDivisor₂
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simp
      · intro b _ hb; rw [Finsupp.single_apply, if_neg (fun h => hb (hQ.1 h))]
      · simp
    have hlv : (Q i).1.valuation (l m) ≤ (Q i).1.valuation (τ i) ^ (-(p : ℤ)) := by
      have := (hl.1 m).2
      rw [mem_riemannRochSpace_iff₂] at this
      have h2 := this (Q i) (τ i) (hτ i).2
      rwa [Finsupp.smul_apply, hEQ, nsmul_eq_mul, mul_one] at h2
    have hsum : (Q i).1.valuation (∑ t, G t ^ p * τ i ^ (t : ℕ)) ≤ 1 := by
      rw [← hGdef, map_mul, map_pow]
      calc (Q i).1.valuation (τ i) ^ p * (Q i).1.valuation (l m)
          ≤ (Q i).1.valuation (τ i) ^ p * (Q i).1.valuation (τ i) ^ (-(p : ℤ)) := mul_le_mul_right hlv _
        _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ hτ0, add_neg_cancel, zpow_zero]
    have hbord : ∀ t : Fin p, G t ^ p * τ i ^ (t : ℕ) ≠ 0 → ∃ n : ℤ,
        (Q i).1.valuation (G t) = (Q i).1.valuation (τ i) ^ n ∧
        (Q i).1.valuation (G t ^ p * τ i ^ (t : ℕ)) = (Q i).1.valuation (τ i) ^ ((p : ℤ) * n + (t : ℕ) + 0) := by
      intro t ht
      have hG0 : G t ≠ 0 := fun h0 => ht (by rw [h0, zero_pow hp.ne_zero, zero_mul])
      obtain ⟨D, hD⟩ := CapCntZ.div_exists hC.1 hG0
      refine ⟨D (Q i), hD (Q i) (τ i) (hτ i).2, ?_⟩
      rw [map_mul, map_pow, map_pow, hD (Q i) (τ i) (hτ i).2, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_add₀ hτ0]
      congr 1; ring
    have hkey := key_valuation_term_le_valuation_sum (hτ i).2 (fun t => G t ^ p * τ i ^ (t : ℕ)) 0
      (fun t ht => let ⟨n, _, h2⟩ := hbord t ht; ⟨n, h2⟩)
    by_cases hG0 : G j = 0
    · rw [hG0]; exact (Q i).1.zero_mem
    have hb0 : G j ^ p * τ i ^ (j : ℕ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hG0) (pow_ne_zero _ (fun h0 => hτ0 (by rw [h0, map_zero])))
    obtain ⟨n, hn1, hn2⟩ := hbord j hb0
    have hle := (hkey j).trans hsum
    rw [hn2, ← zpow_zero ((Q i).1.valuation (τ i)), valuation_unif_zpow_le_iff₄ (hτ i).2] at hle
    have hj := j.2
    have hn : 0 ≤ n := by
      by_contra hcon
      push Not at hcon
      have : (p : ℤ) * n ≤ -(p : ℤ) := by nlinarith
      omega
    rw [← (Q i).1.valuation_le_one_iff, hn1, ← zpow_zero ((Q i).1.valuation (τ i))]
    exact (valuation_unif_zpow_le_iff₄ (hτ i).2 _ _).2 hn
  ·
    have hFL : ∀ n : ℕ, ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), (fun f => Δ.dr f / Δ.dr (τ i))^[n] f ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
      intro n
      induction n with
      | zero => intro f hf; simpa using hf
      | succ n ih =>
        intro f hf
        rw [Function.iterate_succ_apply']
        exact (C.FunctionSubfieldOver (k0 K k Ω)).div_mem ((hDe2.2.2.2 _).2 _ (ih f hf)) ((hDe2.2.2.2 _).2 _ (hτ i).1)
    let Dh : AddMonoid.End C.F := AddMonoidHom.mk' (fun f => Δ.dr f / Δ.dr (τ i))
      (fun a b => by rw [map_add, add_div])
    have hDh : ∀ n : ℕ, (fun f => Δ.dr f / Δ.dr (τ i))^[n] = ⇑(Dh ^ n : AddMonoid.End C.F) := by
      intro n; rw [AddMonoid.End.coe_pow]; rfl
    have hsum : τ i ^ (p - 1 - (j : ℕ)) * (τ i ^ p * l m) =
        ∑ t : Fin p, G t ^ p * τ i ^ ((t : ℕ) + (p - 1 - (j : ℕ))) := by
      rw [hGdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [pow_add]; ring
    have hcalc : (fun f => Δ.dr f / Δ.dr (τ i))^[p - 1] (τ i ^ (p - 1 - (j : ℕ)) * (τ i ^ p * l m)) =
        -(G j ^ p) := by
      rw [hsum, hDh, map_sum, ← hDh]
      simp_rw [iterate_deriv_const_mul_pow Δ (τ i) hdτ _ (hdap _)]
      rw [Finset.sum_eq_single j]
      · have hj := j.2
        rw [show (j : ℕ) + (p - 1 - (j : ℕ)) = p - 1 by omega, Nat.descFactorial_self, wilson_cast_factorial_eq_neg_one,
          Nat.sub_self, pow_zero]
        ring
      · intro t _ htj
        have ht := t.2
        have hj := j.2
        by_cases hlt : (t : ℕ) + (p - 1 - (j : ℕ)) < p - 1
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
        · have hne : (t : ℕ) ≠ (j : ℕ) := fun h => htj (Fin.ext h)
          have hd := prime_dvd_descFactorial_pred (p := p) (n := (t : ℕ) + (p - 1 - (j : ℕ))) (by omega) (by omega)
          rw [(CharP.cast_eq_zero_iff C.F p _).mpr hd]; simp
      · simp
    have hmem : τ i ^ (p - 1 - (j : ℕ)) * (τ i ^ p * l m) ∈ C.FunctionSubfieldOver (k0 K k Ω) :=
      (C.FunctionSubfieldOver _).mul_mem ((C.FunctionSubfieldOver _).pow_mem (hτ i).1 _)
        ((C.FunctionSubfieldOver _).mul_mem ((C.FunctionSubfieldOver _).pow_mem (hτ i).1 _) (hl.1 m).1)
    have := hFL (p - 1) _ hmem
    rw [hcalc] at this
    simpa using (C.FunctionSubfieldOver (k0 K k Ω)).neg_mem this

end PadicSections.G
