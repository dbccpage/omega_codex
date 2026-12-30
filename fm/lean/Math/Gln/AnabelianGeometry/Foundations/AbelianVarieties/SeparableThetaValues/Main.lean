import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SeparableThetaValues.SeparableClosure
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SeparableThetaValues.TorsionNonvanishing
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SeparableThetaValues.NetRationality
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Vanishing

noncomputable section
open Classical

namespace PadicSections.G.ZarhinThetaJacobians
open PadicSections.G.ThetaVarieties

namespace MultiplePrimeToPChoice

theorem choose_t {p n0 : ℕ} (hp : p.Prime) (h0 : ¬ p ∣ n0) :
    ∃ t : ℕ, ¬ p ∣ n0 * t ∧ ¬ p ∣ n0 * t + 2 := by
  by_cases hc : p ∣ n0 + 2
  · have hp2 : ¬ p ∣ 2 := by
      intro h2
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2
      subst this
      exact h0 ((Nat.dvd_add_right (dvd_refl 2)).1 (by rwa [add_comm] at hc))
    refine ⟨2, fun hd => (hp.dvd_mul.1 hd).elim h0 hp2, fun hd => ?_⟩
    have e : n0 * 2 + 2 = 2 * (n0 + 1) := by ring
    rw [e] at hd
    rcases hp.dvd_mul.1 hd with h | h
    · exact hp2 h
    · have : p ∣ (n0 + 2) - (n0 + 1) := Nat.dvd_sub hc h
      rw [show n0 + 2 - (n0 + 1) = 1 by omega] at this
      exact hp.not_dvd_one this
  · exact ⟨1, by simpa using h0, by simpa using hc⟩

end MultiplePrimeToPChoice

theorem thetaRatiosSeparable_of (hQq : Qq) : Sv := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT X Y q q' hXq hYq hY0
  haveI : CharP K p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hcx := (hQq p K k Ω hp hU h T hT).1
  obtain ⟨n1, hn1, hX1, hq1⟩ := hXq
  obtain ⟨n2, hn2, hY2, hq2⟩ := hYq
  obtain ⟨t, ht1, ht2⟩ := MultiplePrimeToPChoice.choose_t hp (fun hd => (hp.dvd_mul.1 hd).elim hn1 hn2)
  set n := n1 * n2 * t with hn
  have eX : n = (n2 * t) * n1 := by rw [hn]; ring
  have eY : n = (n1 * t) * n2 := by rw [hn]; ring
  have hnX : n • X ∈ T.Λ := by rw [eX, mul_smul]; exact T.Λ.nsmul_mem hX1 _
  have hnY : n • Y ∈ T.Λ := by rw [eY, mul_smul]; exact T.Λ.nsmul_mem hY2 _
  have hqX : q ^ (n ^ 2) = T.cx (n • X) := by
    rw [eX, mul_smul, hcx _ _ hX1, ← hq1, ← pow_mul, mul_pow, mul_comm ((n2 * t) ^ 2)]
  have hqY : q' ^ (n ^ 2) = T.cx (n • Y) := by
    rw [eY, mul_smul, hcx _ _ hY2, ← hq2, ← pow_mul, mul_pow, mul_comm ((n1 * t) ^ 2)]
  have hq0 : q ≠ 0 := by
    have hn10 : n1 ≠ 0 := by rintro rfl; exact hn1 (dvd_zero p)
    intro h0; rw [h0, zero_pow (pow_ne_zero 2 hn10)] at hq1
    exact (show T.cx (n1 • X) ≠ 0 by unfold ThetaVarietyData.cx; split_ifs <;> simp) hq1.symm
  have hq0' : q' ≠ 0 := by
    have hn20 : n2 ≠ 0 := by rintro rfl; exact hn2 (dvd_zero p)
    intro h0; rw [h0, zero_pow (pow_ne_zero 2 hn20)] at hq2
    exact (show T.cx (n2 • Y) ≠ 0 by unfold ThetaVarietyData.cx; split_ifs <;> simp) hq2.symm
  by_cases hX0 : T.ϑ X = 0
  · rw [hX0, zero_div, zero_div]
    simpa using isSeparable_algebraMap (F := K) (K := Ω) 0
  have hXs := ThetaTorsionNonvanishing.ne_succ hT hnX hX0
  have hYs := ThetaTorsionNonvanishing.ne_succ hT hnY hY0
  have iX := ThetaTorsionNonvanishing.ident hp hT hnX hq0 hqX
  have iY := ThetaTorsionNonvanishing.ident hp hT hnY hq0' hqY
  have hA : Even ((n + 1) * (n + 2)) := Nat.even_mul_succ_self (n + 1)
  have hB : Even (n * (n + 1)) := Nat.even_mul_succ_self n
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hab : a + b = (n + 1) ^ 2 := by nlinarith
  have hab' : a = b + (n + 1) := by nlinarith
  have hR := NetMembership.net_mem hT quadraticProductRelation_holds X Y n a b hab hab' hX0 hXs hY0 hYs
  have hF : (⨆ j, T.fl (![X, Y] j)) ≤ separableClosure K Ω := by
    refine iSup_le fun j => SeparableClosureCriteria.le_sepCl fun z hz => ?_
    have hm : n • (![X, Y] j) ∈ T.Λ := by fin_cases j <;> simpa
    have := hT.o12 n (fun hd => ht1 (by rwa [hn] at hd)) (![X, Y] j) z hz
    rw [hT.o5c _ hm] at this
    exact SeparableClosureCriteria.sep_of_bot this
  have hRs := hF hR
  set r := (T.ϑ X / q) / (T.ϑ Y / q') with hr
  have hpow : r ^ (n ^ 2 * (n + 2)) =
      ((T.ϑ X ^ ((n + 1) ^ 2) / T.ϑ ((n + 1) • X)) /
        (T.ϑ Y ^ ((n + 1) ^ 2) / T.ϑ ((n + 1) • Y))) ^ n := by
    have a1 : (T.ϑ X / q) ^ (n ^ 2 * (n + 2)) = T.ϑ X ^ (n * (n + 1) ^ 2) / T.ϑ ((n + 1) • X) ^ n :=
      eq_div_of_mul_eq (pow_ne_zero _ hXs) iX
    have a2 : (T.ϑ Y / q') ^ (n ^ 2 * (n + 2)) = T.ϑ Y ^ (n * (n + 1) ^ 2) / T.ϑ ((n + 1) • Y) ^ n :=
      eq_div_of_mul_eq (pow_ne_zero _ hYs) iY
    rw [hr, div_pow, a1, a2, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm n]
  have hsep : IsSeparable K (r ^ (n ^ 2 * (n + 2))) := by
    rw [hpow]; exact (mem_separableClosure_iff).1 (pow_mem hRs n)
  have hN : ¬ p ∣ n ^ 2 * (n + 2) := by
    intro hd
    rcases hp.dvd_mul.1 hd with h1 | h1
    · exact ht1 (hp.dvd_of_dvd_pow h1)
    · exact ht2 h1
  exact SeparableClosureCriteria.sep_of_pow hN hsep

end PadicSections.G.ZarhinThetaJacobians
