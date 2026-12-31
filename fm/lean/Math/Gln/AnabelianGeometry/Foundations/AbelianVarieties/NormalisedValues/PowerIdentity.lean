import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ValuationInequalities

noncomputable section

open Classical

namespace PadicSections.G.PowerIdentity

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.ValuesInBaseField PadicSections.G.IteratedTranslation PadicSections.G.ValuationBoundOfPower

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem idx {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hQ1 : ∀ (a : ℕ) (y : T.M), y ∈ T.Λ → T.cx (a • y) = T.cx y ^ (a ^ 2)) (hS0c : S0c)
    (l e m : ℕ) (hl : l.Prime) (he : e.Prime) (hpl : l ≠ p) (hpe : e ≠ p) (hm : 1 ≤ m)
    (W : AddSubgroup T.M) (β : T.M) (f : T.M → Ω) (hSy : IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f)
    (hNzH : ∀ (X : T.M) (q : Ω), IsNormalisingRoot p T (X + β) q → IsSumOfNormalisedThetaValues p T (f X / q ^ (l ^ (2 * m))))
    (b c : T.M) (hb : e ^ 2 • b ∈ T.Λ) (nc : ℕ) (hnc : ¬ p ∣ nc) (hcn : nc • c ∈ T.Λ) (a : Ω)
    (hPK : (fun g : T.M → Ω => a • T.Tr (e ^ 2 * l ^ (2 * m)) b g)^[e ^ 2] (fun Y => f Y ^ (e ^ 2)) =
      fun Y => f Y ^ (e ^ 2)) :
    ∃ z : Ω, IsSumOfNormalisedThetaValues p T z ∧
      (a * T.Tr (e ^ 2 * l ^ (2 * m)) b (fun Y => f Y ^ (e ^ 2)) c) ^ (2 * (e ^ 2 * (nc * l ^ (2 * m + 1))) ^ 2) =
        z ^ (2 * e ^ 2 * (e ^ 2 * (nc * l ^ (2 * m + 1))) ^ 2) *
          T.cx ((e ^ 2 * (nc * l ^ (2 * m + 1))) • (c + β)) ^ (2 * l ^ (2 * m) * e ^ 2) := by
  set ν := l ^ (2 * m) with hνdef
  set n₁ := nc * l ^ (2 * m + 1) with hn₁
  set n := e ^ 2 * n₁ with hn
  have hν : 2 ≤ ν := le_trans hl.two_le (Nat.le_self_pow (by omega) l)
  have hcl := (c0_of p K k Ω hp hU).1
  have hβf : T.IsFixedOverSubfield (k0 K k Ω) (ν • β) := galoisFixed_nsmul₃ T _ _ β hSy.1
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun σ _ => smul_zero σ
  have hper := ((hS0c p K k Ω hp hU h T hT _ hcl).1 ν (ν • β) 0 f hν hβf h0 hSy.2.2.1).2.2.2
  set y := e ^ 2 • b with hydef
  have hz : (e ^ 2 * ν) • b = ν • y := by rw [hydef, smul_smul, mul_comm]
  have hzΛ : (e ^ 2 * ν) • b ∈ T.Λ := by rw [hz]; exact T.Λ.nsmul_mem hb _
  set Cy := T.cx y with hCy
  set χc := T.χx y c with hχc
  set χβ := T.χx y β with hχβ
  set P := ∏ i ∈ Finset.range (e ^ 2), T.χx ((e ^ 2 * ν) • b) (i • b) with hPdef
  have hCy0 : Cy ≠ 0 := thetaMultiplier_ne_zero₃ T y
  have hχc0 : χc ≠ 0 := chi_ne T y c
  have hχβ0 : χβ ≠ 0 := chi_ne T y β
  obtain ⟨X0, hX0⟩ : ∃ X0, f X0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hSy.2.2.2.1 (funext hc)
  have h1 : a ^ (e ^ 2) * Cy ^ (ν * e ^ 2) * χβ ^ (ν * e ^ 2) = P := by
    have E := congrFun hPK X0
    rw [iter_smul] at E
    simp only [Pi.smul_apply, smul_eq_mul] at E
    rw [iter_tr, hper X0 _ hb] at E
    have hprod : ∏ i ∈ Finset.range (e ^ 2), T.χx ((e ^ 2 * ν) • b) (X0 + i • b) =
        (T.χx y X0 ^ ν) ^ (e ^ 2) * P := by
      simp only [thetaCharacter_add_right T _ hzΛ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hPdef, hz, thetaCharacter_nsmul_left₂ T _ hb ν X0]
    rw [hprod, thetaCharacter_add_right T _ hb, thetaCharacter_nsmul_right₂ T _ hb, thetaCharacter_nsmul_right₂ T _ hb] at E
    have hX := chi_ne T y X0
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => chi_ne T _ _
    rw [mul_div_assoc', div_eq_iff (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hX)) hP0)] at E
    have hF : f X0 ^ (e ^ 2) * T.χx y X0 ^ (ν * e ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hX0) (pow_ne_zero _ hX)
    apply mul_left_cancel₀ hF
    linear_combination E
  have hself : T.χx y b ^ (e ^ 2) = Cy ^ 2 := by
    have hs := chi_self T hT hQ1 y hb
    have e2 : T.χx y y = T.χx y b ^ (e ^ 2) := by
      rw [show T.χx y y = T.χx y (e ^ 2 • b) from rfl, thetaCharacter_nsmul_right₂ T _ hb]
    rw [← e2, hs]
  have hPν : P = T.χx y b ^ ((∑ i ∈ Finset.range (e ^ 2), i) * ν) := by
    rw [hPdef, hz, Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [thetaCharacter_nsmul_left₂ T _ hb, thetaCharacter_nsmul_right₂ T _ hb, ← pow_mul]
  have hS2 := Finset.sum_range_id_mul_two (e ^ 2)
  have hN1 : e ^ 2 - 1 + 1 = e ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ he.pos)
  have h2 : P ^ 2 * Cy ^ (2 * ν) = Cy ^ (2 * ν * e ^ 2) := by
    have e3 : P ^ 2 = (T.χx y b ^ (e ^ 2)) ^ ((e ^ 2 - 1) * ν) := by
      rw [hPν, ← pow_mul, ← pow_mul]
      congr 1
      rw [mul_comm _ 2, ← mul_assoc, mul_comm 2, hS2, mul_assoc]
    rw [e3, hself, ← pow_mul, ← pow_add]
    congr 1
    conv_rhs => rw [← hN1]
    ring
  have h3 : (a * T.Tr (e ^ 2 * ν) b (fun Y => f Y ^ (e ^ 2)) c) * χc ^ ν = a * f (c + b) ^ (e ^ 2) := by
    simp only [ThetaVarietyData.Tr]
    rw [hz, thetaCharacter_nsmul_left₂ T _ hb, ← hχc]
    field_simp
  have hpn : ¬ p ∣ n := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h' | h'
    · exact hpe ((Nat.prime_dvd_prime_iff_eq hp he).1 (hp.dvd_of_dvd_pow h')).symm
    · rcases (Nat.Prime.dvd_mul hp).1 h' with h'' | h''
      · exact hnc h''
      · exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h'')).symm
  have hn0 : n ≠ 0 := by
    rintro h'
    exact hpn (h' ▸ dvd_zero p)
  have hnb : n • b = n₁ • y := by
    simp only [hn, hydef, smul_smul, mul_comm]
  have hnbΛ : n • b ∈ T.Λ := by rw [hnb]; exact T.Λ.nsmul_mem hb _
  have hnc' : n • c = (e ^ 2 * l ^ (2 * m + 1)) • (nc • c) := by
    rw [smul_smul]
    congr 1
    simp only [hn, hn₁]
    ring
  have hnβ : n • β = (e ^ 2 * nc) • ((l * ν) • β) := by
    rw [smul_smul]
    congr 1
    simp only [hn, hn₁, hνdef]
    ring
  have hZΛ : n • (c + β) ∈ T.Λ := by
    rw [smul_add, hnc', hnβ]
    exact T.Λ.add_mem (T.Λ.nsmul_mem hcn _) (T.Λ.nsmul_mem hSy.2.1 _)
  have hsplit : n • (c + b + β) = n • (c + β) + n • b := by
    rw [smul_add, smul_add, smul_add]
    abel
  have hmem : n • (c + b + β) ∈ T.Λ := by rw [hsplit]; exact T.Λ.add_mem hZΛ hnbΛ
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (T.cx (n • (c + b + β))) (pow_pos (Nat.pos_of_ne_zero hn0) 2)
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero 2 hn0)] at hq
    exact thetaMultiplier_ne_zero₃ T _ hq.symm
  have hNz : IsSumOfNormalisedThetaValues p T (f (c + b) / q ^ ν) := hNzH (c + b) q ⟨n, hpn, hmem, hq⟩
  refine ⟨f (c + b) / q ^ ν, hNz, ?_⟩
  have h4 : f (c + b) = f (c + b) / q ^ ν * q ^ ν := by field_simp
  have h5 : q ^ ((e ^ 2 * n₁) ^ 2) = T.cx (n • (c + β)) * Cy ^ (n₁ ^ 2) * (χc * χβ) ^ (n₁ * (e ^ 2 * n₁)) := by
    rw [show (e ^ 2 * n₁) ^ 2 = n ^ 2 from rfl, hq, hsplit, thetaMultiplier_add T hT _ _ hZΛ hnbΛ, hnb, hQ1 n₁ y hb,
      chi_symm T hT _ _ hZΛ (T.Λ.nsmul_mem hb n₁), thetaCharacter_nsmul_left₂ T _ hb, thetaCharacter_nsmul_right₂ T _ hb, thetaCharacter_add_right T _ hb]
    rw [← pow_mul]
    ring
  exact key_alg _ a (f (c + b)) _ q _ Cy χc χβ P ν e n₁ hCy0 hχc0 hχβ0 h1 h2 h3 h4 h5

end PadicSections.G.PowerIdentity
