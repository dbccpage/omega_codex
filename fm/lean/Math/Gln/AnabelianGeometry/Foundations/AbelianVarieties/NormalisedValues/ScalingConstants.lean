import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.IteratedTranslation

noncomputable section

open Classical

namespace PadicSections.G.ScalingConstants

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.ValuesInBaseField PadicSections.G.IteratedTranslation

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem thetaMultiplier_mem_base_of_galoisFixed {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (y : T.M) (hy : y ∈ T.Λ) (hyf : T.IsFixedOverSubfield (k0 K k Ω) y) : T.cx y ∈ k0 K k Ω := by
  have hp1 : ∀ n ∈ ({1} : Finset ℤ), ¬ (p : ℤ) ∣ n := by
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact_mod_cast hp.not_dvd_one
  obtain ⟨A, hA, hne⟩ := hT.o11 {0} {1} hp1
  have hA0 : T.ϑ A ≠ 0 := by simpa using hne 0 (by simp) 1 (by simp)
  have e1 : T.ϑ (A + y) = ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) * T.χv ⟨y, hy⟩ A * T.ϑ A := hT.o1 A ⟨y, hy⟩
  have hcx : T.cx y = ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) := by simp [ThetaVarietyData.cx, hy]
  have hχ : T.χx y A = T.χv ⟨y, hy⟩ A := by simp [ThetaVarietyData.χx, hy]
  have key : T.cx y = T.ϑ (A + y) / (T.χx y A * T.ϑ A) := by
    rw [e1, hcx, hχ]
    have : T.χv ⟨y, hy⟩ A ≠ 0 := by simp [ThetaVarietyData.χv]
    field_simp
  rw [key]
  exact div_mem (theta_mem hp hU T hT _ (galoisFixed_add₃ T _ A y hA hyf))
    (mul_mem (chi_mem hp hU T hT y A hyf hA) (theta_mem hp hU T hT _ hA))

theorem scalingExistence_of (hS0c : S0c) : ScalingExistence := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb m W β f hL
  obtain ⟨hm, -, -, hSy, -⟩ := hL
  have hν : 2 ≤ l ^ (2 * m) := le_trans hl.two_le (Nat.le_self_pow (by omega) l)
  have hcl := (c0_of p K k Ω hp hU).1
  have hβ : T.IsFixedOverSubfield (k0 K k Ω) (l ^ (2 * m) • β) := galoisFixed_nsmul₃ T _ _ β hSy.1
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun σ _ => smul_zero σ
  have hper := ((hS0c p K k Ω hp hU h T hT _ hcl).1 (l ^ (2 * m)) (l ^ (2 * m) • β) 0 f hν hβ h0
    hSy.2.2.1).2.2.2
  have key : ∀ j, ∃ a : Ω, (a ∈ k0 K k Ω ∧ a ≠ 0) ∧
      (fun g : T.M → Ω => a • T.Tr (e ^ 2 * l ^ (2 * m)) (b j) g)^[e ^ 2] (fun Y => f Y ^ (e ^ 2)) =
        fun Y => f Y ^ (e ^ 2) := by
    intro j
    have hy : e ^ 2 • b j ∈ T.Λ := (hb.1 j).1
    have hbf := (hb.1 j).2
    have hyf : T.IsFixedOverSubfield (k0 K k Ω) (e ^ 2 • b j) := galoisFixed_nsmul₃ T _ _ _ hbf
    have hz : (e ^ 2 * l ^ (2 * m)) • b j = l ^ (2 * m) • (e ^ 2 • b j) := by
      rw [smul_smul, mul_comm]
    have hzΛ : (e ^ 2 * l ^ (2 * m)) • b j ∈ T.Λ := by rw [hz]; exact T.Λ.nsmul_mem hy _
    set s : Ω := T.cx (e ^ 2 • b j) ^ (l ^ (2 * m) * e ^ 2) *
        T.χx (e ^ 2 • b j) (l ^ (2 * m) • β) ^ (e ^ 2) /
        ∏ i ∈ Finset.range (e ^ 2), T.χx ((e ^ 2 * l ^ (2 * m)) • b j) (i • b j) with hs
    have hsm : s ∈ k0 K k Ω := by
      refine div_mem (mul_mem (pow_mem (thetaMultiplier_mem_base_of_galoisFixed hp hU T hT _ hy hyf) _)
        (pow_mem (chi_mem hp hU T hT _ _ hyf hβ) _)) (prod_mem fun i _ => ?_)
      exact chi_mem hp hU T hT _ _ (galoisFixed_nsmul₃ T _ _ _ hbf) (galoisFixed_nsmul₃ T _ _ _ hbf)
    have hP : ∏ i ∈ Finset.range (e ^ 2), T.χx ((e ^ 2 * l ^ (2 * m)) • b j) (i • b j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => chi_ne T _ _
    have hs0 : s ≠ 0 := by
      rw [hs]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (thetaMultiplier_ne_zero₃ T _)) (pow_ne_zero _ (chi_ne T _ _))) hP
    have : IsAlgClosed (k0 K k Ω) := hcl.1
    obtain ⟨z, hzz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨s⁻¹, inv_mem hsm⟩ : k0 K k Ω)
      (pow_pos he.pos 2)
    have hz' : (z : Ω) ^ (e ^ 2) = s⁻¹ := by
      have := congrArg Subtype.val hzz
      simpa using this
    refine ⟨(z : Ω), ⟨z.2, ?_⟩, ?_⟩
    · intro hz0
      rw [hz0, zero_pow (pow_pos he.pos 2).ne'] at hz'
      exact inv_ne_zero hs0 hz'.symm
    · rw [iter_smul]
      funext X
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [iter_tr, hz', hper X _ hy]
      have hprod : ∏ i ∈ Finset.range (e ^ 2), T.χx ((e ^ 2 * l ^ (2 * m)) • b j) (X + i • b j) =
          (T.χx (e ^ 2 • b j) X ^ l ^ (2 * m)) ^ (e ^ 2) *
            ∏ i ∈ Finset.range (e ^ 2), T.χx ((e ^ 2 * l ^ (2 * m)) • b j) (i • b j) := by
        simp only [thetaCharacter_add_right T _ hzΛ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        rw [hz, thetaCharacter_nsmul_left₂ T _ hy]
      rw [hprod, thetaCharacter_add_right T _ hy, thetaCharacter_nsmul_right₂ T _ hy, hs]
      have h1 := thetaMultiplier_ne_zero₃ T (e ^ 2 • b j)
      have h2 := chi_ne T (e ^ 2 • b j) X
      have h3 := chi_ne T (e ^ 2 • b j) (l ^ (2 * m) • β)
      field_simp
      ring
  choose κ hκ hκP using key
  exact ⟨κ, hκ, hκP⟩

end PadicSections.G.ScalingConstants
