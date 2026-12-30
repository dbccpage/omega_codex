import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.PrescribedActions

set_option autoImplicit false

open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.b1_i9onto
open ArtinGalois.Data
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine cyc)

lemma step_le {p : ℕ} {T T' : Finset ℕ} {Fs F F' : Fld} (h : Step p T T' Fs F F') : F ≤ F' := h.1.1

section base
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}

lemma ω_ne (g : AbsGaloisRat) : ((d2.ω g : ℤ) : ZMod p) ≠ 0 := by
  unfold I2.ω quad
  split_ifs <;> simp

lemma base (d6 : I6 d5) {σ1 σ2 σ4 : AbsGaloisRat} (σ3 : AbsGaloisRat) (hs1 : σ1 ∈ Gal d1.Q') (hs2 : σ2 ∈ Gal d2.kp)
    (hs4 : σ4 ∈ Gal d2.kp) :
    ∃ h ∈ Gal d2.kp, h ∈ Gal d1.Q' ∧ (∀ x ∈ d1.L, h x = σ1 x) ∧ (∀ x ∈ d2.k, h x = σ2 x) ∧
      (∀ x ∈ cyc p, h x = σ3 x) ∧ ∀ x ∈ d6.Mt, h x = σ4 x := by
  have sqm : ∀ a : ℚ, ArtinGalois.Data.sq a ∈ sqrtF a := fun a => IntermediateField.mem_adjoin_simple_self ℚ _
  have k1 : sqrtF (-(d2.q1 : ℚ)) ≤ d2.k := le_sup_left.trans le_sup_left
  have k2 : sqrtF (-(d2.q2 : ℚ)) ≤ d2.k := le_sup_right.trans le_sup_left
  have k4 : sqrtF ((d2.l1 : ℚ) * d2.l2) ≤ d2.k := le_sup_right
  have kk' : d2.k ≤ d2.k' := le_sup_left
  have k3 : sqrtF (d2.l1 : ℚ) ≤ d2.k' := le_sup_right
  have toLk : d2.k' ≤ d1.L ⊔ d2.k' := le_sup_right
  have s1 : d1.L ⊔ d2.k' ≤ (d1.L ⊔ d2.k') ⊔ cyc p := le_sup_left
  have s2 : cyc p ≤ (d1.L ⊔ d2.k') ⊔ cyc p := le_sup_right
  have s3 : d1.L ≤ d1.L ⊔ d2.k' := le_sup_left
  obtain ⟨h, hL, e1, e2, e3, e4⟩ := signs (d2 := d2) σ1 σ2 σ4
  obtain ⟨P, hP, hpP⟩ := DworkFamily.ClearedFamilyPolarisation.ex_over (Fact.out : p.Prime)
  obtain ⟨i, hiI, hic⟩ := PolarisedDeformation.ha.cycTot p Fact.out P hP hpP (h⁻¹ * σ3)
  have ifix : ∀ x ∈ d1.L ⊔ d2.k', i x = x := fun x hx => by
    simpa using d3.unr P hP hpP i hiI 1 x hx
  have h5c : ∀ x ∈ cyc p, (h * i) x = σ3 x := fun x hx => by
    have e : (i⁻¹ * (h⁻¹ * σ3)) x = x := CharactersWithLocalConditions.mem_Gal.1 hic x (by exact hx)
    calc (h * i) x = (h * i) ((i⁻¹ * (h⁻¹ * σ3)) x) := by rw [e]
      _ = σ3 x := by rw [← AlgEquiv.mul_apply, show h * i * (i⁻¹ * (h⁻¹ * σ3)) = σ3 by group]
  have h5e : ∀ x ∈ d1.L ⊔ d2.k', (h * i) x = h x := fun x hx => by rw [AlgEquiv.mul_apply, ifix x hx]
  have h5k : σ2⁻¹ * (h * i) ∈ Gal d2.k := by
    show σ2⁻¹ * (h * i) ∈ CharactersWithLocalConditions.Gal ((sqrtF (-(d2.q1 : ℚ)) ⊔ sqrtF (-(d2.q2 : ℚ))) ⊔
      sqrtF ((d2.l1 : ℚ) * d2.l2))
    refine AutomorphyLiftingStatement.mem_Gal_sup.2 ⟨AutomorphyLiftingStatement.mem_Gal_sup.2 ⟨?_, ?_⟩, ?_⟩ <;>
      refine ArtinGaloisProofs.b1_i3inf.mem_gal_sqrtField_iff₂.2 (fix_of ?_)
    · rw [h5e _ (toLk (kk' (k1 (sqm _)))), e1]
    · rw [h5e _ (toLk (kk' (k2 (sqm _)))), e2]
    · rw [h5e _ (toLk (kk' (k4 (sqm _)))), e4]
  have h5kp : h * i ∈ Gal d2.kp := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    rw [agree_of h5k x (ArtinGaloisProofs.RelativeIndexOrder.plusField_le_baseField hx)]
    exact CharactersWithLocalConditions.mem_Gal.1 hs2 x hx
  obtain ⟨P6, hP6, hram⟩ := d6.ram
  obtain ⟨g0, hg0, hc0⟩ : ∃ g0 ∈ Ine P6 ⊓ Gal d2.kp, d6.c g0 ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hram ⟨0, fun g hg => by simp [hn g hg]⟩
  have hfixCompositum : ∀ x ∈ (d1.L ⊔ d2.k') ⊔ cyc p, g0 x = x := fun x hx => by
    simpa using d6.new.2.2.2 P6 hP6.1 hP6.2 g0 hg0.1 1 x hx
  have hpowFixCompositum : ∀ n : ℕ, ∀ x ∈ (d1.L ⊔ d2.k') ⊔ cyc p, (g0 ^ n) x = x := fun n x hx =>
    CharactersWithLocalConditions.mem_Gal.1 (pow_mem (CharactersWithLocalConditions.mem_Gal.2 hfixCompositum) n) x hx
  have sl1 : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ (d1.L ⊔ d2.k') ⊔ cyc p := s1 (toLk (k3 (sqm _)))
  have ωpow : ∀ n : ℕ, d2.ω (g0 ^ n) = 1 := fun n => by
    unfold I2.ω quad
    rw [if_pos (hpowFixCompositum n _ sl1)]
  have w1 : d2.ω 1 = 1 := by simpa using ωpow 0
  have cpow : ∀ n : ℕ, d6.c (g0 ^ n) = n * d6.c g0 := by
    intro n
    induction n with
    | zero =>
      have e := d6.cocyc 1 (one_mem _) 1 (one_mem _)
      rw [one_mul, w1] at e
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      push_cast at e
      linear_combination -e
    | succ n ih =>
      rw [pow_succ, d6.cocyc _ (pow_mem hg0.2 n) _ hg0.2, ωpow n, ih]
      push_cast
      ring
  have hu : ((d2.ω (h * i) : ℤ) : ZMod p) * d6.c g0 ≠ 0 := mul_ne_zero (ω_ne _) hc0
  obtain ⟨j, hj⟩ : ∃ j : ℕ, d6.c (h * i) + ((d2.ω (h * i) : ℤ) : ZMod p) * (j * d6.c g0) = d6.c σ4 :=
    ⟨((d6.c σ4 - d6.c (h * i)) * (((d2.ω (h * i) : ℤ) : ZMod p) * d6.c g0)⁻¹).val, by
      rw [ZMod.natCast_zmod_val]
      linear_combination (d6.c σ4 - d6.c (h * i)) * mul_inv_cancel₀ hu⟩
  have h6e : ∀ x ∈ (d1.L ⊔ d2.k') ⊔ cyc p, (h * i * g0 ^ j) x = (h * i) x := fun x hx => by
    rw [AlgEquiv.mul_apply, hpowFixCompositum j x hx]
  have h6kp : h * i * g0 ^ j ∈ Gal d2.kp := mul_mem h5kp (pow_mem hg0.2 j)
  have hc6 : d6.c (h * i * g0 ^ j) = d6.c σ4 := by
    rw [d6.cocyc _ h5kp _ (pow_mem hg0.2 j), cpow j]
    exact hj
  have h6l1 : (h * i * g0 ^ j) (ArtinGalois.Data.sq (d2.l1 : ℚ)) = σ4 (ArtinGalois.Data.sq (d2.l1 : ℚ)) := by
    rw [h6e _ sl1, h5e _ (toLk (k3 (sqm _))), e3]
  have hM : σ4⁻¹ * (h * i * g0 ^ j) ∈ Gal d6.Mt := by
    refine (d6.hMt _).2 ⟨mul_mem (inv_mem hs4) h6kp, ?_, ?_⟩
    · have e := d6.cocyc σ4 hs4 _ (mul_mem (inv_mem hs4) h6kp)
      rw [mul_inv_cancel_left, hc6] at e
      have e' : ((d2.ω σ4 : ℤ) : ZMod p) * d6.c (σ4⁻¹ * (h * i * g0 ^ j)) = 0 := by
        linear_combination -e
      exact (mul_eq_zero.1 e').resolve_left (ω_ne _)
    · unfold I2.ω quad
      rw [if_pos (fix_of h6l1)]
  have h6L : ∀ x ∈ d1.L, (h * i * g0 ^ j) x = σ1 x := fun x hx => by
    rw [h6e _ (s1 (s3 hx)), h5e _ (s3 hx), hL x hx]
  refine ⟨h * i * g0 ^ j, h6kp, CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_, h6L, fun x hx => ?_, fun x hx => ?_,
    agree_of hM⟩
  · rw [h6L x (d1.le hx)]
    exact CharactersWithLocalConditions.mem_Gal.1 hs1 x hx
  · rw [h6e _ (s1 (toLk (kk' hx)))]
    exact agree_of h5k x hx
  · rw [h6e _ (s2 hx)]
    exact h5c x hx

end base
end ArtinGaloisProofs.b1_i9onto
