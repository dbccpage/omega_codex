import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.Statement
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.F8A_gauss

theorem w_pow {Λ : Type} [CommRing Λ] (w : Λ → ℝ) (hmul : ∀ a b, w (a * b) = w a * w b) (h1 : w 1 = 1)
    (a : Λ) (n : ℕ) : w (a ^ n) = w a ^ n := by
  induction n with
  | zero => simp [h1]
  | succ n ih => rw [pow_succ, hmul, ih, pow_succ]

theorem w_eq (p : ℕ) [Fact p.Prime] {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [IsIntegrallyClosed Λ]
    (Q : Ideal Λ) [Q.IsPrime] (hQ : Q.height = 1)
    (w : Λ → ℝ) (hnn : ∀ a, 0 ≤ w a) (hmul : ∀ a b, w (a * b) = w a * w b) (hone : ∀ s ∉ Q, w s = 1)
    (hwp : w p = (p : ℝ)⁻¹) (hp0 : (p : Λ) ≠ 0) (g : Λ) (hg : g ≠ 0) :
    w g = (p : ℝ) ^ (-ArtinGalois.FA.valAt p Q g) := by
  have := ArtinSoluble.CA.isDiscreteValuationRing_of_height_one Q hQ
  set L := Localization.AtPrime Q
  have h1 : w 1 = 1 := hone 1 (Ideal.IsPrime.ne_top' ∘ (Ideal.eq_top_iff_one Q).2)
  have hinj : Function.Injective (algebraMap Λ L) :=
    IsLocalization.injective L Q.primeCompl_le_nonZeroDivisors
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible L
  obtain ⟨⟨a0, s0⟩, hs⟩ := IsLocalization.mk'_surjective Q.primeCompl ϖ
  change IsLocalization.mk' L a0 s0 = ϖ at hs
  have key : ∀ h : Λ, h ≠ 0 → w h = w a0 ^ (Ring.ord L (algebraMap Λ L h)).toNat := by
    intro h hh
    have hne : algebraMap Λ L h ≠ 0 := fun H => hh (hinj (H.trans (map_zero _).symm))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne hϖ
    have hx : algebraMap Λ L h = ↑u⁻¹ * ϖ ^ n := by
      rw [← hu, mul_comm, mul_assoc, Units.mul_inv, mul_one]
    have hord : (Ring.ord L (algebraMap Λ L h)).toNat = n := by
      rw [Ring.ord_eq_addVal, IsDiscreteValuationRing.addVal_def _ u⁻¹ hϖ n hx]
      rfl
    rw [hord]
    obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.mk'_surjective Q.primeCompl (↑u⁻¹ : L)
    change IsLocalization.mk' L b t = ↑u⁻¹ at hbt
    have hb : b ∈ Q.primeCompl := by
      rw [← IsLocalization.AtPrime.isUnit_mk'_iff L Q b t, hbt]; exact Units.isUnit _
    have e1 : algebraMap Λ L h = IsLocalization.mk' L (b * a0 ^ n) (t * s0 ^ n) := by
      rw [IsLocalization.mk'_mul, IsLocalization.mk'_pow, hbt, hs, hx]
    rw [← IsLocalization.mk'_one (M := Q.primeCompl), IsLocalization.mk'_eq_iff_eq] at e1
    have e2 := hinj e1
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow] at e2
    have := congrArg w e2
    rw [hmul, hmul, hmul, w_pow w hmul h1, w_pow w hmul h1, hone _ t.2, hone _ s0.2, hone _ hb] at this
    simpa using this
  have hp := key p hp0
  have hg' := key g hg
  rw [hwp] at hp
  set np := (Ring.ord L (algebraMap Λ L p)).toNat
  set ng := (Ring.ord L (algebraMap Λ L g)).toNat
  have hnp : np ≠ 0 := by
    intro H; rw [H, pow_zero] at hp
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact absurd hp (ne_of_lt (inv_lt_one_of_one_lt₀ this))
  have hval : ArtinGalois.FA.valAt p Q g = (ng : ℝ) / (np : ℝ) := by
    unfold ArtinGalois.FA.valAt
    rw [show ((p : ℕ) : L) = algebraMap Λ L (p : Λ) by simp]
  rw [hval, hg', Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), hp,
    ← Real.rpow_natCast (w a0) np, ← Real.rpow_mul (hnn a0), ← Real.rpow_natCast (w a0) ng]
  congr 1
  field_simp


theorem center_eq {A Λ : Type} [CommRing A] [CommRing Λ] [Algebra A Λ] (P : Ideal A) (Q : Ideal Λ) [Q.IsPrime]
    (w : Λ → ℝ) (hle : ∀ a, w a ≤ 1) (hnn : ∀ a, 0 ≤ w a) (hmul : ∀ a b, w (a * b) = w a * w b)
    (hadd : ∀ a b, w (a + b) ≤ max (w a) (w b)) (h1 : w 1 = 1) (h0 : w 0 = 0)
    (hP : ∀ a, w (algebraMap A Λ a) < 1 ↔ a ∈ P) (f : Λ) (hf : w f = 1)
    (hfQ : ∀ Q' : Ideal Λ, Q'.IsPrime → Q'.comap (algebraMap A Λ) = P → Q' ≠ Q → f ∈ Q') :
    ∀ s ∉ Q, w s = 1 := by
  let Qc : Ideal Λ :=
    { carrier := {a | w a < 1}
      add_mem' := fun {a b} ha hb => lt_of_le_of_lt (hadd a b) (max_lt ha hb)
      zero_mem' := by show w 0 < 1; rw [h0]; exact one_pos
      smul_mem' := fun c {a} ha => by
        show w (c * a) < 1
        rw [hmul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (hnn a) (hle c)) ha }
  have hmem : ∀ a, a ∈ Qc ↔ w a < 1 := fun a => Iff.rfl
  have hprime : Qc.IsPrime := by
    refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
    · have := (hmem 1).1 ((Ideal.eq_top_iff_one _).1 h); rw [h1] at this; exact lt_irrefl _ this
    · rw [hmem, hmul] at hab
      by_contra H
      rw [not_or, hmem, hmem, not_lt, not_lt] at H
      have ha : w a = 1 := le_antisymm (hle a) H.1
      have hb : w b = 1 := le_antisymm (hle b) H.2
      rw [ha, hb, one_mul] at hab; exact lt_irrefl _ hab
  have hcomap : Qc.comap (algebraMap A Λ) = P := by
    ext a; rw [Ideal.mem_comap, hmem, hP]
  have hQc : Qc = Q := by
    by_contra H
    have := (hmem f).1 (hfQ Qc hprime hcomap H)
    rw [hf] at this; exact lt_irrefl _ this
  intro s hs
  rw [← hQc, hmem, not_lt] at hs
  exact le_antisymm (hle s) hs

theorem v_le_one_int {R K : Type} [CommRing R] [Field K] (v : Valuation K NNReal) (ψ : R →+* K)
    (hψ : ∀ c, v (ψ c) ≤ 1) (P : Polynomial R) (hP : P.Monic) (y : K) (hy : P.eval₂ ψ y = 0) : v y ≤ 1 := by
  by_contra H
  rw [not_le] at H
  have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero] at H; exact absurd H (not_lt.2 zero_le)
  rw [hP.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hy
  have hlt : v (∑ i ∈ Finset.range P.natDegree, Polynomial.eval₂ ψ y (Polynomial.C (P.coeff i) * Polynomial.X ^ i)) <
      v (y ^ P.natDegree) := by
    refine Valuation.map_sum_lt' v (by rw [map_pow]; exact pow_pos (lt_trans zero_lt_one H) _) fun i hi => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hψ _))
      (pow_lt_pow_right₀ H (Finset.mem_range.1 hi))
  have := Valuation.map_add_eq_of_lt_left v hlt
  rw [hy, map_zero, map_pow] at this
  exact pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hy0) this.symm

end ArtinGaloisProofs.F8A_gauss
