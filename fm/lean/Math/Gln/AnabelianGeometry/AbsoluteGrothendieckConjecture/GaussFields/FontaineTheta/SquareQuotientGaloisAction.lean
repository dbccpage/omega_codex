import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.FirstOrderFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.PeriodRingAxioms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

theorem ainfModXiSqDataExists_holds : AbsoluteGrothendieck.GaussFields.HyodoTheorem.ainfModXiSqDataExists := by
  intro p _ CC _ _ _ _ _ S ε hε
  have hεfix := fun σ n => AbsoluteGrothendieck.GaussFields.HyodoTheorem.isometricAutFixing_fix_eps S hε σ n
  obtain ⟨hε0, hε1, hεs⟩ := hε
  have hpp : p.Prime := Fact.out
  have hp0 : 0 < ‖(p : CC)‖ := by rw [S.norm_p]; exact inv_pos.mpr (by exact_mod_cast hpp.pos)
  have hp1 : ‖(p : CC)‖ < 1 := by
    rw [S.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hpp.one_lt)
  have hpK : (p : CC) ≠ 0 := norm_pos_iff.mp hp0
  obtain ⟨hnu, hadic⟩ := ultrametricClosedUnitBallSubring_adic (p := p) hp0 hp1
  have : Fact ¬IsUnit (p : ultrametricClosedUnitBallSubring CC) := ⟨hnu⟩
  have hT := ultrametricClosedUnitBallSubring_noPTorsion (p := p) hpK
  set εb := af1_flat ε (norm_epsilon_zero_le_one ε hε0 hεs) hεs with hεb
  have hu : εb.untilt = 1 := by rw [hεb, af1_flat_untilt]; exact Subtype.ext hε0
  have hroot : tiltPthRoot p εb = af1_flat (fun n => ε (n + 1))
      (af1_roots_norm (norm_epsilon_zero_le_one ε hε0 hεs) hεs 1) (fun n => hεs (n + 1)) := by
    rw [hεb, tiltPthRoot_flat_eq_flat_shift]
  have hu1v : (((tiltPthRoot p εb).untilt : ultrametricClosedUnitBallSubring CC) : CC) = ε 1 := by
    rw [hroot, af1_flat_untilt]
  have hu1 : (tiltPthRoot p εb).untilt ≠ 1 := by
    intro h
    apply hε1
    rw [← hu1v, h]
    rfl
  obtain ⟨_, hω0, _, hkg, hker, ht⟩ := af1_omega_facts hp0 hp1 εb hu hu1
  set ω := af1_omega p εb with hωdef
  set c₁ := teichmuller p (tiltPthRoot p εb) - 1 with hc₁
  have hnzd := wittVector_mem_nonZeroDivisors_of_coeff_zero (ultrametricClosedUnitBallSubring CC) p ω hω0
  have hθω : fontaineThetaToField ω = 0 := by rw [fontaineThetaToField_apply, hkg.1]; rfl
  have hθt : ∀ x, fontaineThetaToField (teichmuller p x) = ((x.untilt : ultrametricClosedUnitBallSubring CC) : CC) := fun x => by
    rw [fontaineThetaToField_apply, fontaineTheta_teichmuller]
  have hdiv : ∀ y, fontaineThetaToField y = 0 → ∃ B, y = ω * B := by
    intro y hy
    have : y ∈ span {ω} := by
      rw [← hker, RingHom.mem_ker]
      exact Subtype.ext hy
    obtain ⟨B, hB⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨B, by rw [← hB, mul_comm]⟩
  have hkill : ∀ a ∈ span {ω ^ 2}, fontaineThetaToField a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_pow, hθω]
    ring
  let θA := Ideal.Quotient.lift (span {ω ^ 2}) (fontaineThetaToField (p := p) (K := CC)) hkill
  have hθA : ∀ x, θA (Ideal.Quotient.mk _ x) = fontaineThetaToField x := fun x => Ideal.Quotient.lift_mk _ _ _
  have hF := fun σ : AbsoluteGrothendieck.GaussFields.HyodoTheorem.isometricAutFixing S.FF =>
    af1_A2Functorial_thm p (ultrametricClosedUnitBallSubring CC) (ultrametricClosedUnitBallSubring CC) (unitBallMapOfIsometry σ.1 σ.2.1) ω ω hT hkg hkg.1
  choose α hα using hF
  have hfixroot : ∀ σ : AbsoluteGrothendieck.GaussFields.HyodoTheorem.isometricAutFixing S.FF,
      af1_tiltMap p (unitBallMapOfIsometry σ.1 σ.2.1) (tiltPthRoot p εb) = tiltPthRoot p εb := by
    intro σ
    rw [hroot, af1_tiltMap_flat]
    exact af1_flat_congr _ _ _ _ fun n => hεfix σ (n + 1)
  have hmapω : ∀ σ : AbsoluteGrothendieck.GaussFields.HyodoTheorem.isometricAutFixing S.FF,
      WittVector.map (af1_tiltMap p (unitBallMapOfIsometry σ.1 σ.2.1)) ω = ω := by
    intro σ
    rw [hωdef, af1_omega, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, map_teichmuller, hfixroot]
  have hmapc : ∀ σ : AbsoluteGrothendieck.GaussFields.HyodoTheorem.isometricAutFixing S.FF,
      WittVector.map (af1_tiltMap p (unitBallMapOfIsometry σ.1 σ.2.1)) c₁ = c₁ := by
    intro σ
    rw [hc₁, map_sub, map_one, map_teichmuller, hfixroot]
  refine ⟨_, inferInstance, θA, Ideal.Quotient.mk _ ω, Ideal.Quotient.mk _ c₁, α, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hθA, hθω]
  · rw [hθA, hc₁, map_sub, map_one, hθt, hu1v]
    exact sub_ne_zero.mpr hε1
  · intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hθA, hθA, ← map_mul, ← map_mul, Ideal.Quotient.eq]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
      have h2 : (x - y - c * ω) * ω = 0 := by linear_combination -hc
      have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h2
      have : fontaineThetaToField (x - y) = 0 := by
        rw [show x - y = c * ω by linear_combination h3, map_mul, hθω, mul_zero]
      rw [map_sub] at this
      exact sub_eq_zero.mp this
    · intro h
      obtain ⟨d, hd⟩ := hdiv (x - y) (by rw [map_sub, h, sub_self])
      exact Ideal.mem_span_singleton'.mpr ⟨d, by rw [← mul_sub, hd]; ring⟩
  · intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hθA] at hx
    obtain ⟨B, rfl⟩ := hdiv x hx
    exact ⟨Ideal.Quotient.mk _ B, by rw [map_mul]⟩
  · intro σ x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hα, hθA, hθA, fontaineThetaToField_apply, fontaineThetaToField_apply]
    have := RingHom.congr_fun (af1_ThetaNatural_thm p (ultrametricClosedUnitBallSubring CC) (ultrametricClosedUnitBallSubring CC)
      (unitBallMapOfIsometry σ.1 σ.2.1)) x
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    rw [this]
    rfl
  · intro σ
    rw [hα, hmapω]
  · intro σ
    rw [map_mul, hα, hα, hmapω, hmapc]
  · intro a ra κa ha hra hkum
    obtain ⟨hra0, hras⟩ := hra
    have h0 : ‖ra 0‖ ≤ 1 := by rw [hra0]; exact ha
    set rb := af1_flat ra h0 hras with hrb
    refine ⟨Ideal.Quotient.mk _ (teichmuller p rb), ?_, fun σ => ?_⟩
    · rw [hθA, hθt, hrb, af1_flat_untilt]
      exact hra0
    · obtain ⟨B₀, hB₀, hθB₀⟩ := af1_kummer_W ε hε0 hεs hp0 hp1 hε1 S.zp S.zp_cont (κa σ)
      have hσr : af1_tiltMap p (unitBallMapOfIsometry σ.1 σ.2.1) rb = af1_E ε hε0 hεs (κa σ) * rb := by
        rw [hrb, af1_tiltMap_flat, af1_E, ← af1_flat_mul (h0'' := by
          rw [hε0, one_pow, one_mul]; exact h0)
          (hrs := fun n => by rw [mul_pow, epsilon_pow_toZModPow_succ_pow ε hε0 hεs, hras])]
        exact af1_flat_congr _ _ _ _ fun n => hkum σ n
      have key : teichmuller p (af1_E ε hε0 hεs (κa σ) * rb) - teichmuller p rb =
          ω * (B₀ * teichmuller p rb) := by
        rw [map_mul]
        linear_combination (teichmuller p rb) * hB₀
      refine ⟨Ideal.Quotient.mk _ (B₀ * teichmuller p rb), ?_, ?_⟩
      · rw [hα, map_teichmuller, hσr, ← map_sub, key, map_mul]
      · rw [hθA, map_mul, hθB₀, hθt, hrb, af1_flat_untilt, hθA]
        congr 1

end AbsoluteGrothendieck.GaussFields.H1
