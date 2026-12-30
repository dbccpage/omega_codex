import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.ZerosCongruence

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem small_smul_theta_value_of_small {Ω : Mat ℂ g} {α : ℂ} {M : ℝ}
    (hα : ∀ (N : ℕ) m, N ≠ 0 → IsSmallAlgebraicInteger M (α * thetaConstantWithChar Ω (rr N m)))
    {q : ℕ} (hq : q ≠ 0) (β : CharacteristicVector₂ (g + g)) (m : Fin (g + g) → ℤ) :
    IsSmallAlgebraicInteger (1 * M) ((α • X0 Ω) β (rr q m)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have e0 : rr q m + ch β = rr (4 * q) (fun i => 4 * m i + q * ((β i : ℕ) : ℤ)) := by
    funext i; simp only [rr, ch, Pi.add_apply]; push_cast; field_simp
  have e1 : RealAlternatingForm (ch β) (rr q m) = ((((fun i => ((β i : ℕ) : ℚ) / 4) ⬝ᵥ
      StandardAlternatingMatrix₂ ℚ g *ᵥ fun i => (m i : ℚ) / q) : ℚ) : ℝ) := by
    rw [← realSymplecticForm_ratCast]; congr 1 <;> funext i <;> simp [ch, rr]
  have e2 : (α • X0 Ω) β (rr q m) = ee (RealAlternatingForm (ch β) (rr q m) / 2) *
      (α * thetaConstantWithChar Ω (rr (4 * q) (fun i => 4 * m i + q * ((β i : ℕ) : ℤ)))) := by
    rw [← e0]; simp only [X0, tr, Pi.smul_apply, smul_eq_mul]; ring
  rw [e2]
  refine IsSmallAlgebraicInteger.mul ?_ (hα _ _ (Nat.mul_ne_zero (by norm_num) hq))
  have e3 : RealAlternatingForm (ch β) (rr q m) / 2 = (((((fun i => ((β i : ℕ) : ℚ) / 4) ⬝ᵥ
      StandardAlternatingMatrix₂ ℚ g *ᵥ fun i => (m i : ℚ) / q) / 2 : ℚ)) : ℝ) := by
    rw [e1]; push_cast; rfl
  rw [e3]
  exact sm_ee _

theorem auxiliaryFunction_conjugate_eq (hF : Facts g) (P : Pt g) (hg : 0 < g) {T J : Type} [Fintype J]
    [DecidableEq J] {ν r p j : ℕ} [Fact p.Prime] {S : Sys (g + g) ν r} {Q : ℝ} (hS : S.IsAdmissibleSystem₂ p Q)
    (ψ₀ : T → Ten (ZMod (p ^ ν)) J (g + g)) (e : Fin r → ℤ) (σ : ℂ ≃ₐ[P.K] ℂ) {Ω : Mat ℂ g}
    (α : ℂ) {s : Mat ℝ (g + g)} (hs : IsSymplecticMatrix s) {G : (Fin (g + g) → ℝ) → ℂ}
    (hG : SignSec (per (cx s)) G) {M : ℝ} (hM : ∀ x, ‖G x‖ ≤ M) {U : Mat ℤ (g + g)} {χ : ℤ}
    (hC : Conj σ.toRingEquiv (12 * p ^ ν) (α • thetaConstantWithChar Ω) G U χ) {ψ ψ' : T → Ten ℤ J (g + g)}
    (hψ : ∀ t i, ((12 * p ^ ν : ℕ) : ℤ) ∣ ev (ψ' t) U i - χ ^ j * ψ t i) :
    ∃ (c : ℂ) (τ : CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g) × Fin 32), ‖c‖ ≤ M ∧
      (∀ β y, ‖(c • tw τ (per (cx s))) β y‖ ≤ M) ∧
      σ (S.fe j ψ₀ e (α • X0 Ω) (md _ ψ)) = S.fe j ψ₀ e (c • tw τ (per (cx s))) (md _ ψ') := by
  set N : ℕ := 12 * p ^ ν with hNdef
  have hpν : (p ^ ν : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hN0 : N ≠ 0 := Nat.mul_ne_zero (by norm_num) hpν
  have h3 : ((((3 * p ^ ν : ℕ) : ℤ)) : ℝ) ≠ 0 := by
    have : (3 * p ^ ν : ℕ) ≠ 0 := Nat.mul_ne_zero (by norm_num) hpν
    exact_mod_cast this
  have hsieg : Sieg (per (cx s)) := InU.sieg ⟨s, hs, Sim.refl _⟩
  obtain ⟨c, h, hGc⟩ := hF.sign _ G hsieg hG
  obtain ⟨τ, hτ⟩ := exists_tw hF U h
  have hGv : ∀ z, G (z - rr 2 h) = c * (ee (RealAlternatingForm (rr 2 h) (z - rr 2 h) / 2) * thetaConstantWithChar (per (cx s)) z) := by
    intro z; rw [hGc]; simp only [Pi.smul_apply, smul_eq_mul, tr, sub_add_cancel]
  have hcv : ∀ z, ‖c‖ * ‖thetaConstantWithChar (per (cx s)) z‖ ≤ M := by
    intro z
    have := hM (z - rr 2 h)
    rwa [hGv, norm_mul, norm_mul, norm_circleExp₄, one_mul] at this
  refine ⟨c, τ, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hF.big _ hsieg
    have := hcv x
    nlinarith [norm_nonneg c]
  · intro β y
    have := hcv (y + ch (τ β).1)
    simp only [Pi.smul_apply, smul_eq_mul, tw, X0, tr, norm_mul, norm_circleExp₄, one_mul]
    exact this
  · have hσI : σ.toRingEquiv I = I := P.fixes_I hg σ
    have hQP : AuxiliaryFunctionProperty (c • tw τ (per (cx s))) := by
      intro β l
      have := (quasiperiodic_twist_and_thetaCoordinate hF hsieg τ).1 β l
      simp only [Pi.smul_apply]
      rw [thetaTranslate_const_smul, this]
    have hcop := hC.coprime hN0
    have hcar : Carries j (md (p ^ ν) ψ) (md (p ^ ν) ψ')
        (U.map (Int.cast : ℤ → ZMod (p ^ ν))) := by
      refine carries_mod_prime_pow_of_dvd (N := N) (Dvd.intro_left 12 rfl) ?_ ?_ hψ
      · exact hcop.1.of_mul_right_right
      · intro i k; exact dvd_trans ⟨2 * (N : ℤ), by ring⟩ (hC.2.2 i k)
    have hrel : ∀ β m, σ.toRingEquiv ((α • X0 Ω) β (rr (p ^ ν) m)) =
        (c • tw τ (per (cx s))) β (rr (p ^ ν) (U *ᵥ m)) := by
      intro β m
      set bβ : Fin (g + g) → ℤ := ((3 * p ^ ν : ℕ) : ℤ) • fun i => ((β i : ℕ) : ℤ) with hbβ
      have e1 : (α • X0 Ω) β = tr (rr N bβ) (α • thetaConstantWithChar Ω) := by
        have : rr N bβ = ch β := by
          rw [hbβ, divVector_smul_cancel _ N 4 h3 (by rw [hNdef]; push_cast; ring)]
          funext i; simp [rr, ch]
        rw [this, thetaTranslate_const_smul]; rfl
      have e2 : rr (p ^ ν) m = rr N ((12 : ℤ) • m) := by
        rw [divVector_smul_cancel _ N (p ^ ν) (by norm_num) (by rw [hNdef]; push_cast; ring)]
      have e3 : rr N (U *ᵥ ((12 : ℤ) • m)) = rr (p ^ ν) (U *ᵥ m) := by
        rw [Matrix.mulVec_smul, divVector_smul_cancel _ N (p ^ ν) (by norm_num)
          (by rw [hNdef]; push_cast; ring)]
      have e4 : rr N (U *ᵥ bβ) = rr 4 (U *ᵥ fun i => ((β i : ℕ) : ℤ)) := by
        rw [hbβ, Matrix.mulVec_smul, divVector_smul_cancel _ N 4 h3 (by rw [hNdef]; push_cast; ring)]
      rw [e1, e2, (hC.tr hN0 bβ).1, e3, e4, hGc, thetaTranslate_const_smul, hτ _ hsieg]
      rfl
    exact Sys.auxiliaryFunction_conj hS hσI hQP hrel hcar

end MumfordTateTateForms
