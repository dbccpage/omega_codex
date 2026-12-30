import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.ProductDecay
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.Holomorphy
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelSpace.RationalReductionCred

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem pow_mul_gaussian_lt_exp_neg (Cd c A : ℝ) (m a : ℕ) (hC : 1 ≤ Cd) (hc : 0 < c) (hA : 1 ≤ A) (t x : ℝ)
    (ht : 2 ≤ t) (hx0 : 0 ≤ x) (hx : x ≤ Real.exp t) :
    Cd * (A * x ^ a) ^ m *
      Real.exp (-c * ((((m : ℝ) * a + 1 + Real.log (Cd * A ^ m)) / c + 1) * t) ^ 2)
      < Real.exp (-t) := by
  set L := Real.log (Cd * A ^ m) with hLdef
  have hA0 : 0 < A := by linarith
  have hCA : 1 ≤ Cd * A ^ m := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hA)
  have hL : 0 ≤ L := Real.log_nonneg hCA
  set B : ℝ := (m : ℝ) * a + 1 + L with hB
  set K : ℝ := B / c + 1 with hK
  have hB0 : 0 ≤ B := by positivity
  have hK1 : 1 ≤ K := by have : 0 ≤ B / c := div_nonneg hB0 hc.le; linarith
  have hcK : c * K = B + c := by rw [hK]; field_simp
  have hxa : x ^ a ≤ Real.exp ((a : ℝ) * t) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hx0 hx a
  have h1 : (A * x ^ a) ^ m ≤ A ^ m * Real.exp ((m : ℝ) * a * t) := by
    calc (A * x ^ a) ^ m ≤ (A * Real.exp ((a : ℝ) * t)) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          exact mul_le_mul_of_nonneg_left hxa hA0.le
      _ = A ^ m * Real.exp ((m : ℝ) * a * t) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hexpL : Real.exp L = Cd * A ^ m := Real.exp_log (by linarith)
  have h2 : Cd * (A * x ^ a) ^ m * Real.exp (-c * (K * t) ^ 2)
      ≤ Real.exp (L + (m : ℝ) * a * t + -c * (K * t) ^ 2) := by
    rw [Real.exp_add, Real.exp_add, hexpL]
    have hC0 : 0 ≤ Cd := by linarith
    calc Cd * (A * x ^ a) ^ m * Real.exp (-c * (K * t) ^ 2)
        ≤ Cd * (A ^ m * Real.exp ((m : ℝ) * a * t)) * Real.exp (-c * (K * t) ^ 2) := by
          gcongr
      _ = _ := by ring
  refine lt_of_le_of_lt h2 (Real.exp_lt_exp.mpr ?_)
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have ht1 : 1 ≤ t ^ 2 := by nlinarith
  have hKt : c * (K * t) ^ 2 ≥ (B + c) * t ^ 2 := by
    have : c * (K * t) ^ 2 = (c * K) * K * t ^ 2 := by ring
    rw [this, hcK]
    have hBc : 0 ≤ B + c := by linarith
    have ht0 : 0 ≤ t ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hK1 hBc]
  have hma : 0 ≤ (m : ℝ) * a := by positivity
  have e1 : ((m : ℝ) * a + 1) * t ≤ ((m : ℝ) * a + 1) * t ^ 2 :=
    mul_le_mul_of_nonneg_left ht2 (by linarith)
  have e2 : L ≤ L * t ^ 2 := by nlinarith
  have e3 : 0 < c * t ^ 2 := by positivity
  have : B * t ^ 2 = ((m : ℝ) * a + 1) * t ^ 2 + L * t ^ 2 := by rw [hB]; ring
  nlinarith

theorem siegel_period_of_symplectic {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) : Sieg (per (cx k)) :=
  InU.sieg ⟨k, hk, Sim.refl _⟩

theorem holomorphic_prod_thetaSeries_period (x : Fin (g + g) → Fin (g + g) → ℝ) :
    Hol fun T => ∏ a, thetaConstantWithChar (per T) (x a) := by
  classical
  refine ⟨fun T hT => ?_, fun T T' _ hs => ?_⟩
  · have hd : ∀ a ∈ (Finset.univ : Finset (Fin (g + g))),
        DifferentiableAt ℂ (fun M : Fin (g + g) → Fin (g + g) → ℂ => thetaConstantWithChar (per (of M)) (x a))
          (of.symm T) := fun a _ => (holomorphic_thetaSeries_period (x a)).1 T hT
    exact (HasFDerivAt.finsetProd fun i hi => (hd i hi).hasFDerivAt).differentiableAt
  · simp only [hs.per_eq]

theorem exists_thick (hF : Facts g) (hg : 0 < g) {k₀ : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k₀) :
    ∃ (Φ : Mat ℂ (g + g) → ℂ) (A : ℝ) (a : ℕ), Hol Φ ∧ Φ (cx k₀) ≠ 0 ∧
      (∀ s, IsSymplecticMatrix s → ‖Φ (cx s)‖ ≤ A * nm s ^ a) ∧ ∀ (p : ℕ) (ε : ℝ), p ≠ 0 → 0 < ε → ∃ C : ℕ,
        ∀ (k : Mat ℝ (g + g)) (t : ℝ), IsSymplecticMatrix k → 2 ≤ t → nm k ≤ Real.exp t →
          Real.exp (-t) ≤ ‖Φ (cx k)‖ → ∃ (β : Mat ℚ (g + g)) (e : ℕ), IsSymplecticMatrix β ∧ Den e β ∧
            e.Coprime p ∧ (e : ℝ) ≤ t ^ C ∧ nm (per (cx (k * qr β)) - I • 1) ≤ ε := by
  have hne : ∀ a : Fin (g + g), ∃ β : CharacteristicVector₂ (g + g), thetaConstantWithChar (per (cx k₀)) (rr 12 (th a β)) ≠ 0 := by
    intro a
    obtain ⟨β, hβ⟩ := hF.nz _ (siegel_period_of_symplectic hk) (fun i => if i = a then (1 : ℝ) / 3 else 0)
    refine ⟨β, ?_⟩
    convert hβ using 2
    funext i
    simp only [rr, th, ch, Pi.add_apply]
    split_ifs <;> push_cast <;> ring
  choose β hβ using hne
  obtain ⟨A0, a0, hA0, hvb⟩ := norm_thetaSeries_period_le (g := g) hg
  obtain ⟨c, Cd, hc, hCd, hdec⟩ := decay_prod hF
  refine ⟨fun T => ∏ a, thetaConstantWithChar (per T) (rr 12 (th a (β a))), A0 ^ (g + g), a0 * (g + g),
    holomorphic_prod_thetaSeries_period _, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun a _ => hβ a
  · intro s hs
    rw [norm_prod]
    calc ∏ a, ‖thetaConstantWithChar (per (cx s)) (rr 12 (th a (β a)))‖ ≤ ∏ _a : Fin (g + g), (A0 * nm s ^ a0) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => hvb s _ hs
      _ = A0 ^ (g + g) * nm s ^ (a0 * (g + g)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_mul]
  · intro p ε hp hε
    obtain ⟨Cr, hCr⟩ := exists_reduced g
    obtain ⟨Cn, hCn⟩ := exists_rational_near g p hp hε
    set K : ℝ := (((g + g : ℕ) : ℝ) * a0 + 1 + Real.log (Cd * A0 ^ (g + g))) / c + 1 with hK
    have hCA : 1 ≤ Cd * A0 ^ (g + g) := one_le_mul_of_one_le_of_one_le hCd (one_le_pow₀ hA0)
    have hK1 : 1 ≤ K := by
      have : 0 ≤ (((g + g : ℕ) : ℝ) * a0 + 1 + Real.log (Cd * A0 ^ (g + g))) / c :=
        div_nonneg (by have := Real.log_nonneg hCA; positivity) hc.le
      linarith
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
    refine ⟨(j + 1) * ((Cr + 1) * Cn), ?_⟩
    intro k t hk ht hkt hΦ
    have hsk := siegel_period_of_symplectic hk
    have hsign : SignSec (per (cx k)) (thetaConstantWithChar (per (cx k))) :=
      ⟨hF.sec _ hsk, fun l => ⟨(-1 : ℂ) ^ (fs l ⬝ᵥ sn l), by rw [sq, ← mul_zpow]; norm_num,
        hF.per _ hsk l⟩⟩
    have ht0 : 0 ≤ t := by linarith
    have hy2 : 2 ≤ K * t := by nlinarith
    have hshort : ∀ l : Fin (g + g) → ℤ, l ≠ 0 → 1 ≤ K * t * ‖k *ᵥ zr l‖ := by
      intro l hl
      by_contra hlt
      push_neg at hlt
      have hd := hdec k (thetaConstantWithChar (per (cx k))) (A0 * nm k ^ a0) (K * t) l 1 β hk hsign
        (fun x => hvb k x hk) (by linarith) hl hlt.le (by rw [Matrix.det_one]; exact isCoprime_one_left)
      simp only [one_mulVec] at hd
      have har := pow_mul_gaussian_lt_exp_neg Cd c A0 (g + g) a0 hCd hc hA0 t (nm k) ht (matrixNorm_nonneg₅ k) hkt
      have hΦ' : Real.exp (-t) ≤ ‖∏ a, thetaConstantWithChar (per (cx k)) (rr 12 (th a (β a)))‖ := hΦ
      rw [← hK] at har
      linarith
    obtain ⟨b, hb, hbn⟩ := hCr k (K * t) hk hy2 hshort
    have hbR : IsSymplecticMatrix (b.map (Int.cast : ℤ → ℝ)) := by simpa using hb.map (Int.castRingHom ℝ)
    have hbQ : IsSymplecticMatrix (b.map (Int.cast : ℤ → ℚ)) := by simpa using hb.map (Int.castRingHom ℚ)
    have hy1 : 1 ≤ K * t := by linarith
    have hH2 : 2 ≤ (K * t) ^ (Cr + 1) :=
      le_trans hy2 (le_self_pow₀ hy1 (Nat.succ_ne_zero _))
    have hsH : nm (k * b.map (Int.cast : ℤ → ℝ)) ≤ (K * t) ^ (Cr + 1) :=
      le_trans hbn (pow_le_pow_right₀ hy1 (Nat.le_succ _))
    obtain ⟨β', e, hβ', hden, hcop, he, hnear⟩ := hCn _ _ (hk.mul hbR) hH2 hsH
    have hq : qr (b.map (Int.cast : ℤ → ℚ)) = b.map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [qr]
    refine ⟨b.map (Int.cast : ℤ → ℚ) * β', e, hbQ.mul hβ', ?_, hcop, ?_, ?_⟩
    · have h1 : Den 1 (b.map (Int.cast : ℤ → ℚ)) := ⟨one_ne_zero, b, by ext i j; simp [zq]⟩
      simpa using h1.mul hden
    · have hKt : K * t ≤ t ^ (j + 1) := by
        have h2j : (2 : ℝ) ^ j ≤ t ^ j := pow_le_pow_left₀ (by norm_num) ht j
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (hj.le.trans h2j) ht0
      calc (e : ℝ) ≤ ((K * t) ^ (Cr + 1)) ^ Cn := he
        _ = (K * t) ^ ((Cr + 1) * Cn) := by rw [← pow_mul]
        _ ≤ (t ^ (j + 1)) ^ ((Cr + 1) * Cn) := pow_le_pow_left₀ (by linarith) hKt _
        _ = t ^ ((j + 1) * ((Cr + 1) * Cn)) := by rw [← pow_mul]
    · rw [qr_mul, hq, ← mul_assoc]
      exact hnear

end MumfordTateTateForms
