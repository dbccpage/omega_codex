import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.UniformSizeExponent
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.SupportInvariance
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.Main
set_option autoImplicit false
open MeasureTheory Matrix Filter NumberField
noncomputable section

namespace ArtinGalois.EllipticWhittakerLocal
open ArtinGaloisProofs.DeepPlaceGluing ArtinGaloisProofs.UltrametricDiagonalRatios

theorem deepTestFunctionUniformOfData_holds : ArtinGalois.EllipticWhittakerLocal.DeepTestFunctionUniformOfData := by
  intro hD hE hB m
  obtain ⟨O, hO, hD⟩ := hD m
  refine ⟨O, hO, ?_⟩
  intro F k _ _ _ _ _ G Q hodd hn hny
  obtain ⟨c, C, hc, hC, h⟩ := hD F k G Q hodd hn hny
  set N : ℕ := 2 * (m + 1) * (m + 1) with hN
  set C' : ℝ := max C (max 1 c⁻¹ ^ N) with hC'
  set K0 : ℝ := (max 1 (max C c⁻¹)) ^ m with hK0
  have hK1 : 1 ≤ K0 := one_le_pow₀ (le_max_left _ _)
  set C2 : ℝ := max C' K0 with hC2
  have hC2p : 0 < C2 := lt_of_lt_of_le zero_lt_one (hK1.trans (le_max_right _ _))
  have hCC2 : C ≤ C2 := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨c, C2, hc, hC2p, fun e σ₁ σ₂ ω hell hg1 hg2 hω hd => ?_⟩
  obtain ⟨W₁, hW₁, W₂, hW₂, e1, e2, t, ht, hs, hi, hsz, b, hb, hb1, hb2⟩ := h e σ₁ σ₂ ω hell hg1 hg2 hω hd
  have hq : (0 : ℝ) < Q.x.q := lt_trans zero_lt_one (SymplecticTransfer.one_lt_residueCard₇ _)
  have hq1 : (1 : ℝ) < Q.x.q := SymplecticTransfer.one_lt_residueCard₇ _
  have hr := ratio t c C (Q.x.q : ℝ) hc hq e ht
  have hrp : ∀ a b : Fin (m + 1), 0 ≤ (Q.x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val)) :=
    fun a b => Real.rpow_nonneg hq.le _
  set ρ : Q.x.K := (Q.D.ϖ : Q.x.K) ^ e with hρ
  have hρ0 : ρ ≠ 0 := pow_ne_zero _ Q.D.ϖ.ne_zero
  have hρq : ‖ρ‖ = (Q.x.q : ℝ) ^ (-(e : ℝ)) := by
    rw [hρ, norm_pow, norm_varpi, ← q_eq, Real.rpow_neg hq.le, Real.rpow_natCast, inv_pow]
  have hρ1 : ‖ρ‖ < 1 := by
    rw [hρ, norm_pow, norm_varpi, ← q_eq]
    exact pow_lt_one₀ (inv_nonneg.2 hq.le) (inv_lt_one_of_one_lt₀ hq1) (by have := hell.1; omega)
  refine ⟨W₁, hW₁, W₂, hW₂, e1, e2, test_of Q hω W₁ hW₂ e t hs hi,
    hB F k G Q m hn hny σ₁ σ₂ (hE Q.x (m + 1) e σ₁ (Nat.succ_pos m) hell) hd W₁ hW₁ W₂ hW₂,
    ⟨b, hb, hb1, hb2.trans (mul_le_mul_of_nonneg_right hCC2 (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩,
    fun s hne r hr' h1 h2 => ?_, fun s hne => ?_, fun y s hy => ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C' K0) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    obtain ⟨z, g, hg, rfl⟩ := hs s hne
    have hqe : (0 : ℝ) < (Q.x.q : ℝ) ^ e := pow_pos hq _
    set A : ℝ := c⁻¹ * ((Q.x.q : ℝ) ^ e)⁻¹ with hA
    have hA0 : 0 ≤ A := mul_nonneg (inv_nonneg.2 hc.le) (inv_nonneg.2 hqe.le)
    have hstep : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
        ‖(t ⟨i.val + 1, hi⟩ : Q.x.K)‖ ≤ A * ‖(t i : Q.x.K)‖ := by
      intro i hi
      have := (ht i hi).1
      rw [norm_div, le_div_iff₀ (norm_pos_iff.2 (t _).ne_zero)] at this
      rw [hA, ← mul_inv, ← div_eq_inv_mul, le_div_iff₀ (mul_pos hc hqe), mul_comm]
      exact this
    show ‖ArtinGalois.KA.lowMinor ((z : Q.x.K) • cj t g) r hr'‖ * ‖ArtinGalois.KA.lowMinor ((z : Q.x.K) • cj t g)⁻¹ r hr'‖ ≤ _
    rw [inv_smul_diagonalConj t z g hg]
    refine (mul_le_mul (minor_le t A hA0 hstep z g hg.1 r hr') (minor_le t A hA0 hstep z⁻¹ g⁻¹ (inv_int g hg) r hr')
      (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (pow_nonneg hA0 _) _))).trans ?_
    rw [mul_mul_mul_comm, ← mul_pow, ← norm_mul, Units.mul_inv, norm_one, one_pow, one_mul, ← pow_mul, ← pow_add, hA,
      mul_pow, inv_pow ((Q.x.q : ℝ) ^ e), ← pow_mul, show Q.y.q = Q.x.q from ArtinGaloisProofs.a5_l5s.q_eq Q.e Q.deg1]
    refine mul_le_mul ?_ (le_of_eq ?_) (inv_nonneg.2 (pow_nonneg hq.le _)) (le_trans hC.le (le_max_left _ _))
    · refine le_trans ?_ (le_max_right _ _)
      refine (pow_le_pow_left₀ (inv_nonneg.2 hc.le) (le_max_right 1 c⁻¹) _).trans (pow_le_pow_right₀ (le_max_left _ _) ?_)
      have h3 : (m + 1 - r) * r ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (Nat.sub_le _ _) hr'
      rw [hN]; linarith
    · rw [Real.rpow_neg hq.le, ← Real.rpow_natCast]
      push_cast [Nat.cast_sub hr']
      ring_nf
  · obtain ⟨z, g, hg, rfl⟩ := hs s hne
    exact supp t (fun a b => C2 * (Q.x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val)))
      (fun a b => (hr a b).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hrp a b))) z g hg
  · obtain ⟨X, hX, rfl⟩ := box t K0 C2 (Q.x.q : ℝ) hq hC2p (le_max_right _ _) e hr ρ hρ0 hρq y hy
    exact inv_both t ρ hρ1 (Q.SplitTestFunctionOfWhittaker W₁ W₂) (fun s X hX => hi s X hX) X hX s
  · intro s h1 h2
    exact (hsz s h1 h2).trans (mul_le_mul_of_nonneg_right hCC2 (Real.rpow_nonneg hq.le _))

end ArtinGalois.EllipticWhittakerLocal
