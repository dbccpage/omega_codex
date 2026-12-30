import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.StabiliserChart.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.InterpolationBound
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.PropagationOfSmallness

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem tiny_of_zeros (W : Submodule ℚ (Ten ℚ J (g + g))) {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) :
    ∃ (ρ : ℝ) (C : ℕ), 0 < ρ ∧ ∀ (Φ : Mat ℂ (g + g) → ℂ) (L : ℕ) (M : ℝ), Hol Φ → 2 ≤ L →
      (∀ s, IsSymplecticMatrix s → nm s ≤ 2 * nm k → ‖Φ (cx s)‖ ≤ M) →
      (∀ β ∈ stabG W, ∀ e : ℕ, Den e β → e ≤ L ^ C → nm (qr β - 1) ≤ 1 → Φ (cx (k * qr β)) = 0) →
      Tiny (bc ℝ W) Φ k ρ (M * Real.exp (-L)) := by
  obtain ⟨d, C, R₀, γ, hR₀, hγ, hrat, hsurj⟩ := exists_chart W
  obtain ⟨r₀, C', hr₀, hC', hnear⟩ := exists_near g
  obtain ⟨A, hA, hnode⟩ := node_bound (Fin d)
  have hck : IsSymplecticMatrix (cx k) := hk.map Complex.ofRealHom
  have hinvmul : (cx k)⁻¹ * cx k = 1 := symplectic_matrix_inv_mul_cancel hck
  have hmulinv : cx k * (cx k)⁻¹ = 1 := symplectic_matrix_mul_inv_cancel hck
  set K : ℝ := nm (cx k) * nm (cx k)⁻¹ with hK
  have hK0 : 0 ≤ K := mul_nonneg (matrixNorm_nonneg₅ _) (matrixNorm_nonneg₅ _)
  set R : ℝ := Real.exp 1 * A + 4 with hR
  have hR4 : 4 ≤ R := by have := Real.exp_pos 1; nlinarith
  have hR0 : 0 < R := by linarith
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  set N : ℕ := ⌈R / R₀ + C + C * R * K / r₀ + C' * (C * R * K)⌉₊ with hN
  set m₀ : ℕ := N + 2 with hm₀
  have hNle : R / R₀ + C + C * R * K / r₀ + C' * (C * R * K) ≤ (m₀ : ℝ) := by
    have := Nat.le_ceil (R / R₀ + C + C * R * K / r₀ + C' * (C * R * K))
    rw [hm₀]; push_cast; rw [← hN] at this; linarith
  have t1 : 0 ≤ R / R₀ := div_nonneg hR0.le hR₀.le
  have t3 : 0 ≤ C * R * K / r₀ := div_nonneg (mul_nonneg (mul_nonneg hC0 hR0.le) hK0) hr₀.le
  have t4 : 0 ≤ C' * (C * R * K) :=
    mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hC0 hR0.le) hK0)
  have hm₀2 : 2 ≤ m₀ := by rw [hm₀]; omega
  have hm₀2' : (2 : ℝ) ≤ m₀ := by exact_mod_cast hm₀2
  have hm₀pos : (0 : ℝ) < m₀ := by linarith
  have hRm : R / m₀ ≤ R₀ := by
    rw [div_le_iff₀ hm₀pos]
    have h := (div_le_iff₀ hR₀).1 (show R / R₀ ≤ m₀ by linarith); linarith
  have h1m : 1 / (m₀ : ℝ) ≤ R₀ := by
    refine le_trans ?_ hRm; gcongr; linarith
  have hCm : (C : ℝ) ≤ m₀ := by linarith
  set t : ℝ := K * C * R / m₀ with ht
  have ht_r : t ≤ r₀ := by
    rw [ht, div_le_iff₀ hm₀pos]
    have h := (div_le_iff₀ hr₀).1 (show C * R * K / r₀ ≤ m₀ by linarith); nlinarith
  have ht_1 : C' * t ≤ 1 := by
    rw [ht, mul_div_assoc', div_le_iff₀ hm₀pos]; nlinarith
  obtain ⟨ρ₁, hρ₁, hρ₁s⟩ := hsurj (1 / m₀) (by positivity)
  refine ⟨ρ₁ / (K + 1), C + m₀ * C, by positivity, ?_⟩
  intro Φ L M hΦ hL hbd hzero
  have key : ∀ w : Fin d → ℂ, ‖w‖ ≤ R / m₀ →
      InU (cx k * γ w) ∧ ‖Φ (cx k * γ w)‖ ≤ M := by
    intro w hw
    have hwR : ‖w‖ ≤ R₀ := hw.trans hRm
    obtain ⟨hγw, hγn, -⟩ := hγ w hwR
    have hX : IsSymplecticMatrix (cx k * γ w * (cx k)⁻¹) := (hck.mul hγw.1).mul hck.inv
    have hXe : cx k * γ w * (cx k)⁻¹ - 1 = cx k * (γ w - 1) * (cx k)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hmulinv]
    have hXn : nm (cx k * γ w * (cx k)⁻¹ - 1) ≤ t := by
      rw [hXe]
      calc nm (cx k * (γ w - 1) * (cx k)⁻¹) ≤ nm (cx k) * nm (γ w - 1) * nm (cx k)⁻¹ := by
            refine (matrixNorm_mul_le₄ _ _).trans ?_
            gcongr
            · exact matrixNorm_nonneg₅ _
            · exact matrixNorm_mul_le₄ _ _
        _ ≤ nm (cx k) * (C * (R / m₀)) * nm (cx k)⁻¹ := by
            gcongr
            · exact matrixNorm_nonneg₅ _
            · exact matrixNorm_nonneg₅ _
            · exact hγn.trans (by gcongr)
        _ = t := by rw [ht, hK]; ring
    obtain ⟨s, hs, hsim, hsn⟩ := hnear _ hX (hXn.trans ht_r)
    have hs1 : nm (s - 1) ≤ 1 :=
      hsn.trans ((mul_le_mul_of_nonneg_left hXn (by linarith)).trans ht_1)
    have hsim' : Sim (cx k * γ w) (cx (s * k)) := by
      have := hsim.mul_right (cx k)
      rwa [Matrix.mul_assoc _ (cx k)⁻¹, hinvmul, Matrix.mul_one, ← complexifyMatrix_mul₂] at this
    have hsk : IsSymplecticMatrix (s * k) := hs.mul hk
    have hU' : InU (cx (s * k)) := ⟨s * k, hsk, Sim.refl _⟩
    refine ⟨⟨s * k, hsk, hsim'⟩, ?_⟩
    rw [hΦ.2 _ _ hU' hsim']
    refine hbd _ hsk ?_
    have e : s * k = k + (s - 1) * k := by rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [e]
    calc nm (k + (s - 1) * k) ≤ nm k + nm (s - 1) * nm k :=
          (nm_add _ _).trans (by gcongr; exact matrixNorm_mul_le₄ _ _)
      _ ≤ nm k + 1 * nm k := by gcongr; exact matrixNorm_nonneg₅ _
      _ = 2 * nm k := by ring
  set f : (Fin d → ℂ) → ℂ := fun z => Φ (cx k * γ ((m₀ : ℂ)⁻¹ • z)) with hf
  have hsm : ∀ z : Fin d → ℂ, ‖(m₀ : ℂ)⁻¹ • z‖ = ‖z‖ / m₀ := by
    intro z; rw [norm_smul, norm_inv, Complex.norm_natCast]; ring
  have hball : ∀ z, ‖z‖ ≤ R → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ M := by
    intro z hz
    have hw : ‖(m₀ : ℂ)⁻¹ • z‖ ≤ R / m₀ := by
      rw [hsm]; gcongr
    obtain ⟨hU, hb⟩ := key _ hw
    refine ⟨?_, hb⟩
    have hγd := (hγ _ (hw.trans hRm)).2.2
    have hsmul : DifferentiableAt ℂ (fun y : Fin d → ℂ => (m₀ : ℂ)⁻¹ • y) z := by fun_prop
    refine DifferentiableAt.comp (g := fun M : Fin (g + g) → Fin (g + g) → ℂ => Φ (of M))
      (f := fun z : Fin d → ℂ => Matrix.of.symm (cx k * γ ((m₀ : ℂ)⁻¹ • z))) z (hΦ.1 _ hU) ?_
    rw [differentiableAt_pi]; intro i
    rw [differentiableAt_pi]; intro j
    have hsum := DifferentiableAt.sum (𝕜 := ℂ) (x := z) (u := Finset.univ)
      (A := fun l (z : Fin d → ℂ) => cx k i l * γ ((m₀ : ℂ)⁻¹ • z) l j) fun l _ =>
        ((hγd l j).comp z hsmul).const_mul _
    convert hsum using 1
    funext y; simp only [Finset.sum_apply, Matrix.of_symm_apply, Matrix.mul_apply]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hball 0 (by simp; linarith)).2
  have hnodes : ∀ l : Fin d → Fin L, ‖f fun i => ((l i : ℕ) : ℂ) / L‖ ≤ 0 := by
    intro l
    have hL0 : (0 : ℝ) < L := by have : (2 : ℝ) ≤ L := by exact_mod_cast hL
                                 linarith
    have hpt : (m₀ : ℂ)⁻¹ • (fun i => ((l i : ℕ) : ℂ) / L) =
        fun i => (((fun i => (l i : ℕ)) i : ℕ) : ℂ) / ((m₀ * L : ℕ) : ℂ) := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; field_simp
    have hnorm : ‖fun i => (((fun i => (l i : ℕ)) i : ℕ) : ℂ) / ((m₀ * L : ℕ) : ℂ)‖ ≤ 1 / m₀ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_div_iff₀ (by positivity) hm₀pos]
      push_cast
      have : ((l i : ℕ) : ℝ) ≤ L := by exact_mod_cast (l i).isLt.le
      nlinarith
    obtain ⟨β, e, hβ, hDen, he, hβγ⟩ :=
      hrat (m₀ * L) (fun i => (l i : ℕ)) (by nlinarith) (hnorm.trans h1m)
    have hγn := (hγ _ (hnorm.trans h1m)).2.1
    have hz : Φ (cx (k * qr β)) = 0 := by
      refine hzero β hβ e hDen ?_ ?_
      · refine he.trans ?_
        rw [Nat.mul_pow, pow_add, pow_mul, mul_comm (L ^ C)]
        gcongr
        exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hL _)
      · have e1 : nm (qr β - 1) = nm (cx (qr β) - 1) := by
          rw [← matrixNorm_complexify]; congr 1; simp [cx, Matrix.map_sub, Matrix.map_one]
        rw [e1, hβγ]
        refine hγn.trans ?_
        calc (C : ℝ) * _ ≤ C * (1 / m₀) := by gcongr
          _ ≤ 1 := by rw [mul_one_div, div_le_one hm₀pos]; exact hCm
    show ‖Φ (cx k * γ ((m₀ : ℂ)⁻¹ • fun i => ((l i : ℕ) : ℂ) / L))‖ ≤ 0
    rw [hpt, ← hβγ, ← complexifyMatrix_mul₂, hz, norm_zero]
  intro T hT hTn
  rw [baseChange_complex_baseChange_real] at hT
  have hTe : T - 1 = (cx k)⁻¹ * (cx k * T * (cx k)⁻¹ - 1) * cx k := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hinvmul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hinvmul, Matrix.one_mul, Matrix.mul_assoc, hinvmul, Matrix.mul_one]
  have hT1 : nm (T - 1) ≤ ρ₁ := by
    rw [hTe]
    calc nm ((cx k)⁻¹ * (cx k * T * (cx k)⁻¹ - 1) * cx k)
        ≤ nm (cx k)⁻¹ * nm (cx k * T * (cx k)⁻¹ - 1) * nm (cx k) := by
          refine (matrixNorm_mul_le₄ _ _).trans ?_
          gcongr
          · exact matrixNorm_nonneg₅ _
          · exact matrixNorm_mul_le₄ _ _
      _ ≤ nm (cx k)⁻¹ * (ρ₁ / (K + 1)) * nm (cx k) := by
          gcongr
          · exact matrixNorm_nonneg₅ _
          · exact matrixNorm_nonneg₅ _
      _ = K * ρ₁ / (K + 1) := by rw [hK]; ring
      _ ≤ ρ₁ := by rw [div_le_iff₀ (by linarith)]; nlinarith
  obtain ⟨z₀, hz₀, hγz₀⟩ := hρ₁s T hT hT1
  have hm₀ne : (m₀ : ℂ) ≠ 0 := by exact_mod_cast (show m₀ ≠ 0 by omega)
  have hfz : f ((m₀ : ℂ) • z₀) = Φ (cx k * T) := by
    simp only [hf, smul_smul, inv_mul_cancel₀ hm₀ne, one_smul, hγz₀]
  have hz1 : ‖(m₀ : ℂ) • z₀‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_natCast]
    calc (m₀ : ℝ) * ‖z₀‖ ≤ m₀ * (1 / m₀) := by gcongr
      _ = 1 := by field_simp
  have hmain := hnode f L R M 0 (by omega) hR4 hball hnodes _ hz1
  rw [hfz] at hmain
  refine hmain.trans ?_
  have hAR : A / R ≤ Real.exp (-1) := by
    rw [div_le_iff₀ hR0, hR, mul_add, ← mul_assoc, ← Real.exp_add]
    simp only [neg_add_cancel, Real.exp_zero, one_mul]
    have := Real.exp_pos (-1); linarith
  have hA0 : 0 ≤ A / R := by positivity
  calc A ^ L * (0 + M / R ^ L) = M * (A / R) ^ L := by
        rw [zero_add, div_pow, mul_div_assoc', mul_comm (A ^ L) M, mul_div_assoc]
    _ ≤ M * Real.exp (-1) ^ L := by gcongr
    _ = M * Real.exp (-L) := by rw [← Real.exp_nat_mul]; ring_nf

end MumfordTateTateForms
