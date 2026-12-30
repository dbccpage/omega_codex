import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Descent

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixEntryBounds₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜]

theorem modulus_unit_pos (t : 𝕜ˣ) : 0 < md t.val := by
  unfold md; exact pow_pos (norm_pos_iff.mpr t.ne_zero) _
theorem modulus_unit_inv (t : 𝕜ˣ) : md (t⁻¹).val = (md t.val)⁻¹ := by simp [md]
theorem dinv {n : ℕ} (x : GL (Fin n) 𝕜) : dt x⁻¹ = (dt x)⁻¹ := by simp [dt]

theorem groupIntegral_mul_const_eq [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n : ℕ} (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun x => F x * c) = GeneralLinearIntegral μ F * c := by
  unfold GeneralLinearIntegral
  rw [← integral_mul_const]
  congr 1; funext x
  unfold ex0
  split_ifs <;> ring

theorem detUnit_continuous₂ {n : ℕ} : Continuous (dt : GL (Fin n) 𝕜 → 𝕜ˣ) := by
  rw [Units.continuous_iff]
  constructor
  · exact Units.continuous_val.matrix_det
  · have : (fun x : GL (Fin n) 𝕜 => ((dt x)⁻¹ : 𝕜ˣ).val) = fun x => (x⁻¹).val.det := by
      funext x; rw [← dinv]; rfl
    show Continuous fun x : GL (Fin n) 𝕜 => ((dt x)⁻¹ : 𝕜ˣ).val
    rw [this]
    exact (Units.continuous_val.comp continuous_inv).matrix_det

theorem rpow_le_pow_natCeil_abs (m D σ : ℝ) (hm : 0 < m) (hD : 1 ≤ D) (h1 : m ≤ D) (h2 : m⁻¹ ≤ D) : m ^ σ ≤ D ^ ⌈|σ|⌉₊ := by
  have h3 : m ^ σ ≤ D ^ |σ| := by
    rcases le_or_gt 0 σ with h | h
    · rw [abs_of_nonneg h]; exact Real.rpow_le_rpow hm.le h1 h
    · rw [abs_of_neg h, ← inv_inv m, Real.inv_rpow (inv_pos.mpr hm).le, ← Real.rpow_neg (inv_pos.mpr hm).le]
      exact Real.rpow_le_rpow (inv_pos.mpr hm).le h2 (by linarith)
  refine le_trans h3 ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hD (Nat.le_ceil _)

def nabs : AbsoluteValue 𝕜 ℝ where
  toFun := norm
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' := fun _ => norm_eq_zero
  add_le' := norm_add_le

theorem norm_det_le_factorial_mul_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) (C : ℝ) (h : ∀ a b, ‖M a b‖ ≤ C) : ‖M.det‖ ≤ n.factorial * C ^ n := by
  have := Matrix.det_le (A := M) (abv := nabs) (x := C) h
  simpa [nabs] using this

theorem entryBound_mul {n : ℕ} (x y : GL (Fin n) 𝕜) (C D : ℝ) (hC : 0 ≤ C) (hx : HasEntriesBoundedBy C x) (hy : HasEntriesBoundedBy D y) : HasEntriesBoundedBy (((n : ℝ) + 1) * D * C) (x * y) := by
  have hD : 0 ≤ D ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (le_trans (norm_nonneg _) (hy ⟨0, h⟩ ⟨0, h⟩).1)
  intro a b
  have hD0 : 0 ≤ D := by
    rcases hD with h | h
    · exact h
    · subst h; exact a.elim0
  have key : ∀ (P Q : Matrix (Fin n) (Fin n) 𝕜) (p q : ℝ), (∀ a b, ‖P a b‖ ≤ p) → (∀ a b, ‖Q a b‖ ≤ q) → 0 ≤ p → 0 ≤ q → ‖(P * Q) a b‖ ≤ ((n : ℝ) + 1) * (p * q) := by
    intro P Q p q hP hQ hp hq
    rw [Matrix.mul_apply]
    calc ‖∑ k, P a k * Q k b‖ ≤ ∑ k : Fin n, ‖P a k * Q k b‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, p * q := Finset.sum_le_sum fun k _ => by rw [norm_mul]; exact mul_le_mul (hP a k) (hQ k b) (norm_nonneg _) hp
      _ = (n : ℝ) * (p * q) := by simp
      _ ≤ _ := by nlinarith [mul_nonneg hp hq]
  constructor
  · have := key x.val y.val C D (fun a b => (hx a b).1) (fun a b => (hy a b).1) hC hD0
    rw [Units.val_mul]; linarith
  · have := key y.inv x.inv D C (fun a b => (hy a b).2) (fun a b => (hx a b).2) hD0 hC
    have e : (x * y).inv = y.inv * x.inv := by
      simp only [Units.inv_eq_val_inv, _root_.mul_inv_rev, Units.val_mul]
    rw [e]; linarith

theorem exists_entryBound {n : ℕ} (y : GL (Fin n) 𝕜) : ∃ D : ℝ, 1 ≤ D ∧ HasEntriesBoundedBy D y := by
  refine ⟨1 + ∑ a, ∑ b, (‖y.val a b‖ + ‖y.inv a b‖), ?_, fun a b => ?_⟩
  · have : 0 ≤ ∑ a, ∑ b, (‖y.val a b‖ + ‖y.inv a b‖) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
    linarith
  · have e : ‖y.val a b‖ + ‖y.inv a b‖ ≤ ∑ a, ∑ b, (‖y.val a b‖ + ‖y.inv a b‖) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖y.val a b‖ + ‖y.inv a b‖)) (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ a))
      exact Finset.single_le_sum (f := fun b => ‖y.val a b‖ + ‖y.inv a b‖) (fun j _ => by positivity) (Finset.mem_univ b)
    exact ⟨by linarith [norm_nonneg (y.inv a b)], by linarith [norm_nonneg (y.val a b)]⟩

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_kl → WeakEquationRightTranslate → KernelsOfShiftedList → WeakEquationPermTranslateInvariance := by
  intro hch hkl hrt hksh 𝕜 _ _ _ μ hμ n H _ j L w hG
  obtain ⟨hLG, hFE⟩ := hG
  obtain ⟨c₀, -, K⟩ := hkl 𝕜 μ hμ.1
  obtain ⟨-, -, -, hc4, -, -, -, hc8⟩ := hch 𝕜
  obtain ⟨r, hr⟩ := hLG
  refine ⟨fun L' hp => ⟨⟨r, hr⟩, fun i k₀ hk => ?_⟩, fun x₀ => ⟨?_, fun i k₀ hk => hrt 𝕜 μ hμ.1 n H j _ _ w x₀ (hFE i k₀ hk)⟩,
    fun h => ⟨⟨r, fun g => ?_⟩, fun i k₀ hk a Ψ g => ?_⟩, fun δ x hδ => ⟨?_, fun i k₀ hk a Ψ g => ?_⟩⟩
  · have := (K i k₀ hk L).2.2.2.1 L' hp
    rw [← this.1, ← this.2]; exact hFE i k₀ hk
  · obtain ⟨D, hD1, hD⟩ := exists_entryBound x₀
    refine ⟨r, fun g => ⟨?_, ?_⟩⟩
    · have : (fun x => w (g * j x * j x₀)) = (fun x => w (g * j x)) ∘ fun x => x * x₀ := by
        funext x; simp [mul_assoc]
      rw [this]; exact (hr g).1.comp (continuous_id.mul continuous_const)
    · obtain ⟨B, hB⟩ := (hr g).2
      refine ⟨B * (((n : ℝ) + 1) * D) ^ r, fun x C hC hx => ?_⟩
      have h1 := hB (x * x₀) (((n : ℝ) + 1) * D * C) (by
        have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [mul_le_mul this hD1 zero_le_one (by linarith)]) (entryBound_mul x x₀ C D (by linarith) hx hD)
      rw [map_mul, ← mul_assoc] at h1
      rw [mul_pow] at h1
      linarith
  · simpa [mul_assoc] using hr (h * g)
  · simpa [mul_assoc] using hFE i k₀ hk a Ψ (h * g)
  · have hmul : ∀ t u : 𝕜ˣ, ch x (t * u) = ch x t * ch x u := fun t u => ((hc4 x).2.2 t u).1
    have hnorm : ∀ t : 𝕜ˣ, ‖ch x t‖ = md t.val ^ x.2.re := fun t => ((hc4 x).2.2 t t).2.2.2.2.1
    refine ⟨r + n * (dd 𝕜 * ⌈|x.2.re|⌉₊), fun g => ⟨?_, ?_⟩⟩
    · have : (fun y => w (g * j y) * ch x (δ (g * j y))) = fun y => w (g * j y) * (ch x (δ g) * ch x (dt y)) := by
        funext y; rw [map_mul, hδ, hmul]
      rw [this]
      exact (hr g).1.mul (continuous_const.mul ((hc4 x).1.comp detUnit_continuous₂))
    · obtain ⟨B, hB⟩ := (hr g).2
      refine ⟨B * (‖ch x (δ g)‖ * ((n.factorial : ℝ) ^ dd 𝕜) ^ ⌈|x.2.re|⌉₊), fun y C hC hy => ?_⟩
      beta_reduce
      rw [map_mul, hδ, hmul, norm_mul, norm_mul, hnorm (dt y)]
      have hB0 : 0 ≤ B := by
        have := hB 1 1 le_rfl (by
          intro a b
          constructor
          · simp only [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
          · simp only [Units.inv_eq_val_inv, inv_one, Units.val_one, Matrix.one_apply]; split_ifs <;> simp)
        simp only [one_pow, mul_one] at this
        exact le_trans (norm_nonneg _) this
      have hf1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
      have hCn : (1 : ℝ) ≤ C ^ n := one_le_pow₀ hC
      have b1 : md (dt y).val ≤ (n.factorial * C ^ n) ^ dd 𝕜 := by
        unfold md; exact pow_le_pow_left₀ (norm_nonneg _) (norm_det_le_factorial_mul_pow y.val C fun a b => (hy a b).1) _
      have b2 : (md (dt y).val)⁻¹ ≤ (n.factorial * C ^ n) ^ dd 𝕜 := by
        rw [← modulus_unit_inv, ← dinv]; unfold md
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_det_le_factorial_mul_pow (y⁻¹).val C fun a b => (hy a b).2) _
      have h3 := rpow_le_pow_natCeil_abs _ _ x.2.re (modulus_unit_pos (dt y)) (one_le_pow₀ (by nlinarith)) b1 b2
      have h4 : ((n.factorial * C ^ n : ℝ) ^ dd 𝕜) ^ ⌈|x.2.re|⌉₊ = ((n.factorial : ℝ) ^ dd 𝕜) ^ ⌈|x.2.re|⌉₊ * C ^ (n * (dd 𝕜 * ⌈|x.2.re|⌉₊)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul C, ← pow_mul C, mul_assoc]
      rw [h4] at h3
      have h5 := hB y C hC hy
      have hC0 : 0 ≤ C := by linarith
      have hq : 0 ≤ B * C ^ r := mul_nonneg hB0 (pow_nonneg hC0 _)
      have hq2 : 0 ≤ ‖ch x (δ g)‖ * md (dt y).val ^ x.2.re := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (modulus_unit_pos _).le _)
      calc ‖w (g * j y)‖ * (‖ch x (δ g)‖ * md (dt y).val ^ x.2.re) ≤ (B * C ^ r) * (‖ch x (δ g)‖ * (((n.factorial : ℝ) ^ dd 𝕜) ^ ⌈|x.2.re|⌉₊ * C ^ (n * (dd 𝕜 * ⌈|x.2.re|⌉₊)))) := by
            gcongr
        _ = _ := by rw [pow_add]; ring
  · have hmul : ∀ t u : 𝕜ˣ, ch x (t * u) = ch x t * ch x u := fun t u => ((hc4 x).2.2 t u).1
    have hne : ∀ t : 𝕜ˣ, ch x t ≠ 0 := fun t => ((hc4 x).2.2 t t).2.1
    have hinv : ∀ t : 𝕜ˣ, ch x t⁻¹ = (ch x t)⁻¹ := fun t => ((hc4 x).2.2 t t).2.2.1
    have hk' : IsRapidDecayAtZeroAndInfinity fun u : 𝕜ˣ => k₀ u * ch x u := (hc8 k₀ hk).1 x
    have S := hksh 𝕜 μ hμ.1 i k₀ x L hk
    have T := hFE (i + x.1) _ hk' a Ψ g
    rw [S.1, S.2]
    have fL : (fun y : GL (Fin n) 𝕜 => Ψ y.val * (w (g * j y) * ch x (δ (g * j y))) * (leftListKernel μ (i + x.1) (fun u => k₀ u * ch x u) L (a * dt y) / ch x (a * dt y)) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) =
        fun y => (Ψ y.val * w (g * j y) * leftListKernel μ (i + x.1) (fun u => k₀ u * ch x u) L (a * dt y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) * (ch x (δ g) / ch x a) := by
      funext y
      rw [map_mul, hδ, hmul, hmul]
      have := hne a; have := hne (dt y)
      field_simp
    have fR : (fun y : GL (Fin n) 𝕜 => MatrixFourierTransform₂ μ Ψ y.val * (w (g * j y⁻¹) * ch x (δ (g * j y⁻¹))) * (rightListKernel μ (i + x.1) (fun u => k₀ u * ch x u) L (a / dt y) / ch x (a / dt y)) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) =
        fun y => (MatrixFourierTransform₂ μ Ψ y.val * w (g * j y⁻¹) * rightListKernel μ (i + x.1) (fun u => k₀ u * ch x u) L (a / dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) * (ch x (δ g) / ch x a) := by
      funext y
      rw [map_mul, hδ, dinv, hmul, hinv, div_eq_mul_inv a, hmul, hinv]
      have := hne a; have := hne (dt y)
      field_simp
    rw [fL, fR, groupIntegral_mul_const_eq, groupIntegral_mul_const_eq, T]

end GeneralLinearForms.Proofs₂.MatrixEntryBounds₂
