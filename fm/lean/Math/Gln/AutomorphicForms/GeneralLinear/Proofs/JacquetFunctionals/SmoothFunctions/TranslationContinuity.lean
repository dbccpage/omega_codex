import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.FrechetLieDerivative

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothTranslationContinuity
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.FrechetLieDerivative GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem base (h3 : SmoothNormPolynomialGrowth) (hk1d : InducedSpaceStability) (L : List CharacterEntry) (R : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ (B : ℝ)
    (y : GL (Fin n) 𝕜) (ε : ℝ), 0 ≤ ε → ((n : ℝ) + 1) * ε ≤ 1 / 4 → (∀ a b, ‖(y.val - 1) a b‖ ≤ ε) → PBk 1 f B →
    ∀ x, IsUnitaryGL x → ‖f (x * y) - f x‖ ≤ A * ε * B := by
  obtain ⟨A', hA', hr⟩ := r3' (𝕜 := 𝕜) (n := n) h3 L R 0
  set K : ℝ := (Fintype.card (Fin n × Fin n × Bool) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  refine ⟨K * (n * 2 * A'), by positivity, fun M hM f hf B y ε h0 hn hy hB x hx => ?_⟩
  obtain ⟨Φ, H⟩ := rep_one hf.1
  have hB0 := derivBound_nonneg₂ hB
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set U := y.val - 1 with hU
  have hsU : ∀ s : ℝ, |s| ≤ 2 → ∀ a b, ‖(s • U) a b‖ ≤ 2 * ε := fun s hs a b => by
    rw [Matrix.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hs (hy a b) (norm_nonneg _) (by norm_num)
  have hn2 : (n : ℝ) * (2 * ε) ≤ 1 / 2 := by nlinarith
  have hun : ∀ s : ℝ, |s| ≤ 2 → IsUnit (1 + s • U) := fun s hs => unit_of _ _ hn2 (hsU s hs)
  let gs : ℝ → GL (Fin n) 𝕜 := fun s => if h : IsUnit (1 + s • U) then h.unit else 1
  have hval : ∀ s : ℝ, |s| ≤ 2 → (gs s).val = 1 + s • U := fun s hs => by
    simp only [gs, dif_pos (hun s hs)]; exact IsUnit.unit_spec _
  have hg1 : gs 1 = y := Units.ext (by rw [hval 1 (by norm_num), one_smul, hU, add_sub_cancel])
  have hg0 : gs 0 = 1 := Units.ext (by rw [hval 0 (by norm_num), zero_smul, add_zero]; rfl)
  have hinv : ∀ s : ℝ, |s| ≤ 2 → ∀ a b, ‖(gs s).inv a b‖ ≤ 2 := fun s hs =>
    (inv_bd (s • U) (gs s).inv (2 * ε) (by positivity) hn2 (hsU s hs) (by rw [← hval s hs]; exact (gs s).val_inv)).1
  have hε : ε ≤ 1 / 4 := by nlinarith [mul_nonneg hnn h0]
  have hbn : ∀ s : ℝ, |s| ≤ 2 → HasEntriesBoundedBy 2 (gs s) := fun s hs a b => ⟨by
    rw [hval s hs, Matrix.add_apply]
    exact (norm_add_le _ _).trans (by linarith [one_le (𝕜 := 𝕜) a b, hsU s hs a b]), hinv s hs a b⟩
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => f (x * gs u)) (li ((gs s)⁻¹.val * U) f (x * gs s)) s := fun s hs => by
    have hs2 : |s| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have hp : HasDerivAt (fun u : ℝ => vl (x * gs u)) (uv (x.val * U)) s := by
      have h1 : HasDerivAt (fun u : ℝ => uv x.val + u • uv (x.val * U)) (uv (x.val * U)) s := by
        have := ((hasDerivAt_id s).smul_const (uv (x.val * U))).const_add (uv x.val)
        simpa using this
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show (-2 : ℝ) < s by linarith [hs.1]) (show s < 2 by linarith [hs.2])] with u hu
      have hu2 : |u| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      show ((x * gs u).val : Matrix _ _ 𝕜) = x.val + u • (x.val * U)
      rw [Units.val_mul, hval u hu2, mul_add, mul_one, Matrix.mul_smul]
    have := H.chain hp
    rw [GeneralLinearForms.Proofs₂.FrechetLieDerivative.Rep.expand H] at this
    have e : (x * gs s)⁻¹.val * (x.val * U) = (gs s)⁻¹.val * U := by
      rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (x⁻¹).val, Units.inv_mul, Matrix.one_mul]
    rw [e] at this
    exact this
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun u => f (x * gs u)) (C := K * (n * 2 * A') * ε * B)
    (fun s hs => (hd s hs).hasDerivWithinAt) (fun s hs => by
      have hs2 : |s| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      rw [lieDeriv_apply_eq_sum_basisField hf.1]
      have hterm : ∀ p : Fin n × Fin n × Bool, ‖((co p ((gs s)⁻¹.val * U) : ℝ) : ℂ) * fld p f (x * gs s)‖ ≤ n * (2 * ε) * (A' * B) := fun p => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have k1 := (co_le p _).trans (mul_entry_le (gs s)⁻¹.val U 2 ε (by norm_num) (hinv s hs2) hy p.1 p.2.1)
        have k2 := hr M hM (fld p f) ((hk1d 𝕜 n M f f hf hf).2.1 _) B (gs s) (hbn s hs2) (derivBound_basisField hB p) [] le_rfl x hx
        exact mul_le_mul k1 k2 (norm_nonneg _) (by positivity)
      calc _ ≤ ∑ _p : Fin n × Fin n × Bool, n * (2 * ε) * (A' * B) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hterm p)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
  simpa [hg1, hg0] using key

theorem co_sub (p : Fin n × Fin n × Bool) (Y Z : Matrix (Fin n) (Fin n) 𝕜) : co p (Y - Z) = co p Y - co p Z := by
  unfold LieDerivativeTranslation.co; split_ifs <;> simp

theorem coef (y : GL (Fin n) 𝕜) (ε : ℝ) (h0 : 0 ≤ ε) (hn : ((n : ℝ) + 1) * ε ≤ 1 / 4) (hy : ∀ a b, ‖(y.val - 1) a b‖ ≤ ε)
    (p q : Fin n × Fin n × Bool) : |co q (y⁻¹.val * single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1) * y.val - single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1))| ≤ (4 * n + 1) * ε := by
  refine (co_le _ _).trans ?_
  set ζ : 𝕜 := (if p.2.2 then (RCLike.I : 𝕜) else 1) with hζ
  have hζ1 : ‖ζ‖ ≤ 1 := norm_unit _
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hε : ε ≤ 1 / 4 := by nlinarith [mul_nonneg hnn h0]
  have k1 := (near y ε h0 hn hy).2 q.1 p.1
  have k2 := hy p.2.1 q.2.1
  rw [Matrix.sub_apply] at k1 k2
  have e1 : (y⁻¹.val * single p.1 p.2.1 ζ * y.val) q.1 q.2.1 = y.inv q.1 p.1 * ζ * y.val p.2.1 q.2.1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single p.2.1]
    · congr 1
      rw [Matrix.mul_apply, Finset.sum_eq_single p.1]
      · simp
      · intro c _ hc; simp [Matrix.single_apply, Ne.symm hc]
      · simp
    · intro c _ hc
      have : (y⁻¹.val * single p.1 p.2.1 ζ) q.1 c = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun d _ => by simp [Matrix.single_apply, Ne.symm hc]
      rw [this, zero_mul]
    · simp
  have e2 : (single p.1 p.2.1 ζ : Matrix (Fin n) (Fin n) 𝕜) q.1 q.2.1 = (1 : Matrix (Fin n) (Fin n) 𝕜) q.1 p.1 * ζ * (1 : Matrix (Fin n) (Fin n) 𝕜) p.2.1 q.2.1 := by
    simp only [Matrix.single_apply, Matrix.one_apply]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2.1 = q.2.1 <;> simp [h1, h2, eq_comm]
  rw [Matrix.sub_apply, e1, e2]
  set a := y.inv q.1 p.1
  set b := y.val p.2.1 q.2.1
  set i := (1 : Matrix (Fin n) (Fin n) 𝕜) q.1 p.1 with hi
  set j := (1 : Matrix (Fin n) (Fin n) 𝕜) p.2.1 q.2.1 with hj
  have e : a * ζ * b - i * ζ * j = ζ * (i * (b - j) + (a - i) * j + (a - i) * (b - j)) := by ring
  have li' : ‖i‖ ≤ 1 := one_le _ _
  have lj : ‖j‖ ≤ 1 := one_le _ _
  have t1 : ‖i * (b - j)‖ ≤ ε := by
    rw [norm_mul]; calc _ ≤ 1 * ε := mul_le_mul li' k2 (norm_nonneg _) zero_le_one
      _ = ε := one_mul _
  have t2 : ‖(a - i) * j‖ ≤ 2 * n * ε := by
    rw [norm_mul]; calc _ ≤ 2 * n * ε * 1 := mul_le_mul k1 lj (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have t3 : ‖(a - i) * (b - j)‖ ≤ 2 * n * ε := by
    rw [norm_mul]; calc _ ≤ 2 * n * ε * 1 := mul_le_mul k1 (k2.trans (by linarith)) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  rw [e, norm_mul]
  have s1 := norm_add_le (i * (b - j) + (a - i) * j) ((a - i) * (b - j))
  have s2 := norm_add_le (i * (b - j)) ((a - i) * j)
  calc ‖ζ‖ * ‖i * (b - j) + (a - i) * j + (a - i) * (b - j)‖ ≤ 1 * ((4 * n + 1) * ε) := mul_le_mul hζ1 (by linarith) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem diff_eq (f : GL (Fin n) 𝕜 → ℂ) (y : GL (Fin n) 𝕜) : (fun x : GL (Fin n) 𝕜 => f (x * y) - f x) = (-1 : ℂ) • f + FrechetLieDerivative.RightTranslate₂ y f := by
  funext x; simp [FrechetLieDerivative.RightTranslate₂]; ring

theorem letter (f : GL (Fin n) 𝕜 → ℂ) (hS : Sm f) (y : GL (Fin n) 𝕜) (p : Fin n × Fin n × Bool) :
    fld p ((-1 : ℂ) • f + FrechetLieDerivative.RightTranslate₂ y f) = ∑ q : Fin n × Fin n × Bool,
      ((co q (y⁻¹.val * single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1) * y.val - single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)) : ℝ) : ℂ) •
        FrechetLieDerivative.RightTranslate₂ y (fld q f) + ((-1 : ℂ) • fld p f + FrechetLieDerivative.RightTranslate₂ y (fld p f)) := by
  have h0 : fld p ((-1 : ℂ) • f + FrechetLieDerivative.RightTranslate₂ y f) = (-1 : ℂ) • fld p f + fld p (FrechetLieDerivative.RightTranslate₂ y f) := lieDeriv_smul_add hS (smooth_translate_right hS y) (-1) _
  rw [h0]
  funext x
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, FrechetLieDerivative.RightTranslate₂]
  have h1 : fld p (FrechetLieDerivative.RightTranslate₂ y f) x = li (y⁻¹.val * single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1) * y.val) f (x * y) := lieDeriv_translate_right hS _ y x
  have h2 : fld p f (x * y) = li (single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)) f (x * y) := rfl
  rw [h1, lieDeriv_apply_eq_sum_basisField hS, h2, lieDeriv_apply_eq_sum_basisField hS]
  simp only [co_sub, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem step (h3 : SmoothNormPolynomialGrowth) (hk1d : InducedSpaceStability) (L : List CharacterEntry) (R : ℝ) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ (B : ℝ)
    (y : GL (Fin n) 𝕜) (ε : ℝ), 0 ≤ ε → ((n : ℝ) + 1) * ε ≤ 1 / 4 → (∀ a b, ‖(y.val - 1) a b‖ ≤ ε) → PBk (N + 1) f B →
    PBk N (fun x : GL (Fin n) 𝕜 => f (x * y) - f x) (A * ε * B) := by
  obtain ⟨A0, hA0, hb⟩ := base (𝕜 := 𝕜) (n := n) h3 hk1d L R
  set K : ℝ := (Fintype.card (Fin n × Fin n × Bool) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  induction N with
  | zero =>
    refine ⟨A0, hA0, fun M hM f hf B y ε h0 hn hy hB w hw x hx => ?_⟩
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hb M hM f hf B y ε h0 hn hy hB x hx
  | succ N ih =>
    obtain ⟨A1, hA1, ih⟩ := ih
    obtain ⟨A', hA', hr⟩ := r3' (𝕜 := 𝕜) (n := n) h3 L R N
    refine ⟨A0 + K * (4 * n + 1) * A' + A1, by positivity, fun M hM f hf B y ε h0 hn hy hB w hw x hx => ?_⟩
    have hB0 := derivBound_nonneg₂ hB
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases List.eq_nil_or_concat' w with rfl | ⟨w, p, rfl⟩
    · have k := hb M hM f hf B y ε h0 hn hy (derivBound_mono_order (by omega) hB) x hx
      have : 0 ≤ (K * (4 * n + 1) * A' + A1) * ε * B := by positivity
      have e : (A0 + K * (4 * n + 1) * A' + A1) * ε * B = A0 * ε * B + (K * (4 * n + 1) * A' + A1) * ε * B := by ring
      rw [e]
      exact k.trans (by linarith)
    · have hw' : w.length ≤ N := by simp at hw; omega
      have hq : ∀ q, fld q f ∈ NormalisedPrincipalSeries (n := n) M := fun q => (hk1d 𝕜 n M f f hf hf).2.1 _
      have hSq : ∀ q, Sm (FrechetLieDerivative.RightTranslate₂ y (fld q f)) := fun q => smooth_translate_right (hq q).1 y
      have hSp : Sm ((-1 : ℂ) • fld p f + FrechetLieDerivative.RightTranslate₂ y (fld p f)) := smooth_smul_add₃ (hq p).1 (hSq p) (-1)
      rw [diff_eq, wordDeriv_concat₂, letter f hf.1 y p, (lin_sum Finset.univ _ _ hSq _ hSp).2 w, ← diff_eq]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have t2 := ih M hM (fld p f) (hq p) B y ε h0 hn hy (derivBound_basisField hB p) w hw' x hx
      have t1 : ∀ q : Fin n × Fin n × Bool, ‖((co q (y⁻¹.val * single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1) * y.val - single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)) : ℝ) : ℂ) *
          wordDerivative w (FrechetLieDerivative.RightTranslate₂ y (fld q f)) x‖ ≤ (4 * n + 1) * ε * (A' * B) := fun q => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (coef y ε h0 hn hy p q)
          (hr M hM (fld q f) (hq q) B y (near y ε h0 hn hy).1 (derivBound_mono_order (by omega) (derivBound_basisField hB q)) w hw' x hx)
          (norm_nonneg _) (by positivity)
      have t3 : ‖∑ q : Fin n × Fin n × Bool, ((co q (y⁻¹.val * single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1) * y.val - single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)) : ℝ) : ℂ) *
          wordDerivative w (FrechetLieDerivative.RightTranslate₂ y (fld q f)) x‖ ≤ K * ((4 * n + 1) * ε * (A' * B)) :=
        calc _ ≤ ∑ _q : Fin n × Fin n × Bool, (4 * n + 1) * ε * (A' * B) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => t1 q)
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK]
      refine (norm_add_le _ _).trans ?_
      have : 0 ≤ A0 * ε * B := by positivity
      have e : (A0 + K * (4 * n + 1) * A' + A1) * ε * B = A0 * ε * B + K * ((4 * n + 1) * ε * (A' * B)) + A1 * ε * B := by ring
      rw [e]
      linarith

theorem main : St_k1 → LieDerivativeRules → ChainRuleAlongCurve → InducedSpaceStability → St_k2 → SmoothNormPolynomialGrowth → SmoothNormTranslationLipschitz := by
  intro _ _ _ hk1d _ h3 𝕜 _ n L R N
  obtain ⟨A, _, h⟩ := step (𝕜 := 𝕜) (n := n) h3 hk1d L R N
  have hp : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
  refine ⟨A, 1 / (4 * ((n : ℝ) + 1)), by positivity, fun M hM f hf B y ε h0 hε hy hB => ?_⟩
  refine h M hM f hf B y ε h0 ?_ hy hB
  rw [le_div_iff₀ hp] at hε
  linarith

end GeneralLinearForms.Proofs₂.SmoothTranslationContinuity
