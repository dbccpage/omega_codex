import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.LieDerivativeBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LieTaylorRemainder
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.FrechetLieDerivative GeneralLinearForms.Proofs₂.LieDerivativeBound GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev RealBasisMatrix₃ (p : Fin n × Fin n × Bool) : Matrix (Fin n) (Fin n) 𝕜 := single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)
abbrev RealBasisCard (n : ℕ) : ℝ := (Fintype.card (Fin n × Fin n × Bool) : ℝ)
def Tq (y : GL (Fin n) 𝕜) (f : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := fun x => f (x * y) - f x - li (y.val - 1) f x

theorem norm_Xp_apply_le_one (p : Fin n × Fin n × Bool) (a b : Fin n) : ‖(RealBasisMatrix₃ p : Matrix (Fin n) (Fin n) 𝕜) a b‖ ≤ 1 := by
  show ‖(single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1) : Matrix (Fin n) (Fin n) 𝕜) a b‖ ≤ 1
  rw [Matrix.single_apply]
  split_ifs
  · exact norm_unit true
  · exact norm_unit false
  · simp

theorem base2 (h3 : SmoothNormPolynomialGrowth) (hk1d : InducedSpaceStability) (L : List CharacterEntry) (R : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ (B : ℝ)
    (y : GL (Fin n) 𝕜) (ε : ℝ), 0 ≤ ε → ((n : ℝ) + 1) * ε ≤ 1 / 4 → (∀ a b, ‖(y.val - 1) a b‖ ≤ ε) → PBk 2 f B →
    ∀ x, IsUnitaryGL x → ‖Tq y f x‖ ≤ A * ε ^ 2 * B := by
  obtain ⟨A', hA', hr⟩ := r3' (𝕜 := 𝕜) (n := n) h3 L R 0
  obtain ⟨A0, hA0, hb⟩ := GeneralLinearForms.Proofs₂.SmoothTranslationContinuity.base (𝕜 := 𝕜) (n := n) h3 hk1d L R
  have hK0 : 0 ≤ RealBasisCard n := Nat.cast_nonneg _
  refine ⟨A' * (RealBasisCard n * (n * (4 * n))) + A0 * RealBasisCard n, by positivity, fun M hM f hf B y ε h0 hn hy hB x hx => ?_⟩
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
  have hinv : ∀ s : ℝ, |s| ≤ 2 → (∀ a b, ‖(gs s).inv a b‖ ≤ 2) ∧ ∀ a b, ‖((gs s).inv - 1) a b‖ ≤ 2 * n * (2 * ε) := fun s hs =>
    inv_bd (s • U) (gs s).inv (2 * ε) (by positivity) hn2 (hsU s hs) (by rw [← hval s hs]; exact (gs s).val_inv)
  have hε : ε ≤ 1 / 4 := by nlinarith [mul_nonneg hnn h0]
  have hbn : ∀ s : ℝ, |s| ≤ 2 → HasEntriesBoundedBy 2 (gs s) := fun s hs a b => ⟨by
    rw [hval s hs, Matrix.add_apply]
    exact (norm_add_le _ _).trans (by linarith [one_le (𝕜 := 𝕜) a b, hsU s hs a b]), (hinv s hs).1 a b⟩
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
  have hhU : li U f ∈ NormalisedPrincipalSeries (n := n) M := (hk1d 𝕜 n M f f hf hf).2.1 _
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun u : ℝ => f (x * gs u) - u • li U f x)
    (C := (A' * (RealBasisCard n * (n * (4 * n))) + A0 * RealBasisCard n) * ε ^ 2 * B)
    (fun s hs => ((hd s hs).sub ((hasDerivAt_id s).smul_const (li U f x))).hasDerivWithinAt) (fun s hs => by
      have hs2 : |s| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      set W := ((gs s).inv - 1) * U with hW
      have eW : (gs s)⁻¹.val * U = U + W := by
        rw [hW, sub_mul, one_mul]
        show (gs s).inv * U = U + ((gs s).inv * U - U)
        abel
      have hWe : ∀ a b, ‖W a b‖ ≤ n * (2 * n * (2 * ε) * ε) := mul_entry_le _ _ _ _ (by positivity) (hinv s hs2).2 hy
      have t1 := hr M hM (li W f) ((hk1d 𝕜 n M f f hf hf).2.1 _) _ (gs s) (hbn s hs2) (PBk_li_of_norm_apply_le hf.1 (derivBound_mono_order (by omega) hB : PBk (0 + 1) f B) W _ hWe) [] le_rfl x hx
      have hsy : ∀ a b, ‖((gs s).val - 1) a b‖ ≤ ε := fun a b => by
        rw [hval s hs2, add_sub_cancel_left, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans (hy a b)
      have t2 := hb M hM (li U f) hhU _ (gs s) ε h0 hn hsy (PBk_li_of_norm_apply_le hf.1 (hB : PBk (1 + 1) f B) U ε hy) x hx
      have e3 : li ((gs s)⁻¹.val * U) f (x * gs s) - (1 : ℝ) • li U f x = li W f (x * gs s) + (li U f (x * gs s) - li U f x) := by
        rw [eW, lieDeriv_add_left₂ hf.1, Pi.add_apply, one_smul]; ring
      rw [e3]
      refine (norm_add_le _ _).trans ?_
      have t1' : ‖li W f (x * gs s)‖ ≤ A' * (RealBasisCard n * (n * (2 * n * (2 * ε) * ε) * B)) := t1
      calc _ ≤ A' * (RealBasisCard n * (n * (2 * n * (2 * ε) * ε) * B)) + A0 * ε * (RealBasisCard n * (ε * B)) := add_le_add t1' t2
        _ = _ := by ring)
  simp only [hg1, hg0, mul_one, one_smul, zero_smul, sub_zero] at key
  have e4 : Tq y f x = f (x * y) - li U f x - f x := by unfold Tq; ring
  rw [e4]; exact key

theorem conj_id (V X Z : Matrix (Fin n) (Fin n) 𝕜) (hV : V * (1 + Z) = 1) : V * X * (1 + Z) = X + ((X * Z - Z * X) + (V - 1) * (X * Z - Z * X)) := by
  have hV' : V + V * Z = 1 := by rw [← hV, mul_add, mul_one]
  have hX : X = V * X + V * Z * X := by rw [← add_mul, hV', one_mul]
  calc V * X * (1 + Z) = (V * X + V * Z * X) + (V * X * Z - V * Z * X) := by noncomm_ring
    _ = X + (V * X * Z - V * Z * X) := by rw [← hX]
    _ = _ := by noncomm_ring

theorem taylorRemainder_eq (y : GL (Fin n) 𝕜) (f : GL (Fin n) 𝕜 → ℂ) : Tq y f = (-1 : ℂ) • li (y.val - 1) f + ((-1 : ℂ) • f + FrechetLieDerivative.RightTranslate₂ y f) := by
  funext x; simp [Tq, FrechetLieDerivative.RightTranslate₂]; ring

theorem basisField_taylorRemainder (f : GL (Fin n) 𝕜 → ℂ) (hS : Sm f) (y : GL (Fin n) 𝕜) (p : Fin n × Fin n × Bool) :
    fld p (Tq y f) = Tq y (fld p f) + (((-1 : ℂ) • li (RealBasisMatrix₃ p * (y.val - 1) - (y.val - 1) * RealBasisMatrix₃ p) f + FrechetLieDerivative.RightTranslate₂ y (li (RealBasisMatrix₃ p * (y.val - 1) - (y.val - 1) * RealBasisMatrix₃ p) f)) +
      FrechetLieDerivative.RightTranslate₂ y (li ((y.inv - 1) * (RealBasisMatrix₃ p * (y.val - 1) - (y.val - 1) * RealBasisMatrix₃ p)) f)) := by
  set Z := y.val - 1 with hZ
  have hy1 : y.val = 1 + Z := by rw [hZ, add_sub_cancel]
  have h0 : fld p (Tq y f) = (-1 : ℂ) • li (RealBasisMatrix₃ p) (li Z f) + ((-1 : ℂ) • li (RealBasisMatrix₃ p) f + li (RealBasisMatrix₃ p) (FrechetLieDerivative.RightTranslate₂ y f)) := by
    rw [taylorRemainder_eq]
    show li (RealBasisMatrix₃ p) _ = _
    rw [lieDeriv_smul_add (Sm_li_of_Sm hS _) (smooth_smul_add₃ hS (smooth_translate_right hS y) (-1)), lieDeriv_smul_add hS (smooth_translate_right hS y)]
  rw [h0, comm hS (RealBasisMatrix₃ p) Z]
  funext x
  have h1 : li (RealBasisMatrix₃ p) (FrechetLieDerivative.RightTranslate₂ y f) x = li (y⁻¹.val * RealBasisMatrix₃ p * y.val) f (x * y) := lieDeriv_translate_right hS _ y x
  have h2 : y⁻¹.val * RealBasisMatrix₃ p * y.val = RealBasisMatrix₃ p + ((RealBasisMatrix₃ p * Z - Z * RealBasisMatrix₃ p) + (y.inv - 1) * (RealBasisMatrix₃ p * Z - Z * RealBasisMatrix₃ p)) := by
    have hV : y.inv * (1 + Z) = 1 := by rw [← hy1]; exact y.inv_val
    have := conj_id y.inv (RealBasisMatrix₃ p) Z hV
    rw [← hy1] at this
    exact this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tq, FrechetLieDerivative.RightTranslate₂]
  rw [h1, h2, lieDeriv_add_left₂ hS, lieDeriv_add_left₂ hS]
  simp only [Pi.add_apply]
  show _ = li (RealBasisMatrix₃ p) f (x * y) - li (RealBasisMatrix₃ p) f x - li Z (li (RealBasisMatrix₃ p) f) x + _
  ring

theorem step2 (h3 : SmoothNormPolynomialGrowth) (hk1d : InducedSpaceStability) (L : List CharacterEntry) (R : ℝ) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ (B : ℝ)
    (y : GL (Fin n) 𝕜) (ε : ℝ), 0 ≤ ε → ((n : ℝ) + 1) * ε ≤ 1 / 4 → (∀ a b, ‖(y.val - 1) a b‖ ≤ ε) → PBk (N + 2) f B → PBk N (Tq y f) (A * ε ^ 2 * B) := by
  obtain ⟨A0, hA0, hb⟩ := base2 (𝕜 := 𝕜) (n := n) h3 hk1d L R
  have hK0 : 0 ≤ RealBasisCard n := Nat.cast_nonneg _
  induction N with
  | zero =>
    refine ⟨A0, hA0, fun M hM f hf B y ε h0 hn hy hB w hw x hx => ?_⟩
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hb M hM f hf B y ε h0 hn hy hB x hx
  | succ N ih =>
    obtain ⟨A1, hA1, ih⟩ := ih
    obtain ⟨A', hA', hr⟩ := r3' (𝕜 := 𝕜) (n := n) h3 L R N
    obtain ⟨A4, hA4, h4⟩ := GeneralLinearForms.Proofs₂.SmoothTranslationContinuity.step (𝕜 := 𝕜) (n := n) h3 hk1d L R N
    refine ⟨A0 + A1 + A4 * (RealBasisCard n * (2 * n)) + A' * (RealBasisCard n * (n * (2 * n * (2 * n)))), by positivity, fun M hM f hf B y ε h0 hn hy hB w hw x hx => ?_⟩
    have hB0 := derivBound_nonneg₂ hB
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases List.eq_nil_or_concat' w with rfl | ⟨w, p, rfl⟩
    · have k := hb M hM f hf B y ε h0 hn hy (derivBound_mono_order (by omega) hB) x hx
      have : 0 ≤ (A1 + A4 * (RealBasisCard n * (2 * n)) + A' * (RealBasisCard n * (n * (2 * n * (2 * n))))) * ε ^ 2 * B := by positivity
      have e : (A0 + A1 + A4 * (RealBasisCard n * (2 * n)) + A' * (RealBasisCard n * (n * (2 * n * (2 * n))))) * ε ^ 2 * B =
          A0 * ε ^ 2 * B + (A1 + A4 * (RealBasisCard n * (2 * n)) + A' * (RealBasisCard n * (n * (2 * n * (2 * n))))) * ε ^ 2 * B := by ring
      rw [e]
      exact k.trans (by linarith)
    · have hw' : w.length ≤ N := by simp at hw; omega
      set Z := y.val - 1 with hZ
      set Cp := RealBasisMatrix₃ p * Z - Z * RealBasisMatrix₃ p with hCp
      set Wp := (y.inv - 1) * Cp with hWp
      have hq : fld p f ∈ NormalisedPrincipalSeries (n := n) M := (hk1d 𝕜 n M f f hf hf).2.1 _
      have hC : li Cp f ∈ NormalisedPrincipalSeries (n := n) M := (hk1d 𝕜 n M f f hf hf).2.1 _
      have hW : li Wp f ∈ NormalisedPrincipalSeries (n := n) M := (hk1d 𝕜 n M f f hf hf).2.1 _
      have hCe : ∀ a b, ‖Cp a b‖ ≤ 2 * n * ε := fun a b => by
        rw [hCp, Matrix.sub_apply]
        have a1 := mul_entry_le (RealBasisMatrix₃ p) Z 1 ε zero_le_one (norm_Xp_apply_le_one p) hy a b
        have a2 := mul_entry_le Z (RealBasisMatrix₃ p) ε 1 h0 hy (norm_Xp_apply_le_one p) a b
        refine (norm_sub_le _ _).trans ?_
        linarith
      have hWe : ∀ a b, ‖Wp a b‖ ≤ n * (2 * n * ε * (2 * n * ε)) := mul_entry_le _ _ _ _ (by positivity) (near y ε h0 hn hy).2 hCe
      have sT : Sm (Tq y (fld p f)) := by
        rw [taylorRemainder_eq]; exact smooth_smul_add₃ (Sm_li_of_Sm hq.1 _) (smooth_smul_add₃ hq.1 (smooth_translate_right hq.1 y) (-1)) (-1)
      have sC : Sm ((-1 : ℂ) • li Cp f + FrechetLieDerivative.RightTranslate₂ y (li Cp f)) := smooth_smul_add₃ hC.1 (smooth_translate_right hC.1 y) (-1)
      have sW : Sm (FrechetLieDerivative.RightTranslate₂ y (li Wp f)) := smooth_translate_right hW.1 y
      have lin2 : ∀ {u v : GL (Fin n) 𝕜 → ℂ}, Sm u → Sm v → wordDerivative w (u + v) = wordDerivative w u + wordDerivative w v := fun {u v} hu hv => by
        have := wordDeriv_smul_add₂ hu hv 1 w
        simpa using this
      have sCW : Sm (((-1 : ℂ) • li Cp f + FrechetLieDerivative.RightTranslate₂ y (li Cp f)) + FrechetLieDerivative.RightTranslate₂ y (li Wp f)) := by
        have := smooth_smul_add₃ sC sW 1
        simpa using this
      rw [wordDeriv_concat₂, basisField_taylorRemainder f hf.1 y p, lin2 sT sCW, lin2 sC sW, ← GeneralLinearForms.Proofs₂.SmoothTranslationContinuity.diff_eq]
      simp only [Pi.add_apply]
      have t1 := ih M hM (fld p f) hq B y ε h0 hn hy (derivBound_basisField hB p) w hw' x hx
      have t2 := h4 M hM (li Cp f) hC _ y ε h0 hn hy (PBk_li_of_norm_apply_le hf.1 (derivBound_mono_order (by omega) hB : PBk (N + 1 + 1) f B) Cp _ hCe) w hw' x hx
      have t3 := hr M hM (li Wp f) hW _ y (near y ε h0 hn hy).1 (PBk_li_of_norm_apply_le hf.1 (derivBound_mono_order (by omega) hB : PBk (N + 1) f B) Wp _ hWe) w hw' x hx
      refine (norm_add_le _ _).trans ((add_le_add t1 ((norm_add_le _ _).trans (add_le_add t2 t3))).trans ?_)
      have : 0 ≤ A0 * ε ^ 2 * B := by positivity
      have e : (A0 + A1 + A4 * (RealBasisCard n * (2 * n)) + A' * (RealBasisCard n * (n * (2 * n * (2 * n))))) * ε ^ 2 * B =
          A0 * ε ^ 2 * B + (A1 * ε ^ 2 * B + (A4 * ε * (RealBasisCard n * (2 * n * ε * B)) + A' * (RealBasisCard n * (n * (2 * n * ε * (2 * n * ε)) * B)))) := by ring
      rw [e]
      linarith

theorem main : St_k1 → LieDerivativeRules → ChainRuleAlongCurve → InducedSpaceStability → St_k2 → SmoothNormPolynomialGrowth → FirstOrderTaylorSmoothNorm := by
  intro _ _ _ hk1d _ h3 𝕜 _ n L R N
  obtain ⟨A, _, h⟩ := step2 (𝕜 := 𝕜) (n := n) h3 hk1d L R N
  have hp : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
  refine ⟨A, 1 / (4 * ((n : ℝ) + 1)), by positivity, fun M hM f hf B y ε h0 hε hy hB => ?_⟩
  refine h M hM f hf B y ε h0 ?_ hy hB
  rw [le_div_iff₀ hp] at hε
  linarith

end GeneralLinearForms.Proofs₂.LieTaylorRemainder
