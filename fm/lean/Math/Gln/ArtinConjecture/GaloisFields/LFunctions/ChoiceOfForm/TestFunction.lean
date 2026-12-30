import Gln.ArtinConjecture.GaloisFields.LFunctions.ChoiceOfForm.ExceptionalMass
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.HankelTransform
set_option autoImplicit false
open MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Pick
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

theorem card_Icc_ceil_floor_bounds {T : ℝ} (hT : 4 ≤ T) :
    T / 2 ≤ ((Finset.Icc ⌈T⌉ ⌊2 * T⌋).card : ℝ) ∧ ((Finset.Icc ⌈T⌉ ⌊2 * T⌋).card : ℝ) ≤ 2 * T := by
  rw [Int.card_Icc]
  have h1 := Int.ceil_lt_add_one T
  have h2 := Int.lt_floor_add_one (2 * T)
  have h3 := Int.le_ceil T
  have h4 := Int.floor_le (2 * T)
  have hnn : (0 : ℤ) ≤ ⌊2 * T⌋ + 1 - ⌈T⌉ := by
    have : (0 : ℝ) ≤ ((⌊2 * T⌋ + 1 - ⌈T⌉ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have he : (((⌊2 * T⌋ + 1 - ⌈T⌉).toNat : ℕ) : ℝ) = ((⌊2 * T⌋ + 1 - ⌈T⌉ : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [he]; push_cast
  exact ⟨by linarith, by linarith⟩

theorem log_sq {T d : ℝ} (hT : 4 ≤ T) (hd : 0 < d) :
    1 ≤ ⌊Real.log T ^ 2⌋₊ ∧ (⌊Real.log T ^ 2⌋₊ : ℝ) ≤ (1 / d) ^ 2 * T ^ (2 * d) := by
  have h0 : (0 : ℝ) < T := by linarith
  have h1 : 1 ≤ Real.log T := by
    refine (Real.le_log_iff_exp_le h0).2 ?_
    linarith [Real.exp_one_lt_d9]
  refine ⟨Nat.le_floor (by push_cast; nlinarith), (Nat.floor_le (sq_nonneg _)).trans ?_⟩
  refine (pow_le_pow_left₀ (by linarith) (Real.log_le_rpow_div h0.le hd) 2).trans (le_of_eq ?_)
  rw [div_pow, ← Real.rpow_natCast (T ^ d), ← Real.rpow_mul h0.le]
  ring_nf

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {n₀ : ℕ} (vdm : Bool) (ψ : Fin (hh B n₀) → Option B.Form)
  (η : Fin (hh B n₀) → ℝ → ℂ) (j : ℤ) (e₂ e₄ : ℝ) (m : ℕ)

def S₁ (k t : ℤ) (z : W.Pt i) : ℝ :=
  (∑ x ∈ Finset.range (3 * aa B + 6), ((‖act W i (ηP W i x) (V0 W c i e₂) (gp W i t k) z‖ / W.T i ^ ε₁ B) ^ (2 * m) +
    (‖act W i (ηP W i x) (V0i W c i e₂) (gp W i t k) z‖ / W.T i ^ ε₁ B) ^ (2 * m))) +
  (‖CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) (gp W i t k) z‖ / W.T i ^ (-9 * ε₁ B)) ^ (2 * m) +
  (‖CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) (gp W i t k) z‖ / W.T i) ^ (2 * m)

theorem S₁_nonneg (hT : 0 < W.T i) (k t : ℤ) (z : W.Pt i) : 0 ≤ S₁ W c i vdm ψ η j e₂ e₄ m k t z := by
  unfold S₁; positivity

variable {W c i vdm ψ η j e₂ e₄ m}

theorem m1 (hW : W.Ax c) (hT : 1 ≤ W.T i) (hm2 : 2 ≤ (m : ℝ)) (hma : (m : ℝ) * ε₁ B = 1) {K η' : ℝ} (hK : 0 ≤ K) (k t : ℤ)
    (hV : ∀ x : ℕ, x ≤ 3 * aa B + 5 →
      MassWeightedMean W i (fun z => ‖act W i (ηP W i x) (V0 W c i e₂) (gp W i t k) z‖ ^ (2 * m)) ≤ K * W.T i ^ η' ∧
      MassWeightedMean W i (fun z => ‖act W i (ηP W i x) (V0i W c i e₂) (gp W i t k) z‖ ^ (2 * m)) ≤ K * W.T i ^ η')
    (hlo : MassWeightedMean W i (fun z => ‖CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) (gp W i t k) z‖ ^ (2 * m)) ≤ K * W.T i ^ η' * W.T i ^ ((m : ℝ) / 10))
    (hhi : MassWeightedMean W i (fun z => ‖CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) (gp W i t k) z‖ ^ (2 * m)) ≤
      K * W.T i ^ η' * W.T i ^ (-20 * (m : ℝ) * ε₁ B)) :
    MassWeightedMean W i (S₁ W c i vdm ψ η j e₂ e₄ m k t) ≤ (2 * ((3 * aa B + 6 : ℕ) : ℝ) + 2) * (K * W.T i ^ (η' - 2)) := by
  have hT0 : 0 < W.T i := by linarith
  have key : ∀ (f : W.Pt i → ℂ) (e d : ℝ), MassWeightedMean W i (fun z => ‖f z‖ ^ (2 * m)) ≤ K * W.T i ^ η' * W.T i ^ d →
      d - e * (2 * (m : ℝ)) ≤ -2 → MassWeightedMean W i (fun z => (‖f z‖ / W.T i ^ e) ^ (2 * m)) ≤ K * W.T i ^ (η' - 2) := by
    intro f e d h hd
    refine (moment hW f (Real.rpow_pos_of_pos hT0 e) m h).trans ?_
    rw [← Real.rpow_natCast (W.T i ^ e), ← Real.rpow_mul hT0.le, mul_assoc, mul_div_assoc, rmul hT0, ← Real.rpow_sub hT0]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT ?_) hK
    push_cast; linarith
  unfold S₁
  simp only [Er_add_eq_add, Er_finset_sum]
  have k1 := key _ (-9 * ε₁ B) _ hhi (by linear_combination (-2 : ℝ) * hma)
  have k2 := key _ 1 _ hlo (by linarith)
  simp only [Real.rpow_one] at k2
  have kV : ∀ x ∈ Finset.range (3 * aa B + 6),
      MassWeightedMean W i (fun z => (‖act W i (ηP W i x) (V0 W c i e₂) (gp W i t k) z‖ / W.T i ^ ε₁ B) ^ (2 * m)) +
      MassWeightedMean W i (fun z => (‖act W i (ηP W i x) (V0i W c i e₂) (gp W i t k) z‖ / W.T i ^ ε₁ B) ^ (2 * m)) ≤
        2 * (K * W.T i ^ (η' - 2)) := by
    intro x hx
    rw [Finset.mem_range] at hx
    obtain ⟨v1, v2⟩ := hV x (by omega)
    have k3 := key _ (ε₁ B) 0 (v1.trans (le_of_eq (by rw [Real.rpow_zero, mul_one]))) (by linarith)
    have k4 := key _ (ε₁ B) 0 (v2.trans (le_of_eq (by rw [Real.rpow_zero, mul_one]))) (by linarith)
    linarith
  have hs := Finset.sum_le_card_nsmul _ _ _ kV
  rw [Finset.card_range, nsmul_eq_mul] at hs
  linarith

theorem choose_form (hW : W.Ax c) (hT : 1 ≤ W.T i) (hX : 0 < W.X i) (hT2 : 2 ≤ W.T i) (hm : m ≠ 0) {M₀ : ℕ}
    (kf : Fin M₀ → ℤ) (hkf : ∀ k : ℤ, |(k : ℝ)| ≤ (⌊W.𝓛 i ^ 2⌋₊ : ℝ) * W.T i ^ ε₁ B → ∃ q, kf q = k)
    (P : ℤ → ℤ → W.K → ℂ) (l : ℤ → ℝ) (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1) (hl1 : ∃ t ∈ DyadicIntegerInterval W i, l t = 1) {C'' U₂ U₃ U₁ : ℝ}
    (b : Fin M₀ → ℝ)
    (hb : ∀ q, b q = W.T i ^ (-C'') * (⨆ z, Real.sqrt (∑ t ∈ DyadicIntegerInterval W i, ‖(l t : ℂ) * CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) (gp W i t (kf q)) z‖ ^ 2)) +
      1 / W.X i)
    (m2 : MassWeightedMean W i (fun z => ∑ t ∈ DyadicIntegerInterval W i, ∑ t' ∈ DyadicIntegerInterval W i, ‖P t t' z.2‖ ^ 2) ≤ U₂)
    (m3 : ∀ q, MassWeightedMean W i (fun z => ∑ t ∈ DyadicIntegerInterval W i, ∑ t' ∈ DyadicIntegerInterval W i, ‖∑ s ∈ DyadicIntegerInterval W i,
      P t s z.2 * CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) (gp W i s (kf q)) z * P s t' z.2‖ ^ 2) ≤ U₃)
    (m4 : ∀ q, 0 < b q ∧ MassWeightedMean W i (fun z => ∑ t ∈ DyadicIntegerInterval W i,
      ‖dv (DyadicIntegerInterval W i) P l (fun t => CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) (gp W i t (kf q))) t z‖ ^ 2) ≤ 2 * b q ^ 2)
    (m1 : ∀ q t, MassWeightedMean W i (S₁ W c i vdm ψ η j e₂ e₄ m (kf q) t) ≤ U₁)
    (htot : U₂ / W.T i ^ (6 * ε₁ B) + (M₀ : ℝ) * (U₃ / W.T i ^ (-1 / 5 : ℝ) + 2 / W.T i ^ 2 + ((DyadicIntegerInterval W i).card : ℝ) * U₁) < W.TotalGoodMass i) :
    ∃ τ ∈ W.good i, ∃ l P, Nice W c i vdm ψ η j e₂ e₄ C'' (W.ev i τ) l P := by
  have hT0 : 0 < W.T i := by linarith
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : W.Pt i → ℝ, S₂ = fun z =>
      (∑ t ∈ DyadicIntegerInterval W i, ∑ t' ∈ DyadicIntegerInterval W i, ‖P t t' z.2‖ ^ 2) / W.T i ^ (6 * ε₁ B) := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A : Fin M₀ → W.Pt i → ℝ, A = fun q z => (∑ t ∈ DyadicIntegerInterval W i, ∑ t' ∈ DyadicIntegerInterval W i, ‖∑ s ∈ DyadicIntegerInterval W i,
      P t s z.2 * CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) (gp W i s (kf q)) z * P s t' z.2‖ ^ 2) / W.T i ^ (-1 / 5 : ℝ) := ⟨_, rfl⟩
  obtain ⟨A₄, hA₄⟩ : ∃ A : Fin M₀ → W.Pt i → ℝ, A = fun q z => (∑ t ∈ DyadicIntegerInterval W i,
      ‖dv (DyadicIntegerInterval W i) P l (fun t => CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) (gp W i t (kf q))) t z‖ ^ 2) / (W.T i * b q) ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin M₀ → W.Pt i → ℝ, G = fun q z =>
      A₃ q z + A₄ q z + ∑ t ∈ DyadicIntegerInterval W i, S₁ W c i vdm ψ η j e₂ e₄ m (kf q) t z := ⟨_, rfl⟩
  have h1 := S₁_nonneg W c i vdm ψ η j e₂ e₄ m hT0
  have h2 : ∀ z, 0 ≤ S₂ z := fun z => by rw [hS₂]; positivity
  have h3 : ∀ q z, 0 ≤ A₃ q z := fun q z => by rw [hA₃]; positivity
  have h4 : ∀ q z, 0 ≤ A₄ q z := fun q z => by rw [hA₄]; positivity
  have hG0 : ∀ q z, 0 ≤ G q z := fun q z => by
    rw [hG]
    exact add_nonneg (add_nonneg (h3 q z) (h4 q z)) (Finset.sum_nonneg fun t _ => h1 (kf q) t z)
  have hmass : MassWeightedMean W i (fun z => S₂ z + ∑ q, G q z) < W.TotalGoodMass i := by
    refine lt_of_le_of_lt ?_ htot
    rw [Er_add_eq_add, Er_finset_sum]
    refine add_le_add ?_ ?_
    · rw [hS₂, Er_div_const]; exact div_le_div_of_nonneg_right m2 (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]))
    rw [hG, hA₃, hA₄]
    simp only []
    rw [Er_add_eq_add, Er_add_eq_add]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [Er_div_const]; exact div_le_div_of_nonneg_right (m3 q) (Real.rpow_nonneg hT0.le _)
    · rw [Er_div_const]
      refine (div_le_div_of_nonneg_right (m4 q).2 (sq_nonneg _)).trans (le_of_eq ?_)
      have := (m4 q).1.ne'
      field_simp
    · rw [Er_finset_sum]; exact (Finset.sum_le_card_nsmul _ _ _ fun t _ => m1 q t).trans (le_of_eq (nsmul_eq_mul _ _))
  obtain ⟨τ, hτ, hΦ⟩ := exists_good hW _ (fun z => add_nonneg (h2 z) (Finset.sum_nonneg fun q _ => hG0 q z)) hmass
  refine ⟨τ, hτ, l, fun t t' => P t t' (W.ev i τ).2, ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, z = W.ev i τ := ⟨_, rfl⟩
  rw [← hz] at hΦ ⊢
  have hsum : 0 ≤ ∑ q, G q z := Finset.sum_nonneg fun q _ => hG0 q z
  refine ⟨hl, hl1, ?_, fun k hk => ?_⟩
  · have h : S₂ z ≤ 1 := by linarith
    rw [hS₂] at h
    exact (div_le_one (Real.rpow_pos_of_pos hT0 _)).1 h
  obtain ⟨q, rfl⟩ := hkf k hk
  have hGq : G q z ≤ 1 := le_trans (Finset.single_le_sum (fun q _ => hG0 q z) (Finset.mem_univ q)) (by linarith [h2 z])
  rw [hG] at hGq
  have hS₁0 : 0 ≤ ∑ t ∈ DyadicIntegerInterval W i, S₁ W c i vdm ψ η j e₂ e₄ m (kf q) t z := Finset.sum_nonneg fun t _ => h1 (kf q) t z
  have g3 := h3 q z
  have g4 := h4 q z
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have hs : S₁ W c i vdm ψ η j e₂ e₄ m (kf q) t z ≤ 1 :=
      le_trans (Finset.single_le_sum (fun t _ => h1 (kf q) t z) ht) (by linarith)
    rw [S₁] at hs
    have hsum : 0 ≤ ∑ x ∈ Finset.range (3 * aa B + 6),
        ((‖act W i (ηP W i x) (V0 W c i e₂) (gp W i t (kf q)) z‖ / W.T i ^ ε₁ B) ^ (2 * m) +
        (‖act W i (ηP W i x) (V0i W c i e₂) (gp W i t (kf q)) z‖ / W.T i ^ ε₁ B) ^ (2 * m)) := by positivity
    have u3 : 0 ≤ (‖CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) (gp W i t (kf q)) z‖ / W.T i ^ (-9 * ε₁ B)) ^ (2 * m) := by positivity
    have u4 : 0 ≤ (‖CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) (gp W i t (kf q)) z‖ / W.T i) ^ (2 * m) := by positivity
    refine ⟨fun x hx => ?_, le_of_pow_le_one (norm_nonneg _) (Real.rpow_pos_of_pos hT0 _) hm (by linarith),
      le_of_pow_le_one (norm_nonneg _) hT0 hm (by linarith)⟩
    have hx' := Finset.single_le_sum (s := Finset.range (3 * aa B + 6)) (f := fun x : ℕ =>
      (‖act W i (ηP W i x) (V0 W c i e₂) (gp W i t (kf q)) z‖ / W.T i ^ ε₁ B) ^ (2 * m) +
      (‖act W i (ηP W i x) (V0i W c i e₂) (gp W i t (kf q)) z‖ / W.T i ^ ε₁ B) ^ (2 * m))
      (fun x _ => by positivity) (Finset.mem_range.2 (by omega : x < 3 * aa B + 6))
    have u1 : 0 ≤ (‖act W i (ηP W i x) (V0 W c i e₂) (gp W i t (kf q)) z‖ / W.T i ^ ε₁ B) ^ (2 * m) := by positivity
    have u2 : 0 ≤ (‖act W i (ηP W i x) (V0i W c i e₂) (gp W i t (kf q)) z‖ / W.T i ^ ε₁ B) ^ (2 * m) := by positivity
    exact ⟨le_of_pow_le_one (norm_nonneg _) (Real.rpow_pos_of_pos hT0 _) hm (by linarith),
      le_of_pow_le_one (norm_nonneg _) (Real.rpow_pos_of_pos hT0 _) hm (by linarith)⟩
  · have h : A₃ q z ≤ 1 := by linarith
    rw [hA₃] at h
    exact (div_le_one (Real.rpow_pos_of_pos hT0 _)).1 h
  · have hb0 := (m4 q).1
    have h : A₄ q z ≤ 1 := by linarith
    rw [hA₄] at h
    have h' := (Real.sqrt_le_left (mul_pos hT0 hb0).le).2 ((div_le_one (pow_pos (mul_pos hT0 hb0) 2)).1 h)
    refine le_trans h' ?_
    rw [hb q, mul_add, ← mul_assoc, show 1 - C'' = 1 + -C'' by ring, Real.rpow_add hT0, Real.rpow_one, mul_one_div]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hX.le)
    exact le_self_pow₀ hT (by norm_num)

end ArtinGaloisProofs.A6Pick
