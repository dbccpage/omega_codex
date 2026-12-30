import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.BlockInverse

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeSeriesInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {F : Type} [NormedField F] [IsUltrametricDist F] {m : ℕ}

theorem one_le (a b : Fin m) : ‖(1 : Matrix (Fin m) (Fin m) F) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem sub1 {P : Matrix (Fin m) (Fin m) F} (h : ∀ a b, ‖P a b‖ ≤ 1) (a b : Fin m) : ‖(P - 1) a b‖ ≤ 1 := by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b) (by rw [norm_neg]; exact one_le a b))

theorem norm_entry_le_one_of_sub_one {P : Matrix (Fin m) (Fin m) F} (h : ∀ a b, ‖(P - 1) a b‖ ≤ 1) (a b : Fin m) : ‖P a b‖ ≤ 1 := by
  have : P a b = (P - 1) a b + (1 : Matrix (Fin m) (Fin m) F) a b := by rw [Matrix.sub_apply, sub_add_cancel]
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b) (one_le a b))

theorem sum_bd {δ : ℝ} (h0 : 0 ≤ δ) (f g : Fin m → F) (hf : ∀ l, ‖f l‖ ≤ δ) (hg : ∀ l, ‖g l‖ ≤ 1) :
    ‖∑ l, f l * g l‖ ≤ δ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l _ => by
    rw [norm_mul]
    calc ‖f l‖ * ‖g l‖ ≤ δ * 1 := mul_le_mul (hf l) (hg l) (norm_nonneg _) h0
      _ = δ := mul_one δ

theorem conj_bd (N : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (y : GL (Fin m) F) (δ : ℝ)
    (h11 : ∀ i j : Fin m, N i.castSucc j.castSucc = (1 : Matrix (Fin m) (Fin m) F) i j)
    (HA : (∀ l : Fin m, N l.castSucc (Fin.last m) = 0) ∨ ∀ i l, ‖(y⁻¹).val i l‖ ≤ 1)
    (HB : (∀ r : Fin m, N (Fin.last m) r.castSucc = 0) ∨ ∀ r j, ‖y.val r j‖ ≤ 1)
    (hb : ∀ a b, ‖(N - 1) a b‖ ≤ δ) (a b : Fin (m + 1)) :
    ‖((U y⁻¹).val * N * (U y).val - 1) a b‖ ≤ δ := by
  have h0 : 0 ≤ δ := (norm_nonneg _).trans (hb (Fin.last m) (Fin.last m))
  rw [Matrix.sub_apply]
  refine Fin.lastCases ?_ (fun i => ?_) a
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [conj_blockEmbed_last_last]
      have := hb (Fin.last m) (Fin.last m)
      rwa [Matrix.sub_apply] at this
    · rw [conj_lc, one_lc, sub_zero]
      rcases HB with h | h
      · simp [h, h0]
      · refine sum_bd h0 _ _ (fun r => ?_) (fun r => h r j)
        have := hb (Fin.last m) r.castSucc
        rwa [Matrix.sub_apply, one_lc, sub_zero] at this
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [conj_cl, one_cl, sub_zero]
      rcases HA with h | h
      · simp [h, h0]
      · simp only [mul_comm ((y⁻¹).val i _)]
        refine sum_bd h0 _ _ (fun r => ?_) (fun r => h i r)
        have := hb r.castSucc (Fin.last m)
        rwa [Matrix.sub_apply, one_cl, sub_zero] at this
    · rw [conj_cc _ _ h11, one_cc, sub_self, norm_zero]; exact h0

theorem core (K : GL (Fin (m + 1)) F) (a : GL (Fin m) F) (ha : a.val = sb K.val) (ha' : (a⁻¹).val = sb K.inv) (ε : ℝ)
    (h1 : ∀ i j, ‖K.val i j‖ ≤ 1) (h2 : ∀ i j, ‖K.inv i j‖ ≤ 1) (h3 : ∀ i j, ‖(K.val - 1) i j‖ ≤ ε) (y : GL (Fin m) F)
    (HA : ((∀ l : Fin m, K.val l.castSucc (Fin.last m) = 0) ∧ ∀ l : Fin m, K.inv l.castSucc (Fin.last m) = 0) ∨
      ∀ i l, ‖(y⁻¹).val i l‖ ≤ 1)
    (HB : ((∀ l : Fin m, K.val (Fin.last m) l.castSucc = 0) ∧ ∀ l : Fin m, K.inv (Fin.last m) l.castSucc = 0) ∨
      ∀ i l, ‖y.val i l‖ ≤ 1) :
    (∀ i j, ‖((U y)⁻¹ * (K * (U a)⁻¹) * U y).val i j‖ ≤ 1 ∧ ‖((U y)⁻¹ * (K * (U a)⁻¹) * U y).inv i j‖ ≤ 1) ∧
      ∀ i j, ‖(((U y)⁻¹ * (K * (U a)⁻¹) * U y).val - 1) i j‖ ≤ ε := by
  have ea : ∀ i j, a.val i j = K.val i.castSucc j.castSucc := fun i j => by rw [ha]; rfl
  have ea' : ∀ i j, (a⁻¹).val i j = K.inv i.castSucc j.castSucc := fun i j => by rw [ha']; rfl
  have eW : ((U y)⁻¹ * (K * (U a)⁻¹) * U y).val = (U y⁻¹).val * (K.val * (U a⁻¹).val) * (U y).val := by
    rw [← map_inv, ← map_inv]; rfl
  have eW' : ((U y)⁻¹ * (K * (U a)⁻¹) * U y).inv = (U y⁻¹).val * ((U a).val * K.inv) * (U y).val := by
    have : ((U y)⁻¹ * (K * (U a)⁻¹) * U y)⁻¹ = (U y)⁻¹ * (U a * K⁻¹) * U y := by group
    rw [Units.inv_eq_val_inv, this, ← map_inv]; rfl
  have n11 : ∀ i j : Fin m, (K.val * (U a⁻¹).val) i.castSucc j.castSucc = (1 : Matrix (Fin m) (Fin m) F) i j := fun i j => by
    have : (a.val * (a⁻¹).val) i j = (1 : Matrix (Fin m) (Fin m) F) i j := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    rw [mul_blockEmbed_castSucc, ← this, Matrix.mul_apply]
    simp only [ea]
  have n11' : ∀ i j : Fin m, ((U a).val * K.inv) i.castSucc j.castSucc = (1 : Matrix (Fin m) (Fin m) F) i j := fun i j => by
    have : (a.val * (a⁻¹).val) i j = (1 : Matrix (Fin m) (Fin m) F) i j := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    rw [blockEmbed_mul_apply_castSucc, ← this, Matrix.mul_apply]
    simp only [ea']
  have nb : ∀ δ : ℝ, (∀ i j, ‖(K.val - 1) i j‖ ≤ δ) → ∀ i j, ‖(K.val * (U a⁻¹).val - 1) i j‖ ≤ δ := by
    intro δ hb i j
    have h0 : 0 ≤ δ := (norm_nonneg _).trans (hb (Fin.last m) (Fin.last m))
    rw [Matrix.sub_apply]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [mul_blockEmbed_last]; have := hb i (Fin.last m); rwa [Matrix.sub_apply] at this
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [mul_blockEmbed_castSucc, one_lc, sub_zero]
        refine sum_bd h0 _ _ (fun r => ?_) (fun r => by rw [ea']; exact h2 _ _)
        have := hb (Fin.last m) r.castSucc
        rwa [Matrix.sub_apply, one_lc, sub_zero] at this
      · rw [n11, one_cc, sub_self, norm_zero]; exact h0
  have nb' : ∀ i j, ‖((U a).val * K.inv) i j‖ ≤ 1 := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [blockEmbed_mul_apply_last]; exact h2 _ _
    · rw [blockEmbed_mul_apply_castSucc]
      exact sum_bd zero_le_one _ _ (fun r => by rw [ea]; exact h1 _ _) (fun r => h2 _ _)
  have A1 : (∀ l : Fin m, (K.val * (U a⁻¹).val) l.castSucc (Fin.last m) = 0) ∨ ∀ i l, ‖(y⁻¹).val i l‖ ≤ 1 :=
    HA.imp (fun h l => by rw [mul_blockEmbed_last]; exact h.1 l) id
  have A2 : (∀ l : Fin m, ((U a).val * K.inv) l.castSucc (Fin.last m) = 0) ∨ ∀ i l, ‖(y⁻¹).val i l‖ ≤ 1 :=
    HA.imp (fun h l => by rw [blockEmbed_mul_apply_castSucc]; simp [h.2]) id
  have B1 : (∀ l : Fin m, (K.val * (U a⁻¹).val) (Fin.last m) l.castSucc = 0) ∨ ∀ i l, ‖y.val i l‖ ≤ 1 :=
    HB.imp (fun h l => by rw [mul_blockEmbed_castSucc]; simp [h.1]) id
  have B2 : (∀ l : Fin m, ((U a).val * K.inv) (Fin.last m) l.castSucc = 0) ∨ ∀ i l, ‖y.val i l‖ ≤ 1 :=
    HB.imp (fun h l => by rw [blockEmbed_mul_apply_last]; exact h.2 l) id
  rw [eW, eW']
  exact ⟨fun i j => ⟨norm_entry_le_one_of_sub_one (conj_bd _ y 1 n11 A1 B1 (nb 1 (sub1 h1))) i j,
    norm_entry_le_one_of_sub_one (conj_bd _ y 1 n11' A2 B2 (sub1 nb')) i j⟩, conj_bd _ y ε n11 A1 B1 (nb ε h3)⟩

end GeneralLinearForms.Proofs₂.HeckeSeriesInvariance
