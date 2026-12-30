import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K

namespace Root
theorem ne (i : Fin n) : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
theorem uni_mul {y y' : 𝔾} (h : Uni y) (h' : Uni y') : Uni (y * y') := fun a b hab => by
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single a, h a a le_rfl, h' a b hab, if_pos rfl, one_mul]
  · intro c _ hc
    rcases lt_or_gt_of_ne hc with h1 | h1
    · rw [h a c h1.le, if_neg hc.symm, zero_mul]
    · rw [h' c b (hab.trans h1.le), if_neg (hab.trans_lt h1).ne', mul_zero]
  · simp
theorem uni_one : Uni (1 : 𝔾) := fun a b _ => by simp [one_apply]
theorem diagonalUnit_const_one : dg (fun _ => 1) = (1 : 𝔾) := by ext; simp [dg]
theorem unipotent_gl_transvection {p q : Fin (n + 1)} (h : p < q) (t : K) : Uni (gl n (transvection p q t)) := fun a b hab => by
  rw [val_gl_transvection h.ne, transvection, Matrix.add_apply, one_apply, single_apply_of_ne, add_zero]
  rintro ⟨rfl, rfl⟩; exact absurd h (not_lt.2 hab)
theorem gl_M {p q : Fin (n + 1)} (h : p ≠ q) (σ : Equiv.Perm (Fin (n + 1))) (t : K) :
    gl n (transvection p q t * σ.permMatrix K) = gl n (transvection p q t) * gl n (σ.permMatrix K) :=
  gl_eq (by rw [Units.val_mul, val_gl_transvection h, gl_perm])
theorem uni_conj (i : Fin n) {y : 𝔾} (h : Uni y) (h0 : y.val i.castSucc i.succ = 0) :
    Uni (gl n ((Equiv.swap i.castSucc i.succ).permMatrix K) * y * gl n ((Equiv.swap i.castSucc i.succ).permMatrix K)) := fun a b hab => by
  simp only [Units.val_mul, gl_perm, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, id, Equiv.symm_swap]
  by_cases h1 : a = i.succ ∧ b = i.castSucc
  · rw [h1.1, h1.2, Equiv.swap_apply_left, Equiv.swap_apply_right, h0, if_neg (ne i).symm]
  · rw [h, if_congr (Equiv.injective _).eq_iff rfl rfl]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at * <;> omega
theorem ss (p q : Fin (n + 1)) : gl n ((Equiv.swap p q).permMatrix K) * gl n ((Equiv.swap p q).permMatrix K) = 1 :=
  Units.ext (by rw [Units.val_mul, gl_perm]; exact swap_mul_self p q)
theorem shift (i : Fin n) {y : 𝔾} (h : Uni y) (t : K) : ∃ y', Uni y' ∧
    y * gl n (transvection i.castSucc i.succ t * (Equiv.swap i.castSucc i.succ).permMatrix K) =
      gl n (transvection i.castSucc i.succ (t + y.val i.castSucc i.succ) * (Equiv.swap i.castSucc i.succ).permMatrix K) * y' := by
  have hl := i.castSucc_lt_succ
  refine ⟨_, uni_conj i (uni_mul (unipotent_gl_transvection hl (-(t + y.val i.castSucc i.succ))) (uni_mul h (unipotent_gl_transvection hl t))) ?_, ?_⟩
  · simp only [Units.val_mul, val_gl_transvection (ne i), transvection_mul_apply_same, mul_transvection_apply_same, h _ _ le_rfl, h _ _ hl.le,
      if_neg (ne i).symm, if_true]
    ring
  · have h1 : ∀ u : K, gl n (transvection i.castSucc i.succ u) * gl n (transvection i.castSucc i.succ (-u)) = 1 := fun u => by
      rw [← gl_transvection_add (ne i), add_neg_cancel]; exact gl_eq (by simp)
    simp only [gl_M (ne i), ← mul_assoc]
    rw [mul_assoc _ _ (gl n (Equiv.Perm.permMatrix K _)), mul_assoc _ _ (gl n (Equiv.Perm.permMatrix K _)), mul_assoc _ _ (gl n (Equiv.Perm.permMatrix K _)), ss, mul_one, h1, one_mul]
theorem diag {p q : Fin (n + 1)} (h : p ≠ q) (t : Fin (n + 1) → Kˣ) (u : K) :
    dg t * gl n (transvection q p u) = gl n (transvection q p ((t q).val * ((t p).val)⁻¹ * u)) * dg t := by
  ext a b
  simp only [Units.val_mul, val_gl_transvection h.symm, dg, diagonal_mul, mul_diagonal]
  simp only [transvection, Matrix.add_apply, one_apply, single_apply]
  split_ifs with h1 h2 h2
  · exact absurd (h2.2.trans (h2.1.trans h1).symm) h
  · simp [h1]
  · rw [← h2.1, ← h2.2]; field_simp; simp
  · simp
theorem cell {p q : Fin (n + 1)} (h : p ≠ q) (t : Kˣ) : gl n (transvection p q t.val * (Equiv.swap p q).permMatrix K) =
    gl n (transvection q p t.val⁻¹) * gl n (transvection p q (-t.val)) * dg fun j => if j = p then t else if j = q then -t⁻¹ else 1 := gl_eq (by
  ext a b
  simp only [Units.val_mul, val_gl_transvection h, val_gl_transvection h.symm, dg, mul_diagonal, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, id, Equiv.symm_swap]
  have h' := h.symm
  by_cases hq : b = q
  · subst hq
    rw [mul_transvection_apply_same]
    by_cases h1 : a = p
    · subst h1; simp [transvection, one_apply, single_apply, h, h']
    · by_cases h2 : a = b
      · subst h2; simp [transvection, one_apply, single_apply, h, h']
      · simp [transvection, one_apply, single_apply, h, h', h1, h2, Ne.symm h1, Ne.symm h2]
  · rw [mul_transvection_apply_of_ne _ _ _ _ hq]
    by_cases hp : b = p
    · subst hp
      by_cases h1 : a = q
      · subst h1; simp [transvection, one_apply, single_apply, h, h']
      · by_cases h2 : a = b
        · subst h2; simp [transvection, one_apply, single_apply, h, h']
        · simp [transvection, one_apply, single_apply, h, h', h1, h2, Ne.symm h1, Ne.symm h2]
    · simp [transvection, Equiv.swap_apply_of_ne_of_ne hp hq, hp, hq, Ne.symm hp, Ne.symm hq])
theorem inv (L : LF τ d Kp) (h : St_line τ d) (s : ℝ) {φ : K → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t, φ t * md d t ^ (s - 1) ∂τ = ∫⁻ t, md d t ^ (-1 - s) * φ t⁻¹ ∂τ := by
  have hm : Measurable fun t : K => φ t * md d t ^ s := hφ.mul (measurable_modulus₂.pow_const _)
  calc _ = ∫⁻ t, φ t * md d t ^ s ∂dm τ d := by
        rw [lintegral_mulHaar hm]
        refine lintegral_congr_ae ((ae_ne L 0).mono fun t ht => ?_)
        simp only []
        rw [ENNReal.rpow_sub _ _ (md_ne_zero_of_ne_zero ht) (md_apply_ne_top t), ENNReal.rpow_one, div_eq_mul_inv]; ring
    _ = ∫⁻ t, φ t⁻¹ * md d t⁻¹ ^ s ∂dm τ d := by rw [← lintegral_map hm measurable_inv, h.2.1]
    _ = _ := by
        rw [lintegral_mulHaar (f := fun t => φ t⁻¹ * md d t⁻¹ ^ s) (hm.comp measurable_inv)]
        refine lintegral_congr_ae ((ae_ne L 0).mono fun t ht => ?_)
        simp only []
        rw [ENNReal.rpow_sub _ _ (md_ne_zero_of_ne_zero ht) (md_apply_ne_top t), ENNReal.rpow_neg_one, div_eq_mul_inv, modulus_inv ht, ENNReal.inv_rpow]; ring
theorem formula (L : LF τ d Kp) (h : St_line τ d) (i : Fin n) {e : Fin (n + 1) → ℝ} {f : 𝔾 → ℝ≥0∞} (hf : IsBorelEquivariant d n e f) (g : 𝔾) :
    R τ d n i (e i.castSucc - e i.succ) f g =
      ∫⁻ t, f (g * gl n (transvection i.castSucc i.succ t * (Equiv.swap i.castSucc i.succ).permMatrix K)) ∂τ := by
  rw [R, inv L h _ (φ := fun t => f (g * gl n (transvection i.succ i.castSucc t))) (hf.1.comp ((measurable_gl_transvection _ _).const_mul g))]
  refine lintegral_congr_ae ((ae_ne L 0).mono fun t ht => ?_)
  have := cell (ne i) (Units.mk0 t ht)
  simp only [Units.val_mk0] at this
  simp only []
  rw [this, ← mul_assoc, ← mul_assoc, hf.2 _ _ _ (unipotent_gl_transvection i.castSucc_lt_succ _), Finset.prod_eq_mul_of_mem i.castSucc i.succ (by simp) (by simp) (ne i)]
  · congr 1
    rw [if_pos rfl, if_neg (ne i).symm, if_pos rfl, Units.val_neg, modulus_neg, Units.val_inv_eq_inv_val, Units.val_mk0, modulus_inv ht, ENNReal.inv_rpow,
      ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ (md_ne_zero_of_ne_zero ht) (md_apply_ne_top t)]
    congr 1
    simp only [rho, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  · intro c _ hc
    rw [if_neg hc.1, if_neg hc.2, Units.val_one, modulus_one₂, ENNReal.one_rpow]
theorem prod_swap {p q : Fin (n + 1)} (h : p ≠ q) (e : Fin (n + 1) → ℝ) (t : Fin (n + 1) → Kˣ) :
    ∏ j, md d (t j).val ^ (-rho n j - (e ∘ Equiv.swap p q) j) =
      (∏ j, md d (t j).val ^ (-rho n j - e j)) * md d ((t q).val * ((t p).val)⁻¹) ^ (-(e p - e q)) := by
  have : ∀ j, md d (t j).val ^ (-rho n j - (e ∘ Equiv.swap p q) j) = md d (t j).val ^ (-rho n j - e j) * md d (t j).val ^ (e j - e (Equiv.swap p q j)) := fun j => by
    rw [← ENNReal.rpow_add _ _ (md_ne_zero_of_ne_zero (t j).ne_zero) (md_apply_ne_top _)]; congr 1; simp only [Function.comp]; ring
  simp only [this, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_mul_of_mem p q (by simp) (by simp) h, modulus_mul₃, ENNReal.mul_rpow_of_ne_top (md_apply_ne_top _) (md_apply_ne_top _), modulus_inv (t p).ne_zero,
    ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_comm]
  · simp
  · intro c _ hc
    rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2, sub_self, ENNReal.rpow_zero]
theorem scale (L : LF τ d Kp) (s : ℝ) {φ : K → ℝ≥0∞} (hφ : Measurable φ) {a : K} (ha : a ≠ 0) :
    ∫⁻ u, φ (a * u) * md d u ^ (s - 1) ∂τ = md d a ^ (-s) * ∫⁻ u, φ u * md d u ^ (s - 1) ∂τ := by
  have hm : Measurable fun t : K => φ t * md d t ^ (s - 1) := hφ.mul (measurable_modulus₂.pow_const _)
  have h0 := md_ne_zero_of_ne_zero (d := d) ha
  have h1 := md_apply_ne_top (d := d) a
  have : -s = (1 - s) + -1 := by ring
  rw [this, ENNReal.rpow_add _ _ h0 h1, ENNReal.rpow_neg_one, mul_assoc, ← lint_scal L ha hm,
    ← lintegral_const_mul _ (f := fun t => φ (a * t) * md d (a * t) ^ (s - 1)) (hm.comp (measurable_const_mul a))]
  refine lintegral_congr fun u => ?_
  rw [modulus_mul₃, ENNReal.mul_rpow_of_ne_top h1 (md_apply_ne_top _), mul_left_comm, ← mul_assoc (md d a ^ _), ← ENNReal.rpow_add _ _ h0 h1]
  simp
end Root

open Root in
theorem root (L : LF τ d Kp) (h : St_line τ d) : St_root τ d n := by
  intro i e f hf
  refine ⟨⟨R_meas L _ _ hf.1, fun g y t hy => ?_⟩, formula L h i hf⟩
  have := L.haar
  have hy' : ∀ g y, Uni y → f (g * y) = f g := fun g y hy => by simpa [diagonalUnit_const_one, modulus_one₂] using hf.2 g y (fun _ => 1) hy
  have ha : ∀ g, f (g * dg t) = (∏ j, md d (t j).val ^ (-rho n j - e j)) * f g := fun g => by simpa using hf.2 g 1 t uni_one
  have h1 : R τ d n i (e i.castSucc - e i.succ) f (g * y) = R τ d n i (e i.castSucc - e i.succ) f g := by
    rw [formula L h i hf, formula L h i hf, ← lintegral_add_right_eq_self
      (fun t => f (g * gl n (transvection i.castSucc i.succ t * (Equiv.swap i.castSucc i.succ).permMatrix K))) (y.val i.castSucc i.succ)]
    refine lintegral_congr fun u => ?_
    obtain ⟨y', h2, h3⟩ := shift i hy u
    rw [mul_assoc, h3, ← mul_assoc, hy' _ _ h2]
  have hφ : Measurable fun u => f (g * y * gl n (transvection i.succ i.castSucc u)) := hf.1.comp ((measurable_gl_transvection _ _).const_mul _)
  have hne : (t i.succ).val * ((t i.castSucc).val)⁻¹ ≠ 0 := by simp
  rw [← h1, prod_swap (ne i), mul_assoc (Finset.prod _ _), R, R, ← scale L _ hφ hne, ← lintegral_const_mul _ (f := fun u =>
    f (g * y * gl n (transvection i.succ i.castSucc ((t i.succ).val * ((t i.castSucc).val)⁻¹ * u))) * md d u ^ (e i.castSucc - e i.succ - 1))
    ((hφ.comp (measurable_const_mul _)).mul (measurable_modulus₂.pow_const _))]
  refine lintegral_congr fun u => ?_
  rw [mul_assoc (g * y), Root.diag (ne i), ← mul_assoc (g * y), ha, mul_assoc]
end GeneralLinearForms.KunzeStein
