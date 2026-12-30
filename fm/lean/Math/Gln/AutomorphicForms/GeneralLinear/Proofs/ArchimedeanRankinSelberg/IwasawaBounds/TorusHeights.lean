import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Majorants

open Matrix
noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDecompositionBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem one_le_max_norm_inv₂ (u : 𝕜ˣ) : 1 ≤ max ‖u.val‖ ‖u.val‖⁻¹ := by
  rcases le_total 1 ‖u.val‖ with h | h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right ((one_le_inv₀ (norm_pos_iff.2 u.ne_zero)).2 h)

theorem one_le_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h

theorem one_le_height₆ (t : Fin n → 𝕜ˣ) : 1 ≤ hgt t := one_le_prod _ _ fun i _ => one_le_max_norm_inv₂ _

theorem max_norm_inv_norm_le_hgt (t : Fin n → 𝕜ˣ) (j : Fin n) : max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ hgt t := by
  unfold hgt
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_max_norm_inv₂ _)) (one_le_prod _ _ fun i _ => one_le_max_norm_inv₂ _)

theorem torusDiag_mul (a b : Fin n → 𝕜ˣ) : dg a * dg b = dg (a * b) := by
  apply Units.ext; simp [dg, diagonal_mul_diagonal]
theorem diagonalUnit_inv₇ (a : Fin n → 𝕜ˣ) : (dg a)⁻¹ = dg a⁻¹ := Units.ext rfl
theorem torusDiag_mul_val_apply (s : Fin n → 𝕜ˣ) (g : GL (Fin n) 𝕜) (a b : Fin n) : (dg s * g).val a b = (s a).val * g.val a b := by
  rw [Units.val_mul]; exact Matrix.diagonal_mul _ _ _ _
theorem mul_dg_apply (s : Fin n → 𝕜ˣ) (g : GL (Fin n) 𝕜) (a b : Fin n) : (g * dg s).val a b = g.val a b * (s b).val := by
  rw [Units.val_mul]; exact Matrix.mul_diagonal _ _ _ _

theorem chain (τ : Fin n → ℝ) (ρ : ℝ) (hρ : 1 ≤ ρ) (st : ∀ i j : Fin n, i.val + 1 = j.val → τ i ≤ ρ * τ j)
    (h0 : ∀ z : Fin n, z.val = 0 → τ z = 1) : ∀ (k : ℕ) (hk : k < n), 1 ≤ ρ ^ k * τ ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero => intro hk; rw [h0 ⟨0, hk⟩ rfl]; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := st ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
    calc 1 ≤ ρ ^ k * τ ⟨k, by omega⟩ := h1
      _ ≤ ρ ^ k * (ρ * τ ⟨k + 1, hk⟩) := by gcongr
      _ = _ := by ring

theorem split0 (f : Fin n → ℝ) (z : Fin n) (hz : z.val = 0) :
    ∏ l ∈ Finset.univ.filter (fun l : Fin n => 0 ≤ l.val), f l = f z * ∏ l ∈ Finset.univ.filter (fun l : Fin n => 1 ≤ l.val), f l := by
  have : Finset.univ.filter (fun l : Fin n => 0 ≤ l.val) = insert z (Finset.univ.filter (fun l : Fin n => 1 ≤ l.val)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, Finset.prod_insert (by simp [hz])]

structure TorusHeightSetup (m : ℕ) (X y o : GL (Fin n) 𝕜) (x τ : Fin n → 𝕜ˣ) (ρ : ℝ) : Prop where
  hm : 0 < m
  uy : Uni y
  uo : IsUnitaryGL o
  eq : X = y * dg τ * o
  rho : 1 ≤ ρ
  st : ∀ i j : Fin n, i.val + 1 = j.val → ‖(τ i).val‖ ≤ ρ * ‖(τ j).val‖
  dd : ∀ a, X.val a a = (x a).val
  zz : ∀ a b : Fin n, a ≠ b → ¬ (m ≤ a.val ∧ 0 < b.val ∧ b.val < m) → X.val a b = 0
  x1 : ∀ l : Fin n, l.val < m → x l = 1

variable {m : ℕ} {X y o : GL (Fin n) 𝕜} {x τ : Fin n → 𝕜ˣ} {ρ : ℝ}

theorem TorusHeightSetup.low (S : TorusHeightSetup m X y o x τ ρ) (a b : Fin n) (h : a < b) : X.val a b = 0 :=
  S.zz a b h.ne (by have : a.val < b.val := h; omega)

theorem TorusHeightSetup.P1 (hB : ArchimedeanWhittakerIntegrals.BlockLowerTriangularMinors) (S : TorusHeightSetup m X y o x τ ρ) :
    ∏ l ∈ Finset.univ.filter (fun l : Fin n => 1 ≤ l.val), ‖(τ l).val‖ = ∏ l ∈ Finset.univ.filter (fun l : Fin n => 1 ≤ l.val), ‖(x l).val‖ := by
  have := hB 𝕜 n X y o τ S.uy S.uo S.eq S.low 1 (fun a b ha hb => S.zz a b (by rw [Ne, Fin.ext_iff]; omega) (by omega))
  simpa only [S.dd] using this

theorem TorusHeightSetup.norm_tau_zero_eq_one (hB : ArchimedeanWhittakerIntegrals.BlockLowerTriangularMinors) (S : TorusHeightSetup m X y o x τ ρ) (z : Fin n) (hz : z.val = 0) : ‖(τ z).val‖ = 1 := by
  have h0 := hB 𝕜 n X y o τ S.uy S.uo S.eq S.low 0 (fun a b _ hb => absurd hb (by omega))
  simp only [S.dd] at h0
  rw [split0 _ z hz, split0 _ z hz, S.P1 hB, S.x1 z (by have := S.hm; omega)] at h0
  have hp : 0 < ∏ l ∈ Finset.univ.filter (fun l : Fin n => 1 ≤ l.val), ‖(x l).val‖ :=
    Finset.prod_pos fun l _ => norm_pos_iff.2 (x l).ne_zero
  have := mul_right_cancel₀ hp.ne' h0
  simpa using this

theorem TorusHeightSetup.prod_norm_torus_tail_le (hB : ArchimedeanWhittakerIntegrals.BlockLowerTriangularMinors) (hc : ArchimedeanWhittakerIntegrals.St_cc) (S : TorusHeightSetup m X y o x τ ρ) (j : Fin n) :
    ∏ l ∈ Finset.univ.filter (j ≤ ·), ‖(τ l).val‖ ≤ ρ ^ (n * n) * ∏ l ∈ Finset.univ.filter (fun l : Fin n => 1 ≤ l.val), ‖(x l).val‖ := by
  have hn : 0 < n := by have := j.isLt; omega
  have := hc n (fun l => ‖(τ l).val‖) ρ ⟨0, hn⟩ (fun i => norm_pos_iff.2 (τ i).ne_zero) S.rho S.st (S.norm_tau_zero_eq_one hB _ rfl) j
  rw [← S.P1 hB]
  convert this using 3
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  omega

theorem TorusHeightSetup.inv_le (hB : ArchimedeanWhittakerIntegrals.BlockLowerTriangularMinors) (S : TorusHeightSetup m X y o x τ ρ) (l : Fin n) : ‖(τ l).val‖⁻¹ ≤ ρ ^ l.val := by
  have := chain (fun l => ‖(τ l).val‖) ρ S.rho S.st (S.norm_tau_zero_eq_one hB) l.val l.isLt
  rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (τ l).ne_zero)]
  linarith

end GeneralLinearForms.Proofs₂.IwasawaDecompositionBounds
