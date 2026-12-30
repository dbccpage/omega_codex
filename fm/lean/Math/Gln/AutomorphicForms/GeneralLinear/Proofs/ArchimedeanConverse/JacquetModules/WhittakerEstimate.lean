import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.JacquetModules.Conjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse

namespace GeneralLinearForms.Proofs₂.JacquetWhittakerEstimate
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_mul_entry_le₃ psi_close sup_close unipotent_diagonal_conj₂)
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_inv diagonalGL_map_mul)
open GeneralLinearForms.Proofs₂.SchwartzBruhatMajorant (exUnif)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem core (hb : St_bas) (hp : St_psi) (u : Pl k) (c : k) (W : GL (Fin n) (u.adicCompletion k) → ℂ)
    (hW : ∀ y g, Uni y → W (y * g) = psi (algebraMap k _ c * ev u (sup 0 y)) * W g)
    (t δ T : Fin n → (u.adicCompletion k)ˣ) (y κ : GL (Fin n) (u.adicCompletion k)) (hy : Uni y)
    (hL : ∀ g, W (g * (κ⁻¹ * dg δ * κ⁻¹⁻¹)) = W g)
    (hs : ‖algebraMap k (u.adicCompletion k) c‖ * ‖sup 0 (dg (δ * t) * y * (dg (δ * t))⁻¹) - sup 0 (dg t * y * (dg t)⁻¹)‖ ≤ 1) :
    W (dg t * dg δ * (y * dg T * κ)) = W (dg t * (y * dg T * κ)) := by
  have hPD : dg t * dg δ = dg (δ * t) := by rw [mul_comm δ t, diagonalGL_map_mul]
  have hSD : dg T * dg δ = dg δ * dg T := by rw [← diagonalGL_map_mul, ← diagonalGL_map_mul, mul_comm]
  have E2 : dg t * (y * dg T * κ) = (dg t * y * (dg t)⁻¹) * (dg t * dg T * κ) := by group
  rw [E2, move (dg t) (dg δ) (dg T) y κ hSD, hL, hPD, hW _ _ (unipotent_diagonal_conj₂ _ hy), hW _ _ (unipotent_diagonal_conj₂ _ hy), psi_close hb hp u c _ _ hs]

theorem kc_dg_of_norm_sub_one_le (u : Pl k) (i : ℕ) (x : (u.adicCompletion k)ˣ) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) (hx : ‖x.val - 1‖ ≤ ε₀) :
    IsCongruentOneWithin u ε₀ (dg (fun j : Fin n => if j.val < i then x else 1)) := by
  intro a b
  have h2 : (dg (fun j : Fin n => if j.val < i then x else 1) : GL (Fin n) (u.adicCompletion k)).val =
    diagonal fun j : Fin n => ((if j.val < i then x else 1 : (u.adicCompletion k)ˣ)).val := rfl
  rw [h2, Matrix.sub_apply]
  by_cases hab : a = b
  · subst hab
    rw [diagonal_apply_eq, one_apply_eq]
    by_cases h : a.val < i
    · rw [if_pos h]; exact hx
    · rw [if_neg h]; simpa using h0
  · rw [diagonal_apply_ne _ hab, one_apply_ne hab]; simpa using h0

theorem est (hb : AdeleComponentProperties k) (u : Pl k) (i : ℕ) (x : (u.adicCompletion k)ˣ) (hx : ‖x.val - 1‖ < 1) (t : Fin n → (u.adicCompletion k)ˣ)
    (y : GL (Fin n) (u.adicCompletion k)) {c' B : ℝ} (hc0 : 0 ≤ c') (hB0 : 0 ≤ B) (hY : ∀ a b, ‖y.val a b‖ ≤ B * B)
    (ht : ∀ a b : Fin n, a.val + 1 = i → b.val = i → ‖(t a).val‖ ≤ 1 / (c' * (B * B) + 1) * ‖(t b).val‖) :
    c' * ‖sup 0 (dg ((fun j : Fin n => if j.val < i then x else 1) * t) * y * (dg ((fun j : Fin n => if j.val < i then x else 1) * t))⁻¹)
      - sup 0 (dg t * y * (dg t)⁻¹)‖ ≤ 1 := by
  have hD : 0 < c' * (B * B) + 1 := by positivity
  have hs := sup_close hb u t y i x (nx hb u _ hx) (ε := 1 / (c' * (B * B) + 1) * (B * B)) (by positivity) (by
    intro a b ha hbi
    rw [norm_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
    have hp : 0 < ‖(t b).val‖ := norm_pos_iff.2 (t b).ne_zero
    calc ‖(t a).val‖ * ‖y.val a b‖ * ‖(t b).val‖⁻¹ ≤ (1 / (c' * (B * B) + 1) * ‖(t b).val‖) * (B * B) * ‖(t b).val‖⁻¹ := by
          gcongr
          · exact ht a b ha hbi
          · exact hY a b
      _ = 1 / (c' * (B * B) + 1) * (B * B) := by field_simp)
  calc c' * _ ≤ c' * (1 / (c' * (B * B) + 1) * (B * B)) := mul_le_mul_of_nonneg_left hs hc0
    _ = c' * (B * B) / (c' * (B * B) + 1) := by ring
    _ ≤ 1 := by rw [div_le_one hD]; linarith

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.St_f1 → WhittakerDiagonalLocalInvariance := by
  intro hb hp hi hf k _ _ u n c ε₀ C h0 h1 hC
  obtain ⟨B, hB0, hB⟩ := bdd u C hC
  obtain ⟨ϖ, hϖ⟩ := exUnif u
  obtain ⟨J, hJ, -, hJK, hJn, -⟩ := (hf k u n).2.2 ε₀ h0 h1
  have hc0 : 0 ≤ ‖algebraMap k (u.adicCompletion k) c‖ := norm_nonneg _
  refine ⟨1 / (‖algebraMap k (u.adicCompletion k) c‖ * (B * B) + 1), by positivity, ?_⟩
  intro W i hW hL hi0 hin t x ht hx g hg
  obtain ⟨l, ⟨y, κ, hy, hκ, e⟩, -⟩ := hi k u n ϖ hϖ g
  have hY := yb (hb k) u g y κ _ hB0 hκ hy e (fun a b => (hB g hg a b).1) (fun a b => (hB g hg a b).2)
  have hz := hJn _ (inv_mem hκ) _ ((hJ _).2 (kc_dg_of_norm_sub_one_le u i x h0.le hx))
  rw [partialScalar_eq_diagonal, e]
  exact core hb hp u c W hW t _ _ y κ hy (hL _ (hJK hz) ((hJ _).1 hz)) (est (hb k) u i x (hx.trans_lt h1) t y hc0 hB0 hY ht)

end GeneralLinearForms.Proofs₂.JacquetWhittakerEstimate
