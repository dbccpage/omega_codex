import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.IwasawaBounds.TorusHeights

open Matrix
noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDecompositionBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {m : ℕ} {X y o : GL (Fin n) 𝕜} {x τ : Fin n → 𝕜ˣ} {ρ : ℝ}

theorem sub_prod (m : ℕ) (f : Fin n → ℝ) : ∏ l : {a : Fin n // m ≤ a.val}, f l.1 = ∏ l ∈ Finset.univ.filter (fun l : Fin n => m ≤ l.val), f l :=
  (Finset.prod_subtype (Finset.univ.filter (fun l : Fin n => m ≤ l.val)) (by simp) f).symm

theorem TorusHeightSetup.xm (S : TorusHeightSetup m X y o x τ ρ) : ∏ l ∈ Finset.univ.filter (fun l : Fin n => 1 ≤ l.val), ‖(x l).val‖ = ∏ l : {a : Fin n // m ≤ a.val}, ‖(x l.1).val‖ := by
  rw [sub_prod m fun l => ‖(x l).val‖]
  symm
  refine Finset.prod_subset ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    have := S.hm; omega
  · intro l _ hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl
    rw [S.x1 l hl]; simp

theorem TorusHeightSetup.ent (hB : ArchimedeanWhittakerIntegrals.BlockLowerTriangularMinors) (hc : ArchimedeanWhittakerIntegrals.St_cc) (hG : IwasawaMaximalMinorBound) (S : TorusHeightSetup m X y o x τ ρ) (a0 b0 : Fin n) (ha : m ≤ a0.val) (hb : b0.val < m) :
    ‖X.val a0 b0‖ ≤ n.factorial * ρ ^ (n * n) * ‖(x a0).val‖ := by
  let c0 : {a : Fin n // m ≤ a.val} := ⟨a0, ha⟩
  let e : {a : Fin n // m ≤ a.val} → Fin n := fun c => if c = c0 then b0 else c.1
  have hM : X.val.submatrix Subtype.val e = (diagonal fun c : {a : Fin n // m ≤ a.val} => (x c.1).val).updateCol c0 (fun c => X.val c.1 b0) := by
    ext l c
    simp only [submatrix_apply, updateCol_apply]
    by_cases h : c = c0
    · simp [e, h]
    · simp only [e, h, if_false, diagonal_apply]
      by_cases h2 : l = c
      · subst h2; simp [S.dd]
      · rw [if_neg h2]
        exact S.zz l.1 c.1 (fun h3 => h2 (Subtype.ext h3)) (by have := c.2; omega)
  have h1 := hG 𝕜 n X y o τ m e S.uy S.uo S.eq
  rw [hM, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.adjugate_diagonal, Matrix.mulVec_diagonal, norm_mul, norm_prod] at h1
  have hmn : m < n := by have := a0.isLt; omega
  have h2 := S.prod_norm_torus_tail_le hB hc ⟨m, hmn⟩
  rw [S.xm] at h2
  have h3 : ∏ l ∈ Finset.univ.filter ((⟨m, hmn⟩ : Fin n) ≤ ·), ‖(τ l).val‖ = ∏ l : {a : Fin n // m ≤ a.val}, ‖(τ l.1).val‖ := by
    rw [sub_prod m fun l => ‖(τ l).val‖]
    rfl
  rw [h3, ← Finset.mul_prod_erase Finset.univ (fun l : {a : Fin n // m ≤ a.val} => ‖(x l.1).val‖) (Finset.mem_univ c0)] at h2
  have hp : 0 < ∏ l ∈ Finset.univ.erase c0, ‖(x l.1).val‖ := Finset.prod_pos fun l _ => norm_pos_iff.2 (x l.1).ne_zero
  refine le_of_mul_le_mul_left ?_ hp
  calc _ ≤ (n.factorial : ℝ) * ∏ l : {a : Fin n // m ≤ a.val}, ‖(τ l.1).val‖ := h1
    _ ≤ (n.factorial : ℝ) * (ρ ^ (n * n) * (‖(x a0).val‖ * ∏ l ∈ Finset.univ.erase c0, ‖(x l.1).val‖)) := by gcongr
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.IwasawaDecompositionBounds
