import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BorelEquivariantFunctionals

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def blk (p q : Fin n) (α β γ δ : 𝕜) : Mx n 𝕜 := fun a b => if a = p ∧ b = p then α else if a = p ∧ b = q then β
  else if a = q ∧ b = p then γ else if a = q ∧ b = q then δ else if a = b then 1 else 0

theorem blk_mul {p q : Fin n} (h : p ≠ q) (α β γ δ α' β' γ' δ' : 𝕜) :
    (of (blk p q α β γ δ) * of (blk p q α' β' γ' δ') : Matrix (Fin n) (Fin n) 𝕜) =
      of (blk p q (α * α' + β * γ') (α * β' + β * δ') (γ * α' + δ * γ') (γ * β' + δ * δ')) := by
  have h' : q ≠ p := h.symm
  ext a b
  rw [Matrix.mul_apply]
  simp only [of_apply]
  by_cases hap : a = p
  · subst hap
    rw [Fintype.sum_eq_add a q h (by
      rintro c ⟨h1, h2⟩
      simp [blk, h1, h2, Ne.symm h1])]
    by_cases hb : b = a
    · subst hb; simp [blk, h, h']
    · by_cases hb2 : b = q
      · subst hb2; simp [blk, h, h']
      · simp [blk, h, h', hb, hb2, Ne.symm hb, Ne.symm hb2]
  · by_cases haq : a = q
    · subst haq
      rw [Fintype.sum_eq_add p a h (by
        rintro c ⟨h1, h2⟩
        simp [blk, h1, h2, Ne.symm h2])]
      by_cases hb : b = p
      · subst hb; simp [blk, h, h']
      · by_cases hb2 : b = a
        · subst hb2; simp [blk, h, h']
        · simp [blk, h, h', hb, hb2, Ne.symm hb, Ne.symm hb2]
    · rw [Fintype.sum_eq_single a (by
        intro c h1
        simp [blk, hap, haq, Ne.symm h1])]
      simp [blk, hap, haq]

theorem blk_one (p q : Fin n) : (of (blk p q 1 0 0 1) : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
  ext a b
  simp only [of_apply, blk, Matrix.one_apply]
  split_ifs <;> (try simp_all) <;> (try (rename_i h1 h2 h3; first | exact h1 (h2.2.symm.trans h2.1) | exact h1 (h2.1.symm.trans h2.2)))

def ss (v : 𝕜 × 𝕜) : ℝ := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

def CompletedBlockMatrix (p q : Fin n) (v : 𝕜 × 𝕜) : Mx n 𝕜 := blk p q (star v.2 / (ss v : 𝕜)) (-star v.1 / (ss v : 𝕜)) v.1 v.2
def CompletedBlockInverse (p q : Fin n) (v : 𝕜 × 𝕜) : Mx n 𝕜 := blk p q v.2 (star v.1 / (ss v : 𝕜)) (-v.1) (star v.2 / (ss v : 𝕜))

theorem sumSq_eq_star_mul_self_add (v : 𝕜 × 𝕜) : (ss v : 𝕜) = star v.1 * v.1 + star v.2 * v.2 := by
  simp only [ss, RCLike.star_def, RCLike.conj_mul]
  push_cast; ring

theorem completedBlockMatrix_mul_inverse_eq_one {p q : Fin n} (h : p ≠ q) (v : 𝕜 × 𝕜) (hv : ss v ≠ 0) : (of (CompletedBlockMatrix p q v) * of (CompletedBlockInverse p q v) : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
  have h0 : (ss v : 𝕜) ≠ 0 := by exact_mod_cast hv
  have e := sumSq_eq_star_mul_self_add v
  rw [CompletedBlockMatrix, CompletedBlockInverse, blk_mul h, ← blk_one p q]
  congr 2
  · field_simp; rw [e]; ring
  · field_simp; ring
  · ring
  · field_simp; rw [e]; ring

theorem completedBlockInverse_mul_eq_one {p q : Fin n} (h : p ≠ q) (v : 𝕜 × 𝕜) (hv : ss v ≠ 0) : (of (CompletedBlockInverse p q v) * of (CompletedBlockMatrix p q v) : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
  have h0 : (ss v : 𝕜) ≠ 0 := by exact_mod_cast hv
  have e := sumSq_eq_star_mul_self_add v
  rw [CompletedBlockMatrix, CompletedBlockInverse, blk_mul h, ← blk_one p q]
  congr 2
  · field_simp; rw [e]; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; rw [e]; ring

theorem blockUnit_eq_completedBlockMatrix {p q : Fin n} (h : p ≠ q) (v : 𝕜 × 𝕜) (hv : ss v ≠ 0) :
    iv p q v.1 v.2 = ⟨of (CompletedBlockMatrix p q v), of (CompletedBlockInverse p q v), completedBlockMatrix_mul_inverse_eq_one h v hv, completedBlockInverse_mul_eq_one h v hv⟩ := by
  have hu : IsUnit (of (CompletedBlockMatrix p q v) : Matrix (Fin n) (Fin n) 𝕜) := ⟨⟨of (CompletedBlockMatrix p q v), of (CompletedBlockInverse p q v), completedBlockMatrix_mul_inverse_eq_one h v hv, completedBlockInverse_mul_eq_one h v hv⟩, rfl⟩
  have : iv p q v.1 v.2 = gm (CompletedBlockMatrix p q v) := rfl
  rw [this, gm, dif_pos hu]
  exact Units.ext rfl

theorem blk_le (p q : Fin n) (α β γ δ : 𝕜) (C : ℝ) (h1 : 1 ≤ C) (ha : ‖α‖ ≤ C) (hb : ‖β‖ ≤ C) (hc : ‖γ‖ ≤ C) (hd : ‖δ‖ ≤ C) (a b : Fin n) :
    ‖blk p q α β γ δ a b‖ ≤ C := by
  unfold blk
  split_ifs <;> first | assumption | (simp; linarith)

theorem Bn_eight_iv_of_ss_mem_annulus {p q : Fin n} (h : p ≠ q) (v : 𝕜 × 𝕜) (h1 : 1 / 4 ≤ ss v) (h2 : ss v ≤ 4) : HasEntriesBoundedBy 8 (iv p q v.1 v.2) := by
  have hv : ss v ≠ 0 := by linarith
  have n1 : ‖v.1‖ ≤ 2 := by
    have : ‖v.1‖ ^ 2 ≤ 2 ^ 2 := by unfold ss at h2; nlinarith [sq_nonneg ‖v.2‖]
    exact le_of_sq_le_sq this (by norm_num) |> fun x => x
  have n2 : ‖v.2‖ ≤ 2 := by
    have : ‖v.2‖ ^ 2 ≤ 2 ^ 2 := by unfold ss at h2; nlinarith [sq_nonneg ‖v.1‖]
    exact le_of_sq_le_sq this (by norm_num) |> fun x => x
  have d : ∀ x : 𝕜, ‖x‖ ≤ 2 → ‖x / (ss v : 𝕜)‖ ≤ 8 := by
    intro x hx
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  rw [blockUnit_eq_completedBlockMatrix h v hv]
  intro a b
  constructor
  · exact blk_le p q _ _ _ _ 8 (by norm_num) (d _ (by simpa using n2)) (d _ (by simpa using n1)) (by linarith) (by linarith) a b
  · exact blk_le p q _ _ _ _ 8 (by norm_num) (by linarith) (d _ (by simpa using n1)) (by simpa using (by linarith : ‖v.1‖ ≤ 8)) (d _ (by simpa using n2)) a b

end GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral
