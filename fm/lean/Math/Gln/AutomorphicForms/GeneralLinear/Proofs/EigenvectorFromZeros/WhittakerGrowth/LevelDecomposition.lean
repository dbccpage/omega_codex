import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.ProductBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.UltrametricLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.WhittakerLevelInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

open GeneralLinearForms.Proofs₂.UnitEntryDecomposition GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation

theorem row_up (hm : St_mat) {R : Type} [CommRing R] (ρ : Fin J → R) (h : GL (Fin J) R) :
    row ρ * up J.le_succ h = up J.le_succ h * row (h.valᵀ *ᵥ ρ) := by
  have cj := ((hm R (J + 1)).cj J J.le_succ (transposeInverse₃ h) (-(h.valᵀ *ᵥ ρ))).1
  have e : (transposeInverse₃ h).val *ᵥ (-(h.valᵀ *ᵥ ρ)) = -ρ := by
    show (h⁻¹).valᵀ *ᵥ (-(h.valᵀ *ᵥ ρ)) = -ρ
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one, Matrix.one_mulVec]
  rw [e] at cj
  have := congrArg transposeInverse₃ cj
  rw [GeneralLinearForms.Proofs₂.LongWeylElement.invTranspose_mul₁₁, GeneralLinearForms.Proofs₂.LongWeylElement.invTranspose_mul₁₁, GeneralLinearForms.Proofs₂.LongWeylElement.invTranspose_blockEmbed, GeneralLinearForms.Proofs₂.LongWeylElement.invTranspose_invTranspose₉] at this
  exact this.symm

theorem up_cs {R : Type} [CommRing R] (A : GL (Fin J) R) (a b : Fin J) : (up J.le_succ A).val a.castSucc b.castSucc = A.val a b := by
  rw [up_apply, dif_pos ⟨a.2, b.2⟩]; rfl

theorem mem_maximalCompact_of_blockEmbed (hc : St_cmp) {A : GL (Fin J) (u.adicCompletion k)} (h : up J.le_succ A ∈ KO u (J + 1)) : A ∈ KO u J := by
  rw [(hc k _).ko] at h ⊢
  intro a b
  have := h a.castSucc b.castSucc
  have e : (up J.le_succ A).inv = (up J.le_succ A⁻¹).val := by rw [map_inv]; rfl
  rw [e, up_cs, up_cs] at this
  exact this

theorem col_mem_maximalCompact (hb : St_bas) (hm : St_mat) {c : Fin J → u.adicCompletion k} (h : ∀ i, ‖c i‖ ≤ 1) :
    (RankinSelbergDefinitions.col J c : GL (Fin (J + 1)) (u.adicCompletion k)) ∈ KO u (J + 1) := (k1_col hb hm 1 h).1

theorem row_mem_maximalCompact (hb : St_bas) (hc : St_cmp) (hm : St_mat) {ρ : Fin J → u.adicCompletion k} (h : ∀ i, ‖ρ i‖ ≤ 1) : row ρ ∈ KO u (J + 1) := by
  rw [(hc k _).ko]
  intro a b
  have e : (row ρ).inv = (row (-ρ)).val := by rw [← row_inv]; rfl
  rw [e, row_val, row_val]
  exact ⟨((((hc k _).ko u _).1 (col_mem_maximalCompact hb hm h)) b a).1, ((((hc k _).ko u _).1 (col_mem_maximalCompact hb hm (c := -ρ) fun i => by rw [Pi.neg_apply, norm_neg]; exact h i)) b a).1⟩

theorem row_sub (ρ : Fin J → u.adicCompletion k) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, ‖ρ i‖ ≤ ε) (a b) : ‖((row ρ).val - 1) a b‖ ≤ ε := by
  rw [row_val, Matrix.sub_apply, Matrix.transpose_apply, GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, Matrix.one_apply]
  have : (if b = a then (1 : u.adicCompletion k) else 0) = if a = b then 1 else 0 := by simp only [eq_comm]
  rw [this, add_sub_cancel_left]
  split_ifs
  · exact h _
  · rw [norm_zero]; exact hε

theorem norm_d (hb : St_bas) {d : u.adicCompletion k} {ε : ℝ} (hε : ε < 1) (h : ‖d - 1‖ ≤ ε) : ‖d‖ = 1 := by
  rw [← norm_one (α := u.adicCompletion k)]
  exact GeneralLinearForms.Proofs₂.AuxiliaryChoice.iso hb (by rw [norm_one]; exact lt_of_le_of_lt h hε)

theorem dia_mem_KO_of_norm_eq_one (hc : St_cmp) {d : (u.adicCompletion k)ˣ} (h : ‖d.val‖ = 1) : (blockScalarDiagonal (J + 1) d : GL (Fin (J + 1)) (u.adicCompletion k)) ∈ KO u (J + 1) := by
  rw [(hc k _).ko]
  intro a b
  have e : (blockScalarDiagonal (J + 1) d : GL (Fin (J + 1)) (u.adicCompletion k)).inv = ((blockScalarDiagonal (J + 1) d : GL (Fin (J + 1)) (u.adicCompletion k))⁻¹).val := rfl
  rw [e, scalarMatrix_val_eq_smul_one₄, scalar_inv_val, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp [h]

theorem norm_dia_sub_one_apply_le {d : (u.adicCompletion k)ˣ} {ε : ℝ} (hε : 0 ≤ ε) (h : ‖d.val - 1‖ ≤ ε) (a b) :
    ‖((blockScalarDiagonal (J + 1) d : GL (Fin (J + 1)) (u.adicCompletion k)).val - 1) a b‖ ≤ ε := by
  rw [scalarMatrix_val_eq_smul_one₄, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs
  · simpa using h
  · simpa using hε

theorem dec (hb : St_bas) (hc : St_cmp) (hm : St_mat) {M' : (Ad k)ˣ} (hε : ‖pv u M'.val‖ < 1) {γ : GL (Fin (J + 1)) (u.adicCompletion k)} (hγ : K1 u M' γ) :
    ∃ (c : Fin J → u.adicCompletion k) (A : GL (Fin J) (u.adicCompletion k)) (d : (u.adicCompletion k)ˣ) (ρ : Fin J → u.adicCompletion k),
      (∀ i, ‖c i‖ ≤ 1) ∧ A ∈ KO u J ∧ ‖d.val - 1‖ ≤ ‖pv u M'.val‖ ∧ (∀ j, ‖ρ j‖ ≤ ‖pv u M'.val‖) ∧
      γ = RankinSelbergDefinitions.col J c * up J.le_succ A * (blockScalarDiagonal (J + 1) d * row ρ) ∧ d.val = γ.val (Fin.last J) (Fin.last J) ∧
      ∀ i, c i * d.val = γ.val i.castSucc (Fin.last J) := by
  have hk := (k1_iff hc M' γ).1 hγ
  have hd1 : ‖γ.val (Fin.last J) (Fin.last J) - 1‖ ≤ ‖pv u M'.val‖ := by
    have := hk.2.2 (Fin.last J)
    rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this
  have hdn := norm_d hb hε hd1
  have hd0 : γ.val (Fin.last J) (Fin.last J) ≠ 0 := fun e => by rw [e, norm_zero] at hdn; exact zero_ne_one hdn
  obtain ⟨A, -, e⟩ := GeneralLinearForms.Proofs₂.UnitEntryDecomposition.main _ J γ (Units.mk0 _ hd0) rfl
  set d := Units.mk0 _ hd0 with hd
  have hdv : d.val = γ.val (Fin.last J) (Fin.last J) := rfl
  have hcI : ∀ i : Fin J, ‖γ.val i.castSucc (Fin.last J) / d.val‖ ≤ 1 := fun i => by
    rw [norm_div, hdv, hdn, div_one]; exact hk.1 _ _
  have hρ : ∀ j : Fin J, ‖γ.val (Fin.last J) j.castSucc / d.val‖ ≤ ‖pv u M'.val‖ := fun j => by
    rw [norm_div, hdv, hdn, div_one]
    have := hk.2.2 j.castSucc
    rwa [Matrix.sub_apply, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne', sub_zero] at this
  have e' : γ = RankinSelbergDefinitions.col J (fun i => γ.val i.castSucc (Fin.last J) / d.val) * up J.le_succ A * (blockScalarDiagonal (J + 1) d * row fun j => γ.val (Fin.last J) j.castSucc / d.val) := by
    conv_lhs => rw [e]
    rw [GeneralLinearForms.Proofs₂.UnitEntryDecomposition.scalarMatrix_succ_mul_comm]
    simp only [mul_assoc]
  refine ⟨_, A, d, _, hcI, ?_, hd1, hρ, e', rfl, fun i => by rw [div_mul_cancel₀ _ d.ne_zero]⟩
  apply mem_maximalCompact_of_blockEmbed hc
  have k1 := col_mem_maximalCompact hb hm hcI
  have k2 := dia_mem_KO_of_norm_eq_one (J := J) hc (d := d) hdn
  have k3 := row_mem_maximalCompact hb hc hm fun j => (hρ j).trans hε.le
  have e2 : up J.le_succ A = (RankinSelbergDefinitions.col J (fun i => γ.val i.castSucc (Fin.last J) / d.val))⁻¹ * γ * (blockScalarDiagonal (J + 1) d * row fun j => γ.val (Fin.last J) j.castSucc / d.val)⁻¹ := by
    have gen : ∀ (X U L g : GL (Fin (J + 1)) (u.adicCompletion k)), g = X * U * L → U = X⁻¹ * g * L⁻¹ := by
      intro X U L g h; rw [h]; group
    exact gen _ _ _ _ e'
  rw [e2]
  exact mul_mem (mul_mem (inv_mem k1) hγ.1) (inv_mem (mul_mem k2 k3))

end GeneralLinearForms.Proofs₂.WhittakerLevelInvariance
