import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.IntertwiningOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningRootMatrices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

variable {K : Type} [Field K] {n : ℕ}

def E (p r : Fin n) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin n) (Fin n) K := of fun a b =>
  if a = p then (if b = p then M 0 0 else if b = r then M 0 1 else 0)
  else if a = r then (if b = p then M 1 0 else if b = r then M 1 1 else 0)
  else if a = b then 1 else 0

theorem E_row {p r : Fin n} (hpr : p ≠ r) (M : Matrix (Fin 2) (Fin 2) K) (N : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    (E p r M * N) a b = if a = p then M 0 0 * N p b + M 0 1 * N r b else if a = r then M 1 0 * N p b + M 1 1 * N r b else N a b := by
  rw [mul_apply]
  split_ifs with h1 h2
  · have : ∀ c, E p r M a c * N c b = (if c = p then M 0 0 * N c b else 0) + (if c = r then M 0 1 * N c b else 0) := by
      intro c; simp only [E, of_apply, if_pos h1]; split_ifs <;> simp_all
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · have : ∀ c, E p r M a c * N c b = (if c = p then M 1 0 * N c b else 0) + (if c = r then M 1 1 * N c b else 0) := by
      intro c; simp only [E, of_apply, if_neg h1, if_pos h2]; split_ifs <;> simp_all
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · have : ∀ c, E p r M a c * N c b = if c = a then N c b else 0 := by
      intro c; simp only [E, of_apply, if_neg h1, if_neg h2]
      by_cases h : c = a
      · rw [if_pos h.symm, if_pos h, one_mul]
      · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem E_mul {p r : Fin n} (hpr : p ≠ r) (M N : Matrix (Fin 2) (Fin 2) K) : E p r M * E p r N = E p r (M * N) := by
  ext a b
  rw [E_row hpr]
  simp only [E, of_apply, mul_apply, Fin.sum_univ_two, if_true, if_neg hpr.symm]
  split_ifs <;> simp_all

theorem E_one {p r : Fin n} (hpr : p ≠ r) : E p r (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext a b
  simp only [E, of_apply, one_apply]
  split_ifs <;> simp_all

theorem val_mk_blockEmbedding {p r : Fin n} (hpr : p ≠ r) (M N : Matrix (Fin 2) (Fin 2) K) (h : M * N = 1) (h' : N * M = 1) : (mkG (E p r M)).val = E p r M := by
  have hu : IsUnit (E p r M) := ⟨⟨E p r M, E p r N, by rw [E_mul hpr, h, E_one hpr], by rw [E_mul hpr, h', E_one hpr]⟩, rfl⟩
  rw [mkG, dif_pos hu]; rfl

section
variable {i : ℕ} (hi : i + 1 < n)
include hi

theorem fin_mk_ne_mk_succ : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := by simp [Fin.ext_iff]

theorem uI_val_eq_E_upper (y : K) : (uI i y : GL (Fin n) K).val = E ⟨i, by omega⟩ ⟨i + 1, hi⟩ !![1, y; 0, 1] := by
  have e : (of fun a b : Fin n => if a = b then 1 else if a.val = i ∧ b.val = i + 1 then y else 0) = E ⟨i, by omega⟩ ⟨i + 1, hi⟩ !![1, y; 0, 1] := by
    ext a b
    simp only [E, of_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | simp_all | omega
  rw [uI, e]
  exact val_mk_blockEmbedding (fin_mk_ne_mk_succ hi) _ !![1, -y; 0, 1] (by ext a b; fin_cases a <;> fin_cases b <;> simp) (by ext a b; fin_cases a <;> fin_cases b <;> simp)

theorem lI_val_eq_E_lower (y : K) : (lI i y : GL (Fin n) K).val = E ⟨i, by omega⟩ ⟨i + 1, hi⟩ !![1, 0; y, 1] := by
  have e : (of fun a b : Fin n => if a = b then 1 else if a.val = i + 1 ∧ b.val = i then y else 0) = E ⟨i, by omega⟩ ⟨i + 1, hi⟩ !![1, 0; y, 1] := by
    ext a b
    simp only [E, of_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | simp_all | omega
  rw [lI, e]
  exact val_mk_blockEmbedding (fin_mk_ne_mk_succ hi) _ !![1, 0; -y, 1] (by ext a b; fin_cases a <;> fin_cases b <;> simp) (by ext a b; fin_cases a <;> fin_cases b <;> simp)

theorem simpleReflection_eq_blockEmbedding : (sI i : GL (Fin n) K).val = E ⟨i, by omega⟩ ⟨i + 1, hi⟩ !![0, 1; 1, 0] := by
  have e : (of fun a b : Fin n => if (a.val = i ∧ b.val = i + 1) ∨ (a.val = i + 1 ∧ b.val = i) ∨ (a = b ∧ a.val ≠ i ∧ a.val ≠ i + 1) then (1 : K) else 0) = E ⟨i, by omega⟩ ⟨i + 1, hi⟩ !![0, 1; 1, 0] := by
    ext a b
    simp only [E, of_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | simp_all | omega
  rw [sI, e]
  exact val_mk_blockEmbedding (fin_mk_ne_mk_succ hi) _ !![0, 1; 1, 0] (by ext a b; fin_cases a <;> fin_cases b <;> simp) (by ext a b; fin_cases a <;> fin_cases b <;> simp)

theorem dg_val_eq_E_diagonal (τ : Fin n → Kˣ) (α β : K) (h : ∀ j, (τ j).val = if j.val = i then α else if j.val = i + 1 then β else 1) :
    (dg τ : GL (Fin n) K).val = E ⟨i, by omega⟩ ⟨i + 1, hi⟩ !![α, 0; 0, β] := by
  ext a b
  simp only [dg, E, of_apply, diagonal_apply, h, Fin.ext_iff]
  split_ifs <;> first | rfl | simp_all | omega
end

end GeneralLinearForms.Proofs₂.IntertwiningRootMatrices
