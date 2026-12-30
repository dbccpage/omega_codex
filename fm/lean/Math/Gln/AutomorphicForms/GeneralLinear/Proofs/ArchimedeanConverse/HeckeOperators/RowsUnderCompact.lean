import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GluingIndependence
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.ProductBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.ConeInvariance

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCosetsAndRowNorms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.WhittakerLevelInvariance (disc)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ nrm_unif)

variable {k : Type} [Field k] [NumberField k] {u : Pl k} {m n : ℕ}

theorem norm_add_le_max_adicCompletion (hb : AdeleComponentProperties k) (x y : u.adicCompletion k) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := ((hb.nrm u x).2.2 y).2

theorem norm_sum_lt_of_forall_norm_lt₂ (hb : AdeleComponentProperties k) {ι : Type} (s : Finset ι) (f : ι → u.adicCompletion k) {B : ℝ} (hB : 0 < B) (h : ∀ i ∈ s, ‖f i‖ < B) :
    ‖∑ i ∈ s, f i‖ < B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (norm_add_le_max_adicCompletion hb _ _) (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem iso (hb : AdeleComponentProperties k) {x y : u.adicCompletion k} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  refine le_antisymm ((norm_add_le_max_adicCompletion hb x y).trans (max_le le_rfl h.le)) ?_
  have := norm_add_le_max_adicCompletion hb (x + y) (-y)
  rw [add_neg_cancel_right, norm_neg] at this
  rcases le_max_iff.1 this with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 h)

theorem pi_lt (hb : AdeleComponentProperties k) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) : ‖ϖ.val‖ < 1 := by
  have := ((hb.nrm u (1 : u.adicCompletion k)).2.2 ϖ.val).1
  rw [map_one, hϖ, norm_one] at this
  refine not_le.1 fun h => ?_
  have h2 := this.1 h
  rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h2
  omega

theorem norm_vecMul_le_of_entries_le_one (hb : AdeleComponentProperties k) (v : Fin n → u.adicCompletion k) (X : Matrix (Fin n) (Fin n) (u.adicCompletion k)) (hX : ∀ a b, ‖X a b‖ ≤ 1) :
    ‖v ᵥ* X‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun b => ?_
  show ‖∑ a, v a * X a b‖ ≤ _
  refine norm_sum_le_adicCompletion₂ hb u _ _ (norm_nonneg v) fun a _ => ?_
  rw [norm_mul]
  calc ‖v a‖ * ‖X a b‖ ≤ ‖v‖ * 1 := mul_le_mul (norm_le_pi_norm v a) (hX a b) (norm_nonneg _) (norm_nonneg _)
    _ = ‖v‖ := mul_one _

theorem norm_vecMul_of_mem_KO (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) {κ : GL (Fin n) (u.adicCompletion k)} (hκ : κ ∈ KO u n) (v : Fin n → u.adicCompletion k) :
    ‖v ᵥ* κ.val‖ = ‖v‖ := by
  have h := (hc.ko u κ).1 hκ
  refine le_antisymm (norm_vecMul_le_of_entries_le_one hb v _ fun a b => (h a b).1) ?_
  have := norm_vecMul_le_of_entries_le_one hb (v ᵥ* κ.val) κ.inv fun a b => (h a b).2
  rwa [Matrix.vecMul_vecMul, κ.val_inv, Matrix.vecMul_one] at this

def IsFirstEntryStrictlyLargest (w : Fin (m + 1) → u.adicCompletion k) : Prop := ∀ j, j ≠ 0 → ‖w j‖ < ‖w 0‖

theorem lt1 (c : Fin (m + 1)) : c.val < 1 ↔ c = 0 := by rw [Nat.lt_one_iff, Fin.ext_iff]; rfl

theorem vd (ϖ : (u.adicCompletion k)ˣ) (w : Fin (m + 1) → u.adicCompletion k) (j : Fin (m + 1)) :
    (w ᵥ* (blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)).val) j = w j * if j = 0 then ϖ.val else 1 := by
  show (w ᵥ* diagonal fun a : Fin (m + 1) => if a.val < 1 then ϖ.val else 1) j = _
  rw [Matrix.vecMul_diagonal]
  simp only [lt1]

theorem norm_eq_norm_apply_zero {w : Fin (m + 1) → u.adicCompletion k} (h : IsFirstEntryStrictlyLargest w) : ‖w‖ = ‖w 0‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
    by_cases e : j = 0
    · rw [e]
    · exact (h j e).le) (norm_le_pi_norm w 0)

theorem d1 (hb : St_bas) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {w : Fin (m + 1) → u.adicCompletion k} (h : IsFirstEntryStrictlyLargest w) :
    ‖w ᵥ* (blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)).val‖ = ‖w‖ * ‖ϖ.val‖ := by
  rw [norm_eq_norm_apply_zero h]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_) ?_
  · rw [vd]
    by_cases e : j = 0
    · rw [if_pos e, e, norm_mul]
    · rw [if_neg e, mul_one]
      have h0 : 0 < ‖w 0‖ := lt_of_le_of_lt (norm_nonneg _) (h j e)
      have := disc hb hϖ (x := w j / w 0) (by rw [norm_div, div_lt_one h0]; exact h j e)
      rw [norm_div, div_le_iff₀ h0] at this
      linarith
  · have := norm_le_pi_norm (w ᵥ* (blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)).val) 0
    rwa [vd, if_pos rfl, norm_mul] at this

theorem d2 {ϖ : (u.adicCompletion k)ˣ} (ht : ‖ϖ.val‖ ≤ 1) {w : Fin (m + 1) → u.adicCompletion k} (h : ¬ IsFirstEntryStrictlyLargest w) :
    ‖w ᵥ* (blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)).val‖ = ‖w‖ := by
  unfold IsFirstEntryStrictlyLargest at h
  push Not at h
  obtain ⟨j, hj, hle⟩ := h
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · rw [vd, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (norm_le_pi_norm w i)
    split_ifs
    · exact ht
    · simp
  · have key : ∀ i, i ≠ 0 → ‖w i‖ ≤ ‖w ᵥ* (blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)).val‖ := fun i hi => by
      have := norm_le_pi_norm (w ᵥ* (blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)).val) i
      rwa [vd, if_neg hi, mul_one] at this
    by_cases e : i = 0
    · rw [e]; exact hle.trans (key j hj)
    · exact key i e

theorem u0 (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k (m + 1)) {κ : GL (Fin (m + 1)) (u.adicCompletion k)} (hκ : κ ∈ KO u (m + 1))
    {w : Fin (m + 1) → u.adicCompletion k} (h1 : IsFirstEntryStrictlyLargest w) (h2 : IsFirstEntryStrictlyLargest (w ᵥ* κ.val)) (j : Fin (m + 1)) (hj : j ≠ 0) : ‖κ.val 0 j‖ < 1 := by
  have k1 := (hc.ko u κ).1 hκ
  have h0 : 0 < ‖w 0‖ := lt_of_le_of_lt (norm_nonneg _) (h1 j hj)
  have e : ‖(w ᵥ* κ.val) 0‖ = ‖w 0‖ := by rw [← norm_eq_norm_apply_zero h2, norm_vecMul_of_mem_KO hb hc hκ, norm_eq_norm_apply_zero h1]
  have a := h2 j hj
  rw [e] at a
  have b : (w ᵥ* κ.val) j = w 0 * κ.val 0 j + ∑ i ∈ Finset.univ.erase 0, w i * κ.val i j := by
    exact (Finset.add_sum_erase Finset.univ (fun i => w i * κ.val i j) (Finset.mem_univ (0 : Fin (m + 1)))).symm
  have c : ‖∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), w i * κ.val i j‖ < ‖w 0‖ := norm_sum_lt_of_forall_norm_lt₂ hb _ _ h0 fun i hi => by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (k1 i j).1) (h1 i (Finset.ne_of_mem_erase hi))
  have d : ‖w 0 * κ.val 0 j‖ < ‖w 0‖ := by
    have : w 0 * κ.val 0 j = (w ᵥ* κ.val) j + -(∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), w i * κ.val i j) := by rw [b]; ring
    rw [this]
    exact lt_of_le_of_lt (norm_add_le_max_adicCompletion hb _ _) (max_lt a (by rwa [norm_neg]))
  rw [norm_mul] at d
  by_contra hh
  push Not at hh
  exact absurd d (not_lt.2 (le_mul_of_one_le_right h0.le hh))

theorem norm_conj_uniformizer_entry_le_one (hb : St_bas) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) (u.adicCompletion k))
    (hX : ∀ a b, ‖X a b‖ ≤ 1) (h0 : ∀ j, j ≠ 0 → ‖X 0 j‖ < 1) (a b : Fin (m + 1)) :
    ‖((blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k))⁻¹.val * X * (blockScalarDiagonal 1 ϖ : GL (Fin (m + 1)) (u.adicCompletion k)).val) a b‖ ≤ 1 := by
  show ‖((diagonal fun a : Fin (m + 1) => if a.val < 1 then (ϖ⁻¹ : (u.adicCompletion k)ˣ).val else 1) * X *
    diagonal fun a : Fin (m + 1) => if a.val < 1 then ϖ.val else 1) a b‖ ≤ 1
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have ht := (pi_lt (hb k) hϖ).le
  have hp : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  simp only [lt1, norm_mul]
  by_cases e1 : a = 0 <;> by_cases e2 : b = 0
  · rw [if_pos e1, if_pos e2, Units.val_inv_eq_inv_val, norm_inv]
    have := hX a b
    field_simp
    exact this
  · rw [if_pos e1, if_neg e2, Units.val_inv_eq_inv_val, norm_inv, norm_one, mul_one, e1, inv_mul_le_iff₀ hp, mul_one]
    exact disc hb hϖ (h0 b e2)
  · rw [if_neg e1, if_pos e2, norm_one, one_mul]
    exact mul_le_one₀ (hX a b) (norm_nonneg _) ht
  · rw [if_neg e1, if_neg e2, norm_one, one_mul, mul_one]
    exact hX a b

end GeneralLinearForms.Proofs₂.HeckeCosetsAndRowNorms
