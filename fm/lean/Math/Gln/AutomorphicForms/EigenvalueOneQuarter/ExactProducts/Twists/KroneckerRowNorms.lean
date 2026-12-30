import Gln.ForMathlib.NumberField.House.MatrixRowNorm
import Gln.ForMathlib.LinearAlgebra.MatrixOnTuples
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.BlockMatrices

open Matrix NumberField
open Fintype (card)
open scoped Kronecker

namespace ExactProducts

section Unit

variable {O ρ κ ρ' κ' : Type} [CommRing O] [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

def HasUnitColumns (v : Matrix ρ κ O) : Prop :=
  ∃ j : ρ → κ, (∀ a, v a (j a) = 1) ∧ ∀ a b, a ≠ b → v a (j b) = 0

omit [Fintype ρ] [Fintype κ] in
theorem hasUnitColumns_bordered [DecidableEq ρ] (v : Matrix ρ κ O) : HasUnitColumns v.bordered := by
  refine ⟨Sum.inr, fun a => ?_, fun a b ne => ?_⟩
  · simp
  · simp [Matrix.one_apply, ne]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem HasUnitColumns.twistRows {v : Matrix ρ κ O} {w : Matrix ρ' κ' O} (hv : HasUnitColumns v)
    (hw : HasUnitColumns w) : HasUnitColumns (twistRows (0 : Matrix Empty κ O) v w) := by
  obtain ⟨j, one, zero⟩ := hv
  obtain ⟨j', one', zero'⟩ := hw
  refine ⟨Sum.elim (fun c => c.1.elim) fun c => (j c.1, j' c.2), ?_, ?_⟩
  · rintro (⟨⟨⟩, _⟩ | ⟨a, a'⟩)
    simp [ExactProducts.twistRows, one, one']
  · rintro (⟨⟨⟩, _⟩ | ⟨a, a'⟩) (⟨⟨⟩, _⟩ | ⟨b, b'⟩) ne
    by_cases eq : a = b
    · have ne' : a' ≠ b' := fun eq' => ne (by rw [eq, eq'])
      simp [ExactProducts.twistRows, zero' _ _ ne']
    · simp [ExactProducts.twistRows, zero _ _ eq]

theorem HasUnitColumns.exists_selection [Nontrivial O] {v : Matrix ρ κ O} (hv : HasUnitColumns v) :
    ∃ (σ : Type) (_ : Fintype σ) (s : σ → κ),
      (fromRows v (selectionMatrix O s)).mulVec.Surjective ∧ card ρ + card σ = card κ := by
  classical
  obtain ⟨j, one, zero⟩ := hv
  have inj : Function.Injective j := fun a b eq => by_contra fun ne =>
    one_ne_zero (α := O) (by rw [← one a, eq, zero a b ne])
  let σ := {c : κ // c ∉ Set.range j}
  let s : σ → κ := Subtype.val
  refine ⟨σ, inferInstance, s, ?_, ?_⟩
  · have h₁ : v * (selectionMatrix O j)ᵀ = 1 := by
      rw [← transpose_inj, transpose_mul, transpose_transpose, selectionMatrix_mul]
      ext a b
      by_cases eq : b = a
      · simp [eq, one]
      · simp [zero _ _ eq, Matrix.one_apply, eq]
    have h₂ : selectionMatrix O s * (selectionMatrix O j)ᵀ = 0 := by
      rw [selectionMatrix_mul]
      ext c a
      have ne : j a ≠ s c := fun eq => c.2 ⟨a, eq⟩
      simp [selectionMatrix, ne, ne.symm]
    have h₃ : selectionMatrix O s * (selectionMatrix O s)ᵀ = 1 := by
      rw [selectionMatrix_mul]
      ext c c'
      simp [selectionMatrix, Matrix.one_apply, s, Subtype.val_inj, eq_comm]
    intro y
    refine ⟨(selectionMatrix O s)ᵀ *ᵥ (y ∘ Sum.inr) + (selectionMatrix O j)ᵀ *ᵥ
      (y ∘ Sum.inl - v *ᵥ (selectionMatrix O s)ᵀ *ᵥ (y ∘ Sum.inr)), ?_⟩
    rw [fromRows_mulVec, mulVec_add, mulVec_add, mulVec_mulVec _ v (selectionMatrix O j)ᵀ, h₁,
      mulVec_mulVec _ (selectionMatrix O s) (selectionMatrix O j)ᵀ, h₂,
      mulVec_mulVec _ (selectionMatrix O s) (selectionMatrix O s)ᵀ, h₃]
    simp
  · have le := Fintype.card_le_of_injective j inj
    have eq : card σ = card κ - card ρ := by
      rw [← Set.card_range_of_injective inj]
      convert Fintype.card_subtype_compl (· ∈ Set.range j)
    omega

omit [Fintype ρ] in
theorem surjective_fromRows_empty {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) :
    (fromRows (0 : Matrix Empty κ O) v).mulVec.Surjective := by
  intro y
  obtain ⟨x, hx⟩ := hv (y ∘ Sum.inr)
  refine ⟨x, ?_⟩
  rw [fromRows_mulVec, hx]
  funext c
  rcases c with ⟨⟨⟩⟩ | c
  rfl

end Unit

variable {K ρ κ ρ' κ' ε n : Type} [Field K] [NumberField K] [Fintype ρ] [Fintype κ] [Fintype ρ']
  [Fintype κ'] [Fintype ε] [Fintype n]

omit [Fintype ρ] in
theorem one_le_rowNorm {v : Matrix ρ κ (𝓞 K)} (hv : v.mulVec.Surjective) (j) : 1 ≤ v.rowNorm j := by
  obtain ⟨x, hx⟩ := hv 1
  obtain ⟨i, ne⟩ : ∃ i, v j i ≠ 0 := by
    by_contra! zero
    simpa [mulVec, dotProduct, zero] using congrFun hx j
  calc 1 ≤ house (v j i : K) :=
        one_le_house_of_isIntegral (v j i).isIntegral_coe (RingOfIntegers.coe_ne_zero_iff.2 ne)
    _ ≤ _ := Finset.single_le_sum (f := fun i => house (v j i : K)) (fun _ _ => house_nonneg _)
        (Finset.mem_univ i)

theorem sum_log_rowNorm_nonneg {v : Matrix ρ κ (𝓞 K)} (hv : v.mulVec.Surjective) :
    0 ≤ ∑ j, Real.log (v.rowNorm j) := by
  exact Finset.sum_nonneg fun j _ => Real.log_nonneg (one_le_rowNorm hv j)

theorem sum_log_rowNorm_selectionMatrix (s : ρ → κ) :
    ∑ j, Real.log ((selectionMatrix (𝓞 K) s).rowNorm j) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have one : (selectionMatrix (𝓞 K) s).rowNorm j = 1 := by
    rw [rowNorm, Finset.sum_eq_single (s j)]
    · simp [selectionMatrix, house]
    · intro b _ ne
      simp [selectionMatrix, house, ne, ne.symm]
    · simp
  rw [one, Real.log_one]

theorem sum_log_rowNorm_kronecker_le {v : Matrix ρ κ (𝓞 K)} {w : Matrix ρ' κ' (𝓞 K)}
    (hv : v.mulVec.Surjective) (hw : w.mulVec.Surjective) :
    ∑ j, Real.log ((v ⊗ₖ w).rowNorm j) ≤
      card ρ' * ∑ j, Real.log (v.rowNorm j) + card ρ * ∑ j, Real.log (w.rowNorm j) := by
  have row (j : ρ × ρ') : Real.log ((v ⊗ₖ w).rowNorm j) ≤
      Real.log (v.rowNorm j.1) + Real.log (w.rowNorm j.2) := by
    rw [← Real.log_mul (one_pos.trans_le (one_le_rowNorm hv _)).ne'
      (one_pos.trans_le (one_le_rowNorm hw _)).ne']
    refine Real.log_le_log (one_pos.trans_le (one_le_rowNorm (surjective_kronecker hv hw) _)) ?_
    rw [rowNorm, rowNorm, rowNorm, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
    simpa using house_mul_le (v j.1 i : K) (w j.2 i' : K)
  refine (Finset.sum_le_sum fun j _ => row j).trans_eq ?_
  simp [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.mul_sum]

theorem sum_log_rowNorm_twistRows_le {k : Matrix ε κ (𝓞 K)} {out : Matrix n κ (𝓞 K)}
    {N : Matrix ρ' κ' (𝓞 K)} (h : (fromRows k out).mulVec.Surjective) (hN : N.mulVec.Surjective) :
    ∑ j, Real.log ((twistRows k out N).rowNorm j) ≤ card κ' * ∑ j, Real.log (k.rowNorm j) +
      card ρ' * ∑ j, Real.log (out.rowNorm j) + card n * ∑ j, Real.log (N.rowNorm j) := by
  classical
  have one : (1 : Matrix κ' κ' (𝓞 K)).mulVec.Surjective := fun y => ⟨y, one_mulVec y⟩
  have h₁ := sum_log_rowNorm_kronecker_le (surjective_of_fromRows_left h) one
  have h₂ := sum_log_rowNorm_kronecker_le (surjective_of_fromRows_right h) hN
  simp only [rowNorm_one, Real.log_one, Finset.sum_const_zero, mul_zero, add_zero] at h₁
  rw [Fintype.sum_sum_type, add_assoc]
  exact add_le_add h₁ h₂

theorem sum_log_rowNorm_bordered_le [DecidableEq ρ] {v : Matrix ρ κ (𝓞 K)}
    (hv : v.mulVec.Surjective) :
    ∑ j, Real.log (v.bordered.rowNorm j) ≤ ∑ j, Real.log (v.rowNorm j) + Real.log 2 * card κ := by
  have row (j) : Real.log (v.bordered.rowNorm j) ≤ Real.log (v.rowNorm j) + Real.log 2 := by
    have le := one_le_rowNorm hv j
    rw [← Real.log_mul (by linarith) two_ne_zero, rowNorm_fromCols, rowNorm_one]
    exact Real.log_le_log (by linarith) (by linarith)
  refine (Finset.sum_le_sum fun j _ => row j).trans ?_
  have le : (card ρ : ℝ) ≤ card κ := mod_cast card_le_of_surjective hv
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nlinarith

end ExactProducts
