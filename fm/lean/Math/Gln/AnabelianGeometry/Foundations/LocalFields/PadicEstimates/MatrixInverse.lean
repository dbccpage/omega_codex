import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

theorem padicComplex_norm_finsetSum_le {ι : Type} (s : Finset ι) (f : ι → ℂ_[l]) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem matrixLe_mono {m n : Type} {A : Matrix m n ℂ_[l]} {a b : ℝ} (h : EntriesNormLe₁₆ A a) (hab : a ≤ b) :
    EntriesNormLe₁₆ A b := fun i j => (h i j).trans hab

theorem matrixLe_add {m n : Type} {A B : Matrix m n ℂ_[l]} {a : ℝ} (hA : EntriesNormLe₁₆ A a) (hB : EntriesNormLe₁₆ B a) :
    EntriesNormLe₁₆ (A + B) a := fun i j => by
  simp only [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem matrixLe_neg {m n : Type} {A : Matrix m n ℂ_[l]} {a : ℝ} (hA : EntriesNormLe₁₆ A a) :
    EntriesNormLe₁₆ (-A) a := fun i j => by simpa using hA i j

theorem matrixLe_sub {m n : Type} {A B : Matrix m n ℂ_[l]} {a : ℝ} (hA : EntriesNormLe₁₆ A a) (hB : EntriesNormLe₁₆ B a) :
    EntriesNormLe₁₆ (A - B) a := by
  rw [sub_eq_add_neg]; exact matrixLe_add hA (matrixLe_neg hB)

theorem nonneg_of_matrixLe {m n : Type} [Nonempty m] [Nonempty n] {A : Matrix m n ℂ_[l]} {a : ℝ}
    (h : EntriesNormLe₁₆ A a) : 0 ≤ a := (norm_nonneg _).trans (h (Classical.arbitrary _) (Classical.arbitrary _))

theorem matrixLe_mul {m n p : Type} [Fintype n] {A : Matrix m n ℂ_[l]} {B : Matrix n p ℂ_[l]}
    {a b : ℝ} (hA : EntriesNormLe₁₆ A a) (hB : EntriesNormLe₁₆ B b) (ha : 0 ≤ a) (hb : 0 ≤ b) : EntriesNormLe₁₆ (A * B) (a * b) := fun i j => by
  simp only [Matrix.mul_apply]
  refine padicComplex_norm_finsetSum_le _ _ (mul_nonneg ha hb) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha

theorem matrixLe_smul {m n : Type} {A : Matrix m n ℂ_[l]} {a : ℝ} (c : ℂ_[l]) (hA : EntriesNormLe₁₆ A a) :
    EntriesNormLe₁₆ (c • A) (‖c‖ * a) := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hA i j) (norm_nonneg _)

theorem matrixLe_one {n : Type} [DecidableEq n] : EntriesNormLe₁₆ (1 : Matrix n n ℂ_[l]) 1 := fun i j => by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem matrixLe_one_of_sub_one {n : Type} [DecidableEq n] {A : Matrix n n ℂ_[l]} {r : ℝ}
    (h : EntriesNormLe₁₆ (A - 1) r) (hr : r ≤ 1) : EntriesNormLe₁₆ A 1 := by
  have : A = (A - 1) + 1 := by abel
  rw [this]; exact matrixLe_add (matrixLe_mono h hr) matrixLe_one

theorem matrixLe_map {m n : Type} {A : Matrix m n ℂ_[l]} {a : ℝ} (σ : Au l) (hσ : Iso σ)
    (hA : EntriesNormLe₁₆ A a) : EntriesNormLe₁₆ (A.map σ) a := fun i j => by
  simp only [Matrix.map_apply]; rw [hσ]; exact hA i j


theorem norm_le_of_norm_mulVec_le {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ_[l]} {r : ℝ}
    (hA : EntriesNormLe₁₆ (A - 1) r) (hr : r < 1) (v : n → ℂ_[l]) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖(A *ᵥ v) i‖ ≤ c) : ∀ i, ‖v i‖ ≤ c := by
  intro i
  have : Nonempty n := ⟨i⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun j => ‖v j‖)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hA i i)
  have hv : v = A *ᵥ v - (A - 1) *ᵥ v := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have h1 : ‖((A - 1) *ᵥ v) i0‖ ≤ r * ‖v i0‖ := by
    simp only [Matrix.mulVec, dotProduct]
    refine padicComplex_norm_finsetSum_le _ _ (mul_nonneg hr0 (norm_nonneg _)) fun j _ => ?_
    rw [norm_mul]; exact mul_le_mul (hA i0 j) (hi0 j) (norm_nonneg _) hr0
  have h2 : ‖v i0‖ ≤ max c (r * ‖v i0‖) := by
    conv_lhs => rw [hv]
    simp only [Pi.sub_apply]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]; exact max_le_max (h i0) h1
  refine (hi0 i).trans ?_
  rcases le_max_iff.1 h2 with h3 | h3
  · exact h3
  · have : ‖v i0‖ ≤ 0 := by nlinarith [norm_nonneg (v i0)]
    exact this.trans hc

theorem isUnit_of_matrixLe_sub_one {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ_[l]} {r : ℝ}
    (hA : EntriesNormLe₁₆ (A - 1) r) (hr : r < 1) : IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : ∀ i, ‖(v - w) i‖ ≤ 0 := norm_le_of_norm_mulVec_le hA hr (v - w) le_rfl fun i => by
    rw [Matrix.mulVec_sub, hvw, sub_self]; simp
  funext i
  have := h0 i
  rw [Pi.sub_apply] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem matrixLe_inv_one {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ_[l]} {r : ℝ}
    (hA : EntriesNormLe₁₆ (A - 1) r) (hr : r < 1) : EntriesNormLe₁₆ A⁻¹ 1 := by
  intro i j
  have hu := isUnit_of_matrixLe_sub_one hA hr
  have e : A⁻¹ i j = (A⁻¹ *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [e]
  refine norm_le_of_norm_mulVec_le hA hr _ zero_le_one (fun k => ?_) i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).1 hu),
    Matrix.one_mulVec]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

theorem matrixLe_inv_sub_one {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ_[l]} {r : ℝ}
    (hA : EntriesNormLe₁₆ (A - 1) r) (hr : r < 1) : EntriesNormLe₁₆ (A⁻¹ - 1) r := by
  have hu := isUnit_of_matrixLe_sub_one hA hr
  by_cases hn : IsEmpty n
  · intro i; exact (hn.false i).elim
  rw [not_isEmpty_iff] at hn
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hA (Classical.arbitrary n) (Classical.arbitrary n))
  have e : A⁻¹ - 1 = A⁻¹ * (-(A - 1)) := by
    rw [mul_neg, Matrix.mul_sub, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).1 hu),
      Matrix.mul_one]; abel
  rw [e]
  simpa using matrixLe_mul (matrixLe_inv_one hA hr) (matrixLe_neg hA) zero_le_one hr0
