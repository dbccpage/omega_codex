import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.SquareZeroUnipotents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SupportCuttingStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis

section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ} (j : ℕ)

def SingleRowTailMatrix (z : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K := of fun a b => if a.val + 1 = j ∧ j ≤ b.val then z b else 0
def LowerRowMatrix₂ (w : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K := of fun a b => if a.val = j ∧ b.val < j then w b else 0

theorem Nz_mul (z z' : Fin (n + 1) → K) : SingleRowTailMatrix j z * SingleRowTailMatrix j z' = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [SingleRowTailMatrix, of_apply]
  by_cases h : a.val + 1 = j ∧ j ≤ c.val
  · have : ¬ (c.val + 1 = j ∧ j ≤ b.val) := by omega
    simp [this]
  · simp [h]

theorem Lm_mul (z z' : Fin (n + 1) → K) : LowerRowMatrix₂ j z * LowerRowMatrix₂ j z' = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [LowerRowMatrix₂, of_apply]
  by_cases h : a.val = j ∧ c.val < j
  · have : ¬ (c.val = j ∧ b.val < j) := by omega
    simp [this]
  · simp [h]

def Y (z : Fin (n + 1) → K) : GL (Fin (n + 1)) K := un (SingleRowTailMatrix j z) (Nz_mul j z z)
def Lo (z : Fin (n + 1) → K) : GL (Fin (n + 1)) K := un (LowerRowMatrix₂ j z) (Lm_mul j z z)

theorem Y_val (z : Fin (n + 1) → K) (a b) : (Y j z).val a b = (if a = b then 1 else 0) + if a.val + 1 = j ∧ j ≤ b.val then z b else 0 := by
  show (1 + SingleRowTailMatrix j z) a b = _
  rw [Matrix.add_apply, Matrix.one_apply]; rfl

theorem Y_add (z z' : Fin (n + 1) → K) : Y j (z + z') = Y j z * Y j z' := by
  apply Units.ext
  show 1 + SingleRowTailMatrix j (z + z') = (1 + SingleRowTailMatrix j z) * (1 + SingleRowTailMatrix j z')
  have e : SingleRowTailMatrix j (z + z') = SingleRowTailMatrix j z + SingleRowTailMatrix j z' := by
    ext a b
    simp only [SingleRowTailMatrix, of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  rw [add_mul, mul_add, mul_add, Nz_mul, e]
  simp only [mul_one, one_mul, add_zero]; abel

theorem Nz_bd (z : Fin (n + 1) → K) (A : ℝ) (hA : 0 ≤ A) (hz : ∀ b, ‖z b‖ ≤ A) (a b) : ‖SingleRowTailMatrix j z a b‖ ≤ A := by
  simp only [SingleRowTailMatrix, of_apply]; split_ifs
  · exact hz b
  · simpa using hA

theorem Lm_bd (z : Fin (n + 1) → K) (A : ℝ) (hA : 0 ≤ A) (hz : ∀ b, ‖z b‖ ≤ A) (a b) : ‖LowerRowMatrix₂ j z a b‖ ≤ A := by
  simp only [LowerRowMatrix₂, of_apply]; split_ifs
  · exact hz b
  · simpa using hA

theorem mul_Y (hj0 : 0 < j) (hj : j - 1 < n + 1) (g : GL (Fin (n + 1)) K) (z : Fin (n + 1) → K) (a b) :
    (g * Y j z).val a b = g.val a b + if j ≤ b.val then g.val a ⟨j - 1, hj⟩ * z b else 0 := by
  show (g.val * (1 + SingleRowTailMatrix j z)) a b = _
  rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single (⟨j - 1, hj⟩ : Fin (n + 1))]
  · have : j - 1 + 1 = j := by omega
    simp [SingleRowTailMatrix, this]
  · intro c _ hc
    have : ¬ (c.val + 1 = j ∧ j ≤ b.val) := fun h => hc (by ext; simp; omega)
    simp [SingleRowTailMatrix, this]
  · simp

theorem mul_Lo (hj : j < n + 1) (g : GL (Fin (n + 1)) K) (z : Fin (n + 1) → K) (a b) :
    (g * Lo j z).val a b = g.val a b + if b.val < j then g.val a ⟨j, hj⟩ * z b else 0 := by
  show (g.val * (1 + LowerRowMatrix₂ j z)) a b = _
  rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single (⟨j, hj⟩ : Fin (n + 1))]
  · simp [LowerRowMatrix₂]
  · intro c _ hc
    have : ¬ (c.val = j ∧ b.val < j) := fun h => hc (by ext; simp; omega)
    simp [LowerRowMatrix₂, this]
  · simp

theorem sup_Y (hj0 : 0 < j) (hj : j < n + 1) (z : Fin (n + 1) → K) : SymmetricFunctions.sup 0 (Y j z) = z ⟨j, hj⟩ := by
  unfold SymmetricFunctions.sup
  rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin (n + 1)), Finset.sum_eq_single (⟨j, hj⟩ : Fin (n + 1))]
  · have h1 : j - 1 + 1 = j := by omega
    have h2 : (⟨j - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨j, hj⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp [Y_val, h1, h2]
  · intro b _ hb
    have : ¬ (j - 1 + 1 = b.val) := fun h => hb (by ext; simp; omega)
    simp [this]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h : a.val + 1 = b.val
    · have h1 : a ≠ b := by intro e; rw [e] at h; omega
      have h2 : ¬ (a.val + 1 = j ∧ j ≤ b.val) := fun h => ha (by ext; simp; omega)
      simp [Y_val, h1, h2]
    · simp [h]
  · simp

theorem Y_uni (z : Fin (n + 1) → K) : Uni (Y j z) := by
  intro a b hab
  have : ¬ (a.val + 1 = j ∧ j ≤ b.val) := by have : b.val ≤ a.val := hab; omega
  rw [Y_val]; simp [this]

theorem conj_bd {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (hM : M * M = 0) (X : GL (Fin N) K) (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hMb : ∀ a b, ‖M a b‖ ≤ A)
    (hX : ∀ a b, ‖(X.val - 1) a b‖ ≤ δ) (a b) : ‖(((un M hM)⁻¹ * X * un M hM).val - 1) a b‖ ≤ A * δ * A := by
  have e : ((un M hM)⁻¹ * X * un M hM).val - 1 = (1 - M) * (X.val - 1) * (1 + M) := by
    show (1 - M) * X.val * (1 + M) - 1 = _
    have : (1 - M) * (1 + M) = 1 := by rw [sub_mul, mul_add, mul_add, hM]; simp
    rw [mul_sub (1 - M), mul_one, sub_mul _ _ (1 + M), this]
  rw [e]
  have h0 : (0 : ℝ) ≤ A := by linarith
  refine mul_bd _ _ _ _ (by positivity) h0 (mul_bd _ _ _ _ h0 hδ (fun a b => ?_) hX) (fun a b => ?_) a b
  · exact sub_bd _ _ _ ((one_bd a b).trans hA) (hMb a b)
  · exact add_bd _ _ _ ((one_bd a b).trans hA) (hMb a b)
end

end GeneralLinearForms.Proofs₂.SupportCuttingStep
