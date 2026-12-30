import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSimpArgs false
open MeasureTheory Matrix Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitInversionFormula
variable {K : Type} [Field K] {n : ℕ}
def B4 (A : Matrix (Fin n) (Fin n) K) (c r : Fin n → K) (d : K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  of (Fin.lastCases (Fin.lastCases d r) fun i => Fin.lastCases (c i) (A i))
variable {A A' : Matrix (Fin n) (Fin n) K} {c c' r r' : Fin n → K} {d d' : K}
@[simp] theorem borderedMatrix_last_last : B4 A c r d (Fin.last n) (Fin.last n) = d := by simp [B4]
@[simp] theorem borderedMatrix_last_castSucc (j : Fin n) : B4 A c r d (Fin.last n) j.castSucc = r j := by simp [B4]
@[simp] theorem borderedMatrix_castSucc_last (i : Fin n) : B4 A c r d i.castSucc (Fin.last n) = c i := by simp [B4]
@[simp] theorem borderedMatrix_castSucc_castSucc (i j : Fin n) : B4 A c r d i.castSucc j.castSucc = A i j := by simp [B4]
theorem exists_eq_borderedMatrix (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    ∃ A c r d, M = B4 A c r d :=
  ⟨of fun i j => M i.castSucc j.castSucc, fun i => M i.castSucc (Fin.last n), fun j => M (Fin.last n) j.castSucc,
    M (Fin.last n) (Fin.last n), by
    ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp⟩
theorem borderedMatrix_mul : B4 A c r d * B4 A' c' r' d' = B4 (A * A' + of fun i j => c i * r' j) (A *ᵥ c' + d' • c)
    (vecMul r A' + d • r') ((∑ k, r k * c' k) + d * d') := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
theorem borderedMatrix_mul_blockDiagonal : B4 A c r d * B4 A' 0 0 1 = B4 (A * A') c (vecMul r A') d := by
  rw [borderedMatrix_mul]; congr 1 <;> first | (ext i j; simp; done) | (ext i; simp; done) | simp
theorem d1_mul : B4 A 0 0 1 * B4 A' c' 0 1 = B4 (A * A') (A *ᵥ c') 0 1 := by
  rw [borderedMatrix_mul]; congr 1 <;> first | (ext i j; simp; done) | (ext i; simp; done) | simp
theorem borderedMatrix_eq_column_mul_blockDiagonal : B4 A c 0 1 = B4 1 c 0 1 * B4 A 0 0 1 := by
  rw [borderedMatrix_mul]; congr 1 <;> first | (ext i j; simp; done) | (ext i; simp; done) | simp
theorem d1_k (q : Matrix (Fin n) (Fin n) K) : B4 q 0 0 1 * B4 1 0 r d = B4 q 0 r d := by
  rw [borderedMatrix_mul]; congr 1 <;> first | (ext i j; simp; done) | (ext i; simp; done) | simp
theorem borderedMatrix_one : B4 (1 : Matrix (Fin n) (Fin n) K) 0 0 1 = 1 := by
  ext i j; refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [Matrix.one_apply, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
theorem d1_eq (h : Matrix (Fin n) (Fin n) K) : ArtinGalois.EllipticWhittakerLocal.QL.d1 h = B4 h 0 0 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [ArtinGalois.EllipticWhittakerLocal.QL.d1, Fin.ext_iff, Fin.val_last] <;> omega

def IsUpperUnitriangularMatrix₄ (M : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j, j ≤ i → M i j = (1 : Matrix (Fin n) (Fin n) K) i j
def su (M : Matrix (Fin n) (Fin n) K) : K := ∑ i, ∑ j, if i.val + 1 = j.val then M i j else 0
theorem IsUpperUnitriangularMatrix₄.one : IsUpperUnitriangularMatrix₄ (1 : Matrix (Fin n) (Fin n) K) := fun _ _ _ => rfl
theorem UT_B4_iff : IsUpperUnitriangularMatrix₄ (B4 A c r d) ↔ IsUpperUnitriangularMatrix₄ A ∧ r = 0 ∧ d = 1 := by
  constructor
  · refine fun h => ⟨fun i j e => ?_, funext fun j => ?_, ?_⟩
    · simpa [Matrix.one_apply] using h i.castSucc j.castSucc (by simpa using e)
    · simpa [Matrix.one_apply, (Fin.castSucc_lt_last j).ne'] using h (Fin.last n) j.castSucc (Fin.le_last _)
    · simpa using h (Fin.last n) (Fin.last n) le_rfl
  · rintro ⟨h, rfl, rfl⟩ i j e
    revert e
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro e
    · simp
    · simp [Matrix.one_apply, (Fin.castSucc_lt_last j').ne']
    · exact absurd e (not_le.2 (Fin.castSucc_lt_last i'))
    · simpa [Matrix.one_apply] using h i' j' (by simpa using e)
theorem su_B4_zero_column {A : Matrix (Fin n) (Fin n) K} {r : Fin n → K} :
    su (B4 A 0 r d) = su A := by
  simp [su, Fin.sum_univ_castSucc, Fin.val_last]
  refine Finset.sum_eq_zero fun j _ => if_neg ?_
  omega
theorem su_B4_eq_add_last {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {c r : Fin (n + 1) → K} :
    su (B4 A c r d) = su A + c (Fin.last n) := by
  have e1 : (∑ i : Fin (n + 1), if i.val = n then c i else 0) = c (Fin.last n) := by
    refine (Finset.sum_eq_single (Fin.last n) (fun i _ h => if_neg fun e => h (Fin.ext e)) (by simp)).trans ?_
    simp
  rw [su, su, Fin.sum_univ_castSucc (n := n + 1)]
  conv_lhs => arg 2; rw [Finset.sum_eq_zero fun j _ => if_neg (by have := j.isLt; simp [Fin.val_last]; omega)]
  rw [add_zero, ← e1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc (n := n + 1)]
  simp [Fin.val_last]

section top
variable [TopologicalSpace K]
theorem continuous_borderedMatrix {X : Type} [TopologicalSpace X] {a : X → Matrix (Fin n) (Fin n) K} {c r : X → Fin n → K} {d : X → K}
    (ha : Continuous a) (hc : Continuous c) (hr : Continuous r) (hd : Continuous d) :
    Continuous fun t => B4 (a t) (c t) (r t) (d t) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp <;> fun_prop
variable (χ : AddChar K Circle)
structure IsSmoothWhittakerOnMatrices (W : Matrix (Fin n) (Fin n) K → ℂ) : Prop where
  wl : ∀ A M, IsUpperUnitriangularMatrix₄ A → W (A * M) = (χ (su A) : ℂ) * W M
  sm : ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) K), ∀ M, ∀ k ∈ V, W (M * k) = W M
variable {χ}
theorem IsSmoothWhittakerOnMatrices.d1 {W : Matrix (Fin (n + 1)) (Fin (n + 1)) K → ℂ} (h : IsSmoothWhittakerOnMatrices χ W) : IsSmoothWhittakerOnMatrices χ fun M => W (B4 M 0 0 1) := by
  refine ⟨fun A M hA => ?_, ?_⟩
  · have := h.wl (B4 A 0 0 1) (B4 M 0 0 1) (UT_B4_iff.2 ⟨hA, rfl, rfl⟩)
    rw [su_B4_zero_column, d1_mul, Matrix.mulVec_zero] at this
    exact this
  · obtain ⟨V, hV, hk⟩ := h.sm
    refine ⟨(fun M => B4 M 0 0 1) ⁻¹' V, (continuous_borderedMatrix continuous_id continuous_const continuous_const
      continuous_const).continuousAt.preimage_mem_nhds (by simpa [borderedMatrix_one] using hV), fun M k e => ?_⟩
    have := hk (B4 M 0 0 1) _ e
    rwa [d1_mul, Matrix.mulVec_zero] at this
end top
end ArtinGaloisProofs.SplitInversionFormula
