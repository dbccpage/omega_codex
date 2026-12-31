import Gln.Functoriality.SmallRank.TraceFormula.SlopeMatrices.UltrametricLinearAlgebra
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
open scoped Matrix
open Matrix UnitarySimilitudeShimura.B1
noncomputable section
namespace UnitarySimilitudeShimura.ParahoricSlopeMatrices
section
variable {F : Type} [Field F] {n : ℕ}

def cut (x : Fin (n + 1) → F) : Fin (n + 1) → F := fun j => if j = 0 then 0 else x j
@[simp] theorem cut_zero (x : Fin (n + 1) → F) : cut x 0 = 0 := if_pos rfl
theorem cut_ne (x : Fin (n + 1) → F) {j : Fin (n + 1)} (h : j ≠ 0) : cut x j = x j := if_neg h

def FirstRowUnipotentMatrix (y : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  1 + of fun i j => if i = 0 then y j else 0

theorem Un_apply_eq_one_add_ite (y : Fin (n + 1) → F) (i j : Fin (n + 1)) :
    FirstRowUnipotentMatrix y i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j + if i = 0 then y j else 0 := rfl

theorem mul_firstRowUnipotent_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (y : Fin (n + 1) → F) (i j : Fin (n + 1)) :
    (M * FirstRowUnipotentMatrix y) i j = M i j + M i 0 * y j := by
  rw [FirstRowUnipotentMatrix, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, mul_apply, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem Un_mul_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (y : Fin (n + 1) → F) (i j : Fin (n + 1)) :
    (FirstRowUnipotentMatrix y * M) i j = M i j + if i = 0 then (y ᵥ* M) j else 0 := by
  rw [FirstRowUnipotentMatrix, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, mul_apply]
  congr 1
  by_cases h : i = 0
  · simp [h, vecMul, dotProduct]
  · simp [h]

theorem Un_mul_Un_eq_Un_add (y z : Fin (n + 1) → F) (hz : y 0 = 0) : FirstRowUnipotentMatrix y * FirstRowUnipotentMatrix z = FirstRowUnipotentMatrix (y + z) := by
  ext i j
  rw [mul_firstRowUnipotent_apply, Un_apply_eq_one_add_ite, Un_apply_eq_one_add_ite, Un_apply_eq_one_add_ite]
  by_cases h : i = 0
  · subst h; simp [hz, add_assoc]
  · simp [h, one_apply_ne h]

theorem firstRowUnipotent_zero : FirstRowUnipotentMatrix (0 : Fin (n + 1) → F) = 1 := by
  ext i j; rw [Un_apply_eq_one_add_ite]; simp

def uG (y : Fin (n + 1) → F) (h : y 0 = 0) : GL (Fin (n + 1)) F :=
  ⟨FirstRowUnipotentMatrix y, FirstRowUnipotentMatrix (-y), by rw [Un_mul_Un_eq_Un_add _ _ h, add_neg_cancel, firstRowUnipotent_zero],
    by rw [Un_mul_Un_eq_Un_add _ _ (by simp [h]), neg_add_cancel, firstRowUnipotent_zero]⟩

theorem firstRowUnipotentUnit_val (y : Fin (n + 1) → F) (h : y 0 = 0) : (uG y h).val = FirstRowUnipotentMatrix y := rfl
theorem firstRowUnipotentUnit_inv_val (y : Fin (n + 1) → F) (h : y 0 = 0) : ((uG y h)⁻¹).val = FirstRowUnipotentMatrix (-y) := rfl

theorem row_mul (A X : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hA : ∀ k, k ≠ 0 → A 0 k = 0) (j : Fin (n + 1)) :
    (A * X) 0 j = A 0 0 * X 0 j := by
  rw [mul_apply, Finset.sum_eq_single 0 (fun b _ hb => by rw [hA b hb, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]

theorem col_mul (A X : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hA : IsBlockUpperTriangular₅ A) (i : Fin (n + 1)) :
    (X * A) i 0 = X i 0 * A 0 0 := by
  rw [mul_apply, Finset.sum_eq_single 0 (fun b _ hb => by rw [hA b hb, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]

theorem row_cut (A X : Matrix (Fin (n + 1)) (Fin (n + 1)) F) {j : Fin (n + 1)} (hA : A 0 j = 0) :
    (X * A) 0 j = (cut (X 0) ᵥ* A) j := by
  rw [mul_apply, vecMul, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · subst hk; simp [hA]
  · rw [cut_ne _ hk]

theorem col_cut (A X : Matrix (Fin (n + 1)) (Fin (n + 1)) F) {i : Fin (n + 1)} (hA : A i 0 = 0) :
    (A * X) i 0 = (A *ᵥ cut (fun i => X i 0)) i := by
  rw [mul_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · subst hk; simp [hA]
  · rw [cut_ne _ hk]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem blockDiagonal_of_intertwines_dominant_corner (c m m' : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hm : IsBlockDiagonal₂ m) (hm' : IsBlockDiagonal₂ m')
    (hs : ∀ i j, i ≠ 0 → j ≠ 0 → v (m i j) < v (m 0 0)) (hs' : ∀ i j, i ≠ 0 → j ≠ 0 → v (m' i j) < v (m' 0 0))
    (h0 : c 0 0 ≠ 0) (e : c * m = m' * c) : IsBlockDiagonal₂ c := by
  have e00 : c 0 0 * m 0 0 = m' 0 0 * c 0 0 := by
    have := congrFun (congrFun e 0) 0
    rwa [col_mul _ _ hm.1, row_mul _ _ hm'.2] at this
  have ht : m 0 0 = m' 0 0 := by
    apply mul_left_cancel₀ h0; rw [e00, mul_comm]
  have hrow : cut (c 0) = 0 := by
    refine UltrametricSlopeMatrices.no_eig' v m (m 0 0) hs _ (cut_zero _) fun j hj => ?_
    have := congrFun (congrFun e 0) j
    rw [row_cut _ _ (hm.2 j hj), row_mul _ _ hm'.2, ← ht] at this
    rw [cut_ne _ hj]; exact this
  have hcol : cut (fun i => c i 0) = 0 := by
    refine UltrametricSlopeMatrices.no_eig v m' (m 0 0) (fun i j hi hj => ht ▸ hs' i j hi hj) _ (cut_zero _) fun i hi => ?_
    have := congrFun (congrFun e i) 0
    rw [col_mul _ _ hm.1, col_cut _ _ (hm'.1 i hi)] at this
    rw [cut_ne _ hi, ← this, mul_comm]
  exact ⟨fun i hi => by have := congrFun hcol i; rwa [cut_ne _ hi] at this,
    fun j hj => by have := congrFun hrow j; rwa [cut_ne _ hj] at this⟩

theorem corner_eq_one_and_blockDiagonal_of_mul_eq (m δ r : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hm : IsBlockUpperTriangular₅ m) (hδ : IsBlockDiagonal₂ δ) (hr : IsBlockDiagonal₂ r)
    (hs : ∀ i j, i ≠ 0 → j ≠ 0 → v (δ i j) < v (δ 0 0)) (hr1 : ∀ i j, i ≠ 0 → j ≠ 0 → r i j = if i = j then 1 else 0)
    (h0 : m 0 0 ≠ 0) (hδ0 : δ 0 0 ≠ 0) (e : m * δ * r = δ * m) : r 0 0 = 1 ∧ IsBlockDiagonal₂ m := by
  have e00 : m 0 0 * δ 0 0 * r 0 0 = δ 0 0 * m 0 0 := by
    have := congrFun (congrFun e 0) 0
    rwa [col_mul _ _ hr.1, col_mul _ _ hδ.1, col_mul _ _ hm] at this
  have hr0 : r 0 0 = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero h0 hδ0); rw [e00, mul_one, mul_comm]
  refine ⟨hr0, hm, ?_⟩
  have hrow : cut (m 0) = 0 := by
    refine UltrametricSlopeMatrices.no_eig' v δ (δ 0 0) hs _ (cut_zero _) fun j hj => ?_
    have := congrFun (congrFun e 0) j
    have h1 : (m * δ * r) 0 j = (m * δ) 0 j := by
      rw [mul_apply, Finset.sum_eq_single j (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)]
      · rw [hr1 j j hj hj, if_pos rfl, mul_one]
      · by_cases hb0 : b = 0
        · subst hb0; rw [hr.2 j hj, mul_zero]
        · rw [hr1 b j hb0 hj, if_neg hb, mul_zero]
    rw [h1, row_cut _ _ (hδ.2 j hj), row_mul _ _ hδ.2] at this
    rw [cut_ne _ hj]; exact this
  exact fun j hj => by have := congrFun hrow j; rwa [cut_ne _ hj] at this

theorem solve (D : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (hs : ∀ i j, i ≠ 0 → j ≠ 0 → v (D i j) < v (D 0 0)) (r : Fin (n + 1) → F) :
    ∃ y : Fin (n + 1) → F, y 0 = 0 ∧ ∀ j, j ≠ 0 → (y ᵥ* D) j - D 0 0 * y j = r j := by
  classical
  let L : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1) → F) :=
    { toFun := fun y j => if j = 0 then y 0 else (y ᵥ* D) j - D 0 0 * y j
      map_add' := fun a b => by
        ext j; by_cases h : j = 0
        · simp [h]
        · simp [h, add_vecMul, mul_add]; ring
      map_smul' := fun c a => by
        ext j; by_cases h : j = 0
        · simp [h]
        · simp [h, smul_vecMul, mul_sub]; ring }
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h0 : y 0 = 0 := by simpa [L] using congrFun hy 0
    refine UltrametricSlopeMatrices.no_eig' v D (D 0 0) hs y h0 fun j hj => ?_
    have := congrFun hy j
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, if_neg hj, Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.1 hL) (cut r)
  refine ⟨y, ?_, fun j hj => ?_⟩
  · simpa [L] using congrFun hy 0
  · have := congrFun hy j
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, if_neg hj, cut_ne _ hj] at this
    exact this
end
end UnitarySimilitudeShimura.ParahoricSlopeMatrices
