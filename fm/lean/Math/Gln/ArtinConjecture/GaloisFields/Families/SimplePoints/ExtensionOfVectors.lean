import Gln.ArtinConjecture.GaloisFields.Families.RankConstancy.Statement
import Gln.ArtinConjecture.GaloisFields.Families.UnobstructedPoints.CohomologyOperators
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.MatrixOperators
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnobstructedDescent
open ArtinGalois.Fam ArtinGaloisProofs.f7_74 ArtinGaloisProofs.UnobstructedNeighbours

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {L L' : Type} [Field L] [Field L'] [Algebra L L']

abbrev ext' (L' : Type) [Field L'] [Algebra L L'] (y : bT D c →+* L) : bT D c →+* L' := (algebraMap L L').comp y

variable (y : bT D c →+* L)

theorem rankAtPoint_extendScalars (rk : ℕ → ℕ) : rankAtPoint (ext' L' y) rk = rankAtPoint y rk := by
  have h : ∀ r, (ext' L' y) (ind {n | rk n = r}) = 1 ↔ y (ind {n | rk n = r}) = 1 := fun r =>
    map_eq_one_iff (algebraMap L L') (algebraMap L L').injective
  simp only [rankAtPoint, h]

def cY (rk : ℕ → ℕ) : Fin (rankAtPoint (ext' L' y) rk) ≃ Fin (rankAtPoint y rk) := finCongr (rankAtPoint_extendScalars y rk)

variable {rk rk' : ℕ → ℕ}

def up (x : Fin (rankAtPoint y rk) → L) : Fin (rankAtPoint (ext' L' y) rk) → L' := fun a => algebraMap L L' (x (cY y rk a))

def dn (π : L' →ₗ[L] L) (x : Fin (rankAtPoint (ext' L' y) rk) → L') : Fin (rankAtPoint y rk) → L := fun a => π (x ((cY y rk).symm a))

def MatrixExtendScalars (M : Matrix (Fin (rankAtPoint y rk')) (Fin (rankAtPoint y rk)) L) :
    Matrix (Fin (rankAtPoint (ext' L' y) rk')) (Fin (rankAtPoint (ext' L' y) rk)) L' :=
  (M.map (algebraMap L L')).submatrix (cY y rk') (cY y rk)

def MatrixDescendByForm (π : L' →ₗ[L] L) (M : Matrix (Fin (rankAtPoint (ext' L' y) rk')) (Fin (rankAtPoint (ext' L' y) rk)) L') :
    Matrix (Fin (rankAtPoint y rk')) (Fin (rankAtPoint y rk)) L :=
  fun a b => π (M ((cY y rk').symm a) ((cY y rk).symm b))

theorem matY_extendScalars (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint (ext' L' y) M = MatrixExtendScalars y (matrixFamilyAtPoint y M) := rfl

theorem pi_mul (π : L' →ₗ[L] L) (a : L) (z : L') : π (algebraMap L L' a * z) = a * π z := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem pi_mul' (π : L' →ₗ[L] L) (a : L) (z : L') : π (z * algebraMap L L' a) = π z * a := by
  rw [mul_comm, pi_mul, mul_comm]

theorem Mu_up (M : Matrix (Fin (rankAtPoint y rk')) (Fin (rankAtPoint y rk)) L) (x : Fin (rankAtPoint y rk) → L) :
    MatrixExtendScalars (L' := L') y M *ᵥ up y x = up y (M *ᵥ x) := by
  funext a
  show ∑ b, algebraMap L L' (M (cY y rk' a) (cY y rk b)) * algebraMap L L' (x (cY y rk b)) =
    algebraMap L L' (∑ b, M (cY y rk' a) b * x b)
  rw [map_sum]
  exact Fintype.sum_equiv (cY y rk) _ _ fun b => (map_mul _ _ _).symm

theorem dn_Mu (π : L' →ₗ[L] L) (M : Matrix (Fin (rankAtPoint y rk')) (Fin (rankAtPoint y rk)) L)
    (x : Fin (rankAtPoint (ext' L' y) rk) → L') : dn y π (MatrixExtendScalars y M *ᵥ x) = M *ᵥ dn y π x := by
  funext a
  show π (∑ b, algebraMap L L' (M (cY y rk' ((cY y rk').symm a)) (cY y rk b)) * x b) =
    ∑ b, M a b * π (x ((cY y rk).symm b))
  rw [map_sum]
  refine Fintype.sum_equiv (cY y rk) _ _ fun b => ?_
  rw [pi_mul, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem dn_mul_up (π : L' →ₗ[L] L) (M : Matrix (Fin (rankAtPoint (ext' L' y) rk')) (Fin (rankAtPoint (ext' L' y) rk)) L')
    (x : Fin (rankAtPoint y rk) → L) : dn y π (M *ᵥ up y x) = MatrixDescendByForm y π M *ᵥ x := by
  funext a
  show π (∑ b, M ((cY y rk').symm a) b * algebraMap L L' (x (cY y rk b))) =
    ∑ b, π (M ((cY y rk').symm a) ((cY y rk).symm b)) * x b
  rw [map_sum]
  refine Fintype.sum_equiv (cY y rk) _ _ fun b => ?_
  rw [pi_mul', Equiv.symm_apply_apply]

theorem dn_up (π : L' →ₗ[L] L) (hπ : π 1 = 1) (x : Fin (rankAtPoint y rk) → L) : dn y π (up y x) = x := by
  funext a
  show π (algebraMap L L' (x (cY y rk ((cY y rk).symm a)))) = x a
  rw [Equiv.apply_symm_apply, Algebra.algebraMap_eq_smul_one, map_smul, hπ, smul_eq_mul, mul_one]

theorem dn_sub (π : L' →ₗ[L] L) (u v : Fin (rankAtPoint (ext' L' y) rk) → L') :
    dn y π (u - v) = dn y π u - dn y π v := by
  funext a
  simp [dn, map_sub]

theorem Md_map_add (π : L' →ₗ[L] L) (M N : Matrix (Fin (rankAtPoint (ext' L' y) rk')) (Fin (rankAtPoint (ext' L' y) rk)) L') :
    MatrixDescendByForm y π (M + N) = MatrixDescendByForm y π M + MatrixDescendByForm y π N := by
  ext a b
  simp [MatrixDescendByForm, map_add]

theorem Md_map_zero (π : L' →ₗ[L] L) :
    MatrixDescendByForm y π (0 : Matrix (Fin (rankAtPoint (ext' L' y) rk')) (Fin (rankAtPoint (ext' L' y) rk)) L') = 0 := by
  ext a b
  simp [MatrixDescendByForm]

theorem Md_smul_Mu_eq_smul (π : L' →ₗ[L] L) (a : L') (M : Matrix (Fin (rankAtPoint y rk')) (Fin (rankAtPoint y rk)) L) :
    MatrixDescendByForm y π (a • MatrixExtendScalars y M) = π a • M := by
  ext i j
  show π (a * algebraMap L L' (M (cY y rk' ((cY y rk').symm i)) (cY y rk ((cY y rk).symm j)))) = π a * M i j
  rw [pi_mul', Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem Mu_one : MatrixExtendScalars (L' := L') y (1 : Matrix (Fin (rankAtPoint y rk)) (Fin (rankAtPoint y rk)) L) = 1 := by
  rw [MatrixExtendScalars, Matrix.map_one _ (map_zero _) (map_one _), Matrix.submatrix_one_equiv]

theorem Mu_mul {rk'' : ℕ → ℕ} (M : Matrix (Fin (rankAtPoint y rk'')) (Fin (rankAtPoint y rk')) L)
    (N : Matrix (Fin (rankAtPoint y rk')) (Fin (rankAtPoint y rk)) L) : MatrixExtendScalars (L' := L') y (M * N) = MatrixExtendScalars y M * MatrixExtendScalars y N := by
  rw [MatrixExtendScalars, MatrixExtendScalars, MatrixExtendScalars, Matrix.map_mul]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem Mu_sub (M N : Matrix (Fin (rankAtPoint y rk')) (Fin (rankAtPoint y rk)) L) :
    MatrixExtendScalars (L' := L') y (M - N) = MatrixExtendScalars y M - MatrixExtendScalars y N := by
  ext i j
  simp [MatrixExtendScalars]

theorem Mu_smul (a : L) (M : Matrix (Fin (rankAtPoint y rk')) (Fin (rankAtPoint y rk)) L) :
    MatrixExtendScalars (L' := L') y (a • M) = algebraMap L L' a • MatrixExtendScalars y M := by
  ext i j
  simp [MatrixExtendScalars]

theorem Mu_pow (M : Matrix (Fin (rankAtPoint y rk)) (Fin (rankAtPoint y rk)) L) :
    ∀ k : ℕ, MatrixExtendScalars (L' := L') y (M ^ k) = MatrixExtendScalars y M ^ k
  | 0 => by rw [pow_zero, pow_zero, Mu_one]
  | k + 1 => by rw [pow_succ, pow_succ, Mu_mul, Mu_pow M k]; rfl

theorem decomp (x : Fin (rankAtPoint (ext' L' y) rk) → L') (P : Submodule L' (Fin (rankAtPoint (ext' L' y) rk) → L'))
    (h : ∀ π : L' →ₗ[L] L, up y (dn y π x) ∈ P) : x ∈ P := by
  let e := Module.Basis.ofVectorSpace L L'
  let S := Finset.univ.biUnion fun i => (e.repr (x i)).support
  have hsum : x = ∑ α ∈ S, e α • up y (dn y (e.coord α) x) := by
    funext i
    rw [Finset.sum_apply]
    have h1 : (e.repr (x i)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun i => (e.repr (x i)).support) (Finset.mem_univ i)
    conv_lhs => rw [← e.linearCombination_repr (x i)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h1 _ (by simp)]
    refine Finset.sum_congr rfl fun α _ => ?_
    show (e.repr (x i)) α • e α = e α * algebraMap L L' ((e.repr (x ((cY y rk).symm (cY y rk i)))) α)
    rw [Equiv.symm_apply_apply, Algebra.smul_def, mul_comm]
  rw [hsum]
  exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (h _)

theorem exists_pi : ∃ π : L' →ₗ[L] L, π 1 = 1 := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L L')
    (LinearMap.ker_eq_bot.2 (algebraMap L L').injective)
  refine ⟨π, ?_⟩
  have := LinearMap.congr_fun hπ 1
  rwa [LinearMap.comp_apply, Algebra.linearMap_apply, map_one] at this

variable {y} {C : Cx D c H}

theorem pointCondition_of (hC : C.FamilyComplexHypotheses) (y : bT D c →+* L) : RanksAttained y C := by
  obtain ⟨R, hR⟩ := hC.rankBounded
  exact fun i => ArtinGaloisProofs.CochainHomotopyLifting.rankAtPoint_spec y _ (R := R i) fun n => hR n i

variable {i : ℕ}

theorem up_zero : up (L' := L') y (0 : Fin (rankAtPoint y rk) → L) = 0 := by
  funext a
  simp [up]

theorem dn_zero (π : L' →ₗ[L] L) : dn y π (0 : Fin (rankAtPoint (ext' L' y) rk) → L') = 0 := by
  funext a
  simp [dn]

theorem up_mem_coboundaries {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.Bc y i) :
    up y x ∈ C.Bc (ext' L' y) i := by
  cases i with
  | zero =>
    obtain rfl : x = 0 := hx
    rw [up_zero]
    exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨z, rfl⟩ := hx
    exact ⟨up y z, Mu_up y (matrixFamilyAtPoint y fun n => C.d n j) z⟩

theorem dn_mem_coboundaries (π : L' →ₗ[L] L) {x : Fin (rankAtPoint (ext' L' y) fun n => C.rk n i) → L'}
    (hx : x ∈ C.Bc (ext' L' y) i) : dn y π x ∈ C.Bc y i := by
  cases i with
  | zero =>
    obtain rfl : x = 0 := hx
    rw [dn_zero]
    exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨z, rfl⟩ := hx
    exact ⟨dn y π z, (dn_Mu y π (matrixFamilyAtPoint y fun n => C.d n j) z).symm⟩

theorem up_not_mem_coboundaries {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∉ C.Bc y i) :
    up y x ∉ C.Bc (ext' L' y) i := by
  obtain ⟨π, hπ⟩ := exists_pi (L := L) (L' := L')
  intro h
  apply hx
  have := dn_mem_coboundaries π h
  rwa [dn_up y π hπ] at this

theorem exists_dn {x : Fin (rankAtPoint (ext' L' y) fun n => C.rk n i) → L'} (hx : x ∉ C.Bc (ext' L' y) i) :
    ∃ π : L' →ₗ[L] L, dn y π x ∉ C.Bc y i := by
  by_contra h
  push Not at h
  exact hx (decomp y x _ fun π => up_mem_coboundaries (h π))

theorem tY_ext_sub_smul_eq_Mu (t : bT D c) :
    tY C (ext' L' y) t i - ext' L' y t • (1 : DegreeSquareMatrix C (ext' L' y) i) = MatrixExtendScalars y (tY C y t i - y t • (1 : DegreeSquareMatrix C y i)) := by
  rw [Mu_sub, Mu_smul, Mu_one]
  rfl

theorem up_GE {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint y i) : up y x ∈ C.GeneralizedEigenvectorsAtPoint (ext' L' y) i := by
  refine ⟨?_, fun t => ?_⟩
  · have h : matrixFamilyAtPoint y (fun n => C.d n i) *ᵥ x = 0 := hx.1
    show matrixFamilyAtPoint (ext' L' y) (fun n => C.d n i) *ᵥ up y x = 0
    rw [matY_extendScalars, Mu_up, h, up_zero]
  · obtain ⟨k, hk⟩ := hx.2 t
    refine ⟨k, ?_⟩
    show (tY C (ext' L' y) t i - ext' L' y t • (1 : DegreeSquareMatrix C (ext' L' y) i)) ^ k *ᵥ up y x ∈ C.Bc (ext' L' y) i
    rw [tY_ext_sub_smul_eq_Mu, ← Mu_pow, Mu_up]
    exact up_mem_coboundaries hk

theorem dn_GE (π : L' →ₗ[L] L) {x : Fin (rankAtPoint (ext' L' y) fun n => C.rk n i) → L'}
    (hx : x ∈ C.GeneralizedEigenvectorsAtPoint (ext' L' y) i) : dn y π x ∈ C.GeneralizedEigenvectorsAtPoint y i := by
  refine ⟨?_, fun t => ?_⟩
  · have h : matrixFamilyAtPoint (ext' L' y) (fun n => C.d n i) *ᵥ x = 0 := hx.1
    show matrixFamilyAtPoint y (fun n => C.d n i) *ᵥ dn y π x = 0
    rw [← dn_Mu, ← matY_extendScalars, h, dn_zero]
  · obtain ⟨k, hk⟩ := hx.2 t
    refine ⟨k, ?_⟩
    have hk' : (tY C (ext' L' y) t i - ext' L' y t • (1 : DegreeSquareMatrix C (ext' L' y) i)) ^ k *ᵥ x ∈ C.Bc (ext' L' y) i := hk
    rw [tY_ext_sub_smul_eq_Mu, ← Mu_pow] at hk'
    have := dn_mem_coboundaries π hk'
    rwa [dn_Mu] at this

def gs (hR : RanksAttained y C) (i : ℕ) : Submodule L (Fin (rankAtPoint y fun n => C.rk n i) → L) where
  carrier := {x | x ∈ C.GeneralizedEigenvectorsAtPoint y i}
  zero_mem' := mem_genEigen_of_mem_boundaries₂ hR (Submodule.zero_mem _)
  add_mem' {u v} hu hv := by
    refine ⟨(C.CyclesAtPoint y i).add_mem hu.1 hv.1, fun t => ?_⟩
    obtain ⟨k, hk⟩ := hu.2 t
    obtain ⟨l, hl⟩ := hv.2 t
    refine ⟨k + l, ?_⟩
    show (tY C y t i - y t • (1 : DegreeSquareMatrix C y i)) ^ (k + l) *ᵥ (u + v) ∈ C.Bc y i
    rw [mulVec_add]
    refine (C.Bc y i).add_mem ?_ ?_
    · rw [add_comm k l, pow_add, ← mulVec_mulVec]
      exact (((preservesCycles_heckeOperator hR t i).sub_smul_one_preserves (y t)).pow l).2 _ hk
    · rw [pow_add, ← mulVec_mulVec]
      exact (((preservesCycles_heckeOperator hR t i).sub_smul_one_preserves (y t)).pow k).2 _ hl
  smul_mem' a x hx := by
    refine ⟨(C.CyclesAtPoint y i).smul_mem a hx.1, fun t => ?_⟩
    obtain ⟨k, hk⟩ := hx.2 t
    refine ⟨k, ?_⟩
    show (tY C y t i - y t • (1 : DegreeSquareMatrix C y i)) ^ k *ᵥ (a • x) ∈ C.Bc y i
    rw [mulVec_smul]
    exact (C.Bc y i).smul_mem a hk

end ArtinGaloisProofs.UnobstructedDescent
end
