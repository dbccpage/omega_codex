import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.MirabolicCosets
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem pm_eq_mirabolicSubgroup : MirabolicSubgroup₃ k K = MirabolicSubgroup k K := by
  rw [← Subgroup.closure_eq (MirabolicSubgroup k K)]
  exact congrArg _ (Set.ext fun γ => mir_iff_vecMul_lastRowVector γ)

def LastColumnUnipotent (u : PlaceIndexedVector ka K (Fin k)) : Fam ka K (k + 1) := fun V => BlockUpperTriangularGL 1 (Matrix.of fun i (_ : Fin 1) => u i V) 1
def LastColumnIndex (i : Fin k) : Fin (k + 1) × Fin (k + 1) := (Fin.castAdd 1 i, Fin.natAdd k 0)
def TruncatedRowIndex (p : Fin (k + 1 + 1) × Fin (k + 1 + 1)) : Fin (k + 1) := ⟨min p.1 k, by omega⟩

theorem truncatedRowIndex_lastColumnIndex (i : Fin (k + 1)) : TruncatedRowIndex (LastColumnIndex i) = i := by
  ext; simp [TruncatedRowIndex, LastColumnIndex]; omega

theorem uj_eq_lastColumnUnipotent (w : PlaceIndexedVector ka K (Fin (k + 1) × Fin (k + 1))) : uj k w = LastColumnUnipotent fun i => w (LastColumnIndex i) := by
  funext V
  ext s t
  refine Eq.trans ?_ (congrFun₂ blockUpperTriangularGL_val s t).symm
  refine Fin.addCases (fun s => ?_) (fun s => ?_) s <;> refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd] <;>
    simp [uj_val_eq_one_add_upperRightAdelicMatrix, UpperRightAdelicMatrix, LastColumnIndex, Matrix.one_apply, Fin.ext_iff]
  · rw [if_neg (by omega), Subsingleton.elim t 0]; simp
  · omega

theorem lastColumnUnipotent_eq_uj_succ (u : PlaceIndexedVector ka K (Fin (k + 1))) : LastColumnUnipotent u = uj (k + 1) fun p => u (TruncatedRowIndex p) := by
  rw [uj_eq_lastColumnUnipotent]; simp only [truncatedRowIndex_lastColumnIndex]

theorem lastColumnUnipotent_add (u v : PlaceIndexedVector ka K (Fin (k + 1))) : LastColumnUnipotent (u + v) = LastColumnUnipotent u * LastColumnUnipotent v := by
  simp only [lastColumnUnipotent_eq_uj_succ, ← uj_add₂]; rfl

theorem lastColumnUnipotent_zero : LastColumnUnipotent (0 : PlaceIndexedVector ka K (Fin k)) = 1 := funext fun _ => blockUpperTriangularGL_one

theorem lastColumnUnipotent_mul_const_block (γ : GL (Fin k) K) (u : PlaceIndexedVector ka K (Fin k)) :
    LastColumnUnipotent (fun i V => ∑ j, γ.val i j * u j V) * cst (BlockUpperTriangularGL γ 0 1) = cst (BlockUpperTriangularGL γ 0 1) * LastColumnUnipotent u := by
  funext V
  simp only [Pi.mul_apply, LastColumnUnipotent, cst, blockUpperTriangularGL_mul]
  congr 1
  · simp
  · simp only [Units.val_one, Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero]
    ext; simp [Matrix.mul_apply]

theorem blockUpperTriangularGL_zero_one_mem_pm (γ : GL (Fin k) K) : BlockUpperTriangularGL γ 0 (1 : GL (Fin 1) K) ∈ MirabolicSubgroup₃ k K := Subgroup.subset_closure fun t => by
  rw [blockUpperTriangularGL_val, show Fin.last k = Fin.natAdd k (0 : Fin 1) from rfl]
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd] <;>
    simp [Matrix.one_apply, Fin.ext_iff]
  omega

theorem eq_uj_of_uc {a : ℕ} {n : Fam ka K k} (h : IsUnipotentTrivialColumns₃ a n) (ha : k ≤ a + 1) : n = uj a fun p V => (n V).val p.1 p.2 := by
  funext V
  ext i j
  rw [uj_val_eq_one_add_upperRightAdelicMatrix, Matrix.add_apply, UpperRightAdelicMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases q : j ≤ i
  · have : (j : ℕ) ≤ i := q
    rw [if_neg (t := (n V).val i j) (by omega), add_zero, h.1.2 V i j q]
  · have : ¬ (j : ℕ) ≤ i := q
    have e : i ≠ j := by rintro rfl; omega
    rw [if_neg e, zero_add]
    split_ifs with t
    · rfl
    · exact h.2 V i j e (by omega)

theorem uc_uj_of_ad {a : ℕ} {u : PlaceIndexedVector ka K (Fin k × Fin k)} (h : IsAdelicFamily (uj a u)) : IsUnipotentTrivialColumns₃ a (uj a u) :=
  ⟨⟨h, fun _ => upperUnipotent_blockUnipotent⟩, fun V i j e t => by
    rw [uj_val_eq_one_add_upperRightAdelicMatrix, Matrix.add_apply, UpperRightAdelicMatrix, Matrix.of_apply, Matrix.one_apply, if_neg e, if_neg (by omega), add_zero]⟩

theorem unipotent_character_eq_pairing_lastRowVector {n : Fam ka K (k + 1 + 1)} (h : IsUnipotentTrivialColumns₃ (k + 1) n) :
    psN om ψ n = pr om ψ (cV (LastRowVector k K)) fun i V => (n V).val (LastColumnIndex i).1 (LastColumnIndex i).2 := by
  unfold psN pr
  congr 2
  funext V
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : i = Fin.last k
  · subst e; simp only [cV, LastRowVector, Pi.single_eq_same, one_mul]; rfl
  · have : (i : ℕ) ≠ k := fun t => e (Fin.ext t)
    rw [h.2 V _ _ (Fin.castSucc_lt_succ).ne (by simp; omega)]
    simp [cV, LastRowVector, e]

theorem pr_neg_eq_pr_neg_add_mul_pr {I : Type} [Fintype I] (y : I → K) (u x : PlaceIndexedVector ka K I) :
    pr om ψ (cV (-y)) u = pr om ψ (cV (-y)) (u + x) * pr om ψ (cV y) x := by
  unfold pr
  rw [← AddChar.map_add_eq_mul, ← map_add]
  congr 2
  funext V
  simp only [Pi.add_apply, ← Finset.sum_add_distrib, cV, Pi.neg_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pr_neg_sum_mul_eq_pr_neg_vecMul (y : Fin k → K) (γ : Matrix (Fin k) (Fin k) K) (u : PlaceIndexedVector ka K (Fin k)) :
    pr om ψ (cV (-y)) (fun i V => ∑ j, γ i j * u j V) = pr om ψ (cV (-Matrix.vecMul y γ)) u := by
  unfold pr
  congr 2
  funext V
  rw [← Matrix.neg_vecMul]
  exact Matrix.dotProduct_mulVec (-y) γ fun j => u j V

theorem pairing_const_eq_one_of_disjoint {I : Type} [Fintype I] {y : I → K} {u : PlaceIndexedVector ka K I} (h : ∀ i, y i = 0 ∨ u i = 0) : pr om ψ (cV y) u = 1 := by
  have : (fun V => ∑ i, cV y i V * u i V) = 0 := funext fun V => Finset.sum_eq_zero fun i _ => by
    rcases h i with e | e <;> simp [cV, e]
  rw [pr, this, map_zero, AddChar.map_zero_eq_one]

theorem finsum_eq_finsum_mirabolic_cosets (C : (Fin (k + 1) → K) → Om) (h0 : C 0 = 0) (hf : {y | C y ≠ 0}.Finite) :
    {c : GL (Fin (k + 1)) K ⧸ MirabolicSubgroup₃ k K | C (Matrix.vecMul (LastRowVector k K) (Quotient.out c)⁻¹.val) ≠ 0}.Finite ∧
    ∑ᶠ y, C y = ∑ᶠ c : GL (Fin (k + 1)) K ⧸ MirabolicSubgroup₃ k K, C (Matrix.vecMul (LastRowVector k K) (Quotient.out c)⁻¹.val) := by
  let ρ := fun c : GL (Fin (k + 1)) K ⧸ MirabolicSubgroup₃ k K => Matrix.vecMul (LastRowVector k K) (Quotient.out c)⁻¹.val
  have hi : Function.Injective ρ := fun c c' e => by
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq]
    refine pm_eq_mirabolicSubgroup.ge ?_
    rw [mem_mirabolicSubgroup_iff, Units.val_mul, ← Matrix.vecMul_vecMul]
    exact (congrArg (Matrix.vecMul · _) e).trans (vecMul_vecMul_inv_cancel _ (Quotient.out c')⁻¹)
  refine ⟨hf.preimage hi.injOn, ?_⟩
  rw [← finsum_mem_range (f := C) hi]
  refine finsum_congr fun y => ?_
  by_cases e : y = 0
  · simp [e, h0]
  · obtain ⟨δ, rfl⟩ := exists_vecMul_lastRowVector_eq y e
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (MirabolicSubgroup₃ k K) δ⁻¹
    have : Matrix.vecMul (LastRowVector k K) δ.val ∈ Set.range ρ := ⟨QuotientGroup.mk δ⁻¹, by
      simp only [ρ]
      rw [hm, mul_inv_rev, inv_inv, Units.val_mul, ← Matrix.vecMul_vecMul, (mem_mirabolicSubgroup_iff _).1 (pm_eq_mirabolicSubgroup.le (inv_mem m.2))]⟩
    rw [finsum_eq_if, if_pos this]
end PadicSections.G.FunctionFieldLanglands.B2
