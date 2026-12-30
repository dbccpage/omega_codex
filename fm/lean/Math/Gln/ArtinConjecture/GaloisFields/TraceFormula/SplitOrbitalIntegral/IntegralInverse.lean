import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationAtPlace
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem ultrametric_norm_sum_le₅ {ι : Type} (s : Finset ι) (f : ι → K) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc h

theorem uprod_le_one {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) h

theorem uprod_sub_le {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → K) (ε : ℝ) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) (h : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ε := by
  induction s using Finset.induction_on with
  | empty => simp [hε]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi))
      calc ‖f a‖ * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ 1 * ε := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    · rw [norm_mul]
      have h1 := h a (Finset.mem_insert_self a s)
      have h2 := uprod_le_one s g (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      calc ‖f a - g a‖ * ‖∏ i ∈ s, g i‖ ≤ ε * 1 := mul_le_mul h1 h2 (norm_nonneg _) hε
        _ = ε := mul_one ε

theorem ultrametric_norm_det_le_one {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine ultrametric_norm_sum_le₅ _ _ 1 zero_le_one fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simp only [hs, one_smul, Units.neg_smul, norm_neg] <;>
    exact uprod_le_one _ _ fun i _ => h _ _

theorem ultrametric_norm_det_sub_one_le {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : ∀ i j, ‖A i j - (1 : Matrix (Fin n) (Fin n) K) i j‖ ≤ ε) : ‖A.det - 1‖ ≤ ε := by
  have hA : ∀ i j, ‖A i j‖ ≤ 1 := by
    intro i j
    have h1 : ‖(1 : Matrix (Fin n) (Fin n) K) i j‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have : A i j = (A i j - (1 : Matrix (Fin n) (Fin n) K) i j) + (1 : Matrix (Fin n) (Fin n) K) i j := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h i j).trans hε1) h1)
  have h1 : ∀ i j, ‖(1 : Matrix (Fin n) (Fin n) K) i j‖ ≤ 1 := by
    intro i j; rw [Matrix.one_apply]; split_ifs <;> simp
  rw [← Matrix.det_one (n := Fin n) (R := K), Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine ultrametric_norm_sum_le₅ _ _ ε hε fun σ _ => ?_
  rw [← smul_sub]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simp only [hs, one_smul, Units.neg_smul, norm_neg] <;>
    exact uprod_sub_le _ _ _ ε hε (fun i _ => hA _ _) (fun i _ => h1 _ _) (fun i _ => h _ _)

theorem ultrametric_norm_det_eq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (h : ∀ i j, ‖A i j - (1 : Matrix (Fin n) (Fin n) K) i j‖ ≤ ε) : ‖A.det‖ = 1 := by
  have h1 := ultrametric_norm_det_sub_one_le A ε hε hε1.le h
  have e : A.det = 1 + (A.det - 1) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; linarith)]
  rw [norm_one]; exact max_eq_left (by linarith)

theorem norm_inv_apply_le_one_of_norm_det_eq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hd : ‖A.det‖ = 1)
    (i j : Fin n) : ‖A⁻¹ i j‖ ≤ 1 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, hd, inv_one, one_mul,
    Matrix.adjugate_apply]
  apply ultrametric_norm_det_le_one
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hA _ _
end ArtinGaloisProofs.SplitLocalKernelBlocks
