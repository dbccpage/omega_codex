import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.KroneckerProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD)
open Matrix Polynomial
variable {x : LocalCorrespondence.LF}

def IsSemisimpleMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  ∃ s : Finset ℂ, aeval A (∏ c ∈ s, (X - C c)) = 0

section mss
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem aeval_mulVecLin (A : Matrix ι ι ℂ) (p : ℂ[X]) : aeval A.mulVecLin p = (aeval A p).mulVecLin := by
  have : A.mulVecLin = Matrix.toLinAlgEquiv' A := by ext; simp [Matrix.toLinAlgEquiv'_apply]
  rw [this, aeval_algHom_apply]; ext; simp [Matrix.toLinAlgEquiv'_apply]

theorem IsSemisimpleMatrix.ss {A : Matrix ι ι ℂ} (h : IsSemisimpleMatrix A) : Module.End.IsSemisimple A.mulVecLin := by
  obtain ⟨s, hs⟩ := h
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := ∏ c ∈ s, (X - C c)) ?_ ?_
  · exact (separable_prod_X_sub_C_iff'.mpr (fun a _ b _ h => h)).squarefree
  · rw [aeval_mulVecLin, hs]; ext; simp

theorem isKilledBySeparableProduct_of_isSemisimple {A : Matrix ι ι ℂ} (h : Module.End.IsSemisimple A.mulVecLin) : IsSemisimpleMatrix A := by
  have hsep : (minpoly ℂ A.mulVecLin).Separable := (PerfectField.separable_iff_squarefree).mpr h.minpoly_squarefree
  have hmon : (minpoly ℂ A.mulVecLin).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  refine ⟨(minpoly ℂ A.mulVecLin).roots.toFinset, ?_⟩
  have hp : ∏ c ∈ (minpoly ℂ A.mulVecLin).roots.toFinset, (X - C c) = minpoly ℂ A.mulVecLin := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon IsAlgClosed.card_roots_eq_natDegree
  rw [hp]
  have h0 := minpoly.aeval ℂ A.mulVecLin
  rw [aeval_mulVecLin] at h0
  ext i j
  have := congrArg (fun f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) => f (Pi.single j 1) i) h0
  simpa using this

theorem aeval_prod_union_eq_zero {A : Matrix ι ι ℂ} {s t : Finset ℂ} (h : aeval A (∏ c ∈ s, (X - C c)) = 0) :
    aeval A (∏ c ∈ s ∪ t, (X - C c)) = 0 := by
  rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff, map_mul, h, zero_mul]

theorem aeval_fromBlocks (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (p : ℂ[X]) :
    aeval (fromBlocks A 0 0 B) p = fromBlocks (aeval A p) 0 0 (aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, fromBlocks_add]; simp
  | monomial n a =>
    have hpow : ∀ k : ℕ, fromBlocks A 0 0 B ^ k = fromBlocks (A ^ k) 0 0 (B ^ k) := by
      intro k; induction k with
      | zero => simp [fromBlocks_one]
      | succ k ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [pow_succ]
    simp only [aeval_monomial, hpow, algebraMap_smul, ← Algebra.smul_def]
    rw [fromBlocks_smul]; simp

theorem IsSemisimpleMatrix.fromBlocks {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : IsSemisimpleMatrix A) (hB : IsSemisimpleMatrix B) :
    IsSemisimpleMatrix (fromBlocks A 0 0 B) := by
  obtain ⟨s, hs⟩ := hA; obtain ⟨t, ht⟩ := hB
  refine ⟨s ∪ t, ?_⟩
  rw [aeval_fromBlocks, aeval_prod_union_eq_zero hs, Finset.union_comm, aeval_prod_union_eq_zero ht]; simp

theorem IsSemisimpleMatrix.reindex {A : Matrix ι ι ℂ} (hA : IsSemisimpleMatrix A) (e : ι ≃ κ) : IsSemisimpleMatrix (Matrix.reindex e e A) := by
  obtain ⟨s, hs⟩ := hA
  refine ⟨s, ?_⟩
  have : Matrix.reindex e e A = Matrix.reindexAlgEquiv ℂ ℂ e A := rfl
  rw [this, aeval_algEquiv, AlgHom.comp_apply, hs]; simp

theorem aeval_diagonal (d : ι → ℂ) (p : ℂ[X]) : aeval (diagonal d) p = diagonal fun i => p.eval (d i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, diagonal_add]; simp
  | monomial n a =>
    simp only [aeval_monomial, diagonal_pow, algebraMap_eq_diagonal, diagonal_mul_diagonal, eval_monomial]
    congr 1

theorem IsSemisimpleMatrix.diagonal (d : ι → ℂ) : IsSemisimpleMatrix (diagonal d) := by
  refine ⟨Finset.univ.image d, ?_⟩
  rw [aeval_diagonal]
  ext i j
  simp only [diagonal_apply, Matrix.zero_apply]
  split_ifs
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i))]; simp [eval_sub]
  · rfl
end mss

def weilRepresentationKernel {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : x.W →* Matrix ι ι ℂ) : Subgroup x.W where
  carrier := {w | ρ w = 1}
  mul_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' := by
    intro a ha; simp only [Set.mem_ofPred_eq] at *
    have : ρ a⁻¹ * ρ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rwa [ha, mul_one] at this

theorem isOpen_weilRepresentationKernel {n : ℕ} (V : WD x n) : IsOpen (weilRepresentationKernel V.ρ : Set x.W) := V.smooth

def ch (c : WD x 1) (w : x.W) : ℂ := c.ρ w 0 0

theorem rank_one_character_mul (c : WD x 1) (w w' : x.W) : ch c (w * w') = ch c w * ch c w' := by
  simp [ch, map_mul, Matrix.mul_apply]

theorem rank_one_character_one (c : WD x 1) : ch c 1 = 1 := by simp [ch]

theorem rho_one_dim (c : WD x 1) (w : x.W) : c.ρ w = (ch c w) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j; fin_cases i; fin_cases j; simp [ch]

theorem rank_one_character_eq_one_iff (c : WD x 1) (w : x.W) : c.ρ w = 1 ↔ ch c w = 1 := by
  rw [rho_one_dim]; constructor
  · intro h; have := congrFun (congrFun h 0) 0; simpa using this
  · intro h; rw [h, one_smul]

theorem trace_eq_rank_one_character (c : WD x 1) : c.tr = ch c := by funext w; simp [WD.tr, ch, Matrix.trace]

theorem one_dim_N (c : WD x 1) : c.N = 0 := by
  obtain ⟨k, hk⟩ := c.nil
  have key : ∀ j : ℕ, (c.N ^ j) 0 0 = (c.N 0 0) ^ j := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
  have h0 : (c.N 0 0) ^ k = 0 := by rw [← key, hk]; rfl
  have h1 : c.N 0 0 = 0 := by by_contra h; exact pow_ne_zero k h h0
  ext i j; fin_cases i; fin_cases j; simpa using h1

def twistHom {n : ℕ} (V : WD x n) (c : WD x 1) : x.W →* Matrix (Fin n) (Fin n) ℂ where
  toFun w := ch c w • V.ρ w
  map_one' := by simp [rank_one_character_one]
  map_mul' := by intro a b; rw [rank_one_character_mul, map_mul, smul_mul_smul_comm]

def weilDeligneTwistByChar {n : ℕ} (V : WD x n) (c : WD x 1) : WD x n where
  ρ := twistHom V c
  N := V.N
  smooth := by
    have h : weilRepresentationKernel V.ρ ⊓ weilRepresentationKernel c.ρ ≤ weilRepresentationKernel (twistHom V c) := by
      rintro w ⟨h1, h2⟩
      simp only [weilRepresentationKernel, twistHom, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
        MonoidHom.coe_mk, OneHom.coe_mk] at *
      rw [h1, (rank_one_character_eq_one_iff c w).mp h2, one_smul]
    exact Subgroup.isOpen_mono h (IsOpen.inter V.smooth c.smooth)
  nil := V.nil
  rel := by
    intro w; simp only [twistHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Matrix.smul_mul, V.rel w, Matrix.mul_smul, smul_comm]
  ss := by
    intro w; simp only [twistHom, MonoidHom.coe_mk, OneHom.coe_mk]
    have : (ch c w • V.ρ w).mulVecLin = ch c w • (V.ρ w).mulVecLin := by ext; simp
    rw [this]; exact Module.End.IsSemisimple_smul _ (V.ss w)

theorem weilDeligneTwistByChar_rho {n : ℕ} (V : WD x n) (c : WD x 1) (w : x.W) : (weilDeligneTwistByChar V c).ρ w = ch c w • V.ρ w := rfl
theorem weilDeligneTwistByChar_N {n : ℕ} (V : WD x n) (c : WD x 1) : (weilDeligneTwistByChar V c).N = V.N := rfl
theorem weilDeligneTwistByChar_tr {n : ℕ} (V : WD x n) (c : WD x 1) : (weilDeligneTwistByChar V c).tr = c.tr * V.tr := by
  funext w; simp [WD.tr, weilDeligneTwistByChar_rho, trace_eq_rank_one_character, Matrix.trace_smul]

def diagHom {k : ℕ} (c : Fin k → WD x 1) : x.W →* Matrix (Fin k) (Fin k) ℂ where
  toFun w := diagonal fun i => ch (c i) w
  map_one' := by simp [rank_one_character_one]
  map_mul' := by intro a b; rw [diagonal_mul_diagonal]; congr 1; funext i; exact rank_one_character_mul _ _ _

def diagonalWeilDeligne {k : ℕ} (c : Fin k → WD x 1) : WD x k where
  ρ := diagHom c
  N := 0
  smooth := by
    have h : (⨅ i, weilRepresentationKernel (c i).ρ) ≤ weilRepresentationKernel (diagHom c) := by
      intro w hw
      simp only [Subgroup.mem_iInf] at hw
      simp only [weilRepresentationKernel, diagHom, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
        MonoidHom.coe_mk, OneHom.coe_mk] at *
      rw [← diagonal_one]; congr 1; funext i; exact (rank_one_character_eq_one_iff _ w).mp (hw i)
    refine Subgroup.isOpen_mono h ?_
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun i => (c i).smooth
  nil := IsNilpotent.zero
  rel := by intro w; simp
  ss := by intro w; exact (IsSemisimpleMatrix.diagonal _).ss

theorem diagonal_weilDeligne_rho {k : ℕ} (c : Fin k → WD x 1) (w : x.W) : (diagonalWeilDeligne c).ρ w = diagonal fun i => ch (c i) w := rfl
theorem diagonal_weilDeligne_monodromy {k : ℕ} (c : Fin k → WD x 1) : (diagonalWeilDeligne c).N = 0 := rfl
theorem diagonal_weilDeligne_trace {k : ℕ} (c : Fin k → WD x 1) : (diagonalWeilDeligne c).tr = ∑ i, (c i).tr := by
  funext w; simp [WD.tr, diagonal_weilDeligne_rho, Matrix.trace_diagonal, trace_eq_rank_one_character]

theorem fromBlocks_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (k : ℕ) : fromBlocks A 0 0 B ^ k = fromBlocks (A ^ k) 0 0 (B ^ k) := by
  induction k with
  | zero => simp [fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [pow_succ]

def blockDiagonalSum₃ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (n + m)) (Fin (n + m)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (fromBlocks A 0 0 B)

theorem block_sum_mul {n m : ℕ} (A A' : Matrix (Fin n) (Fin n) ℂ) (B B' : Matrix (Fin m) (Fin m) ℂ) :
    blockDiagonalSum₃ A B * blockDiagonalSum₃ A' B' = blockDiagonalSum₃ (A * A') (B * B') := by
  rw [blockDiagonalSum₃, blockDiagonalSum₃, blockDiagonalSum₃, ← map_mul, fromBlocks_multiply]; simp

theorem block_sum_one {n m : ℕ} : blockDiagonalSum₃ (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  rw [blockDiagonalSum₃, fromBlocks_one, map_one]

theorem block_sum_smul {n m : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) :
    blockDiagonalSum₃ (c • A) (c • B) = c • blockDiagonalSum₃ A B := by
  rw [blockDiagonalSum₃, blockDiagonalSum₃, ← map_smul, fromBlocks_smul]; simp

theorem trace_block_sum {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) :
    (blockDiagonalSum₃ A B).trace = A.trace + B.trace := by
  rw [blockDiagonalSum₃, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  rw [Equiv.sum_comp finSumFinEquiv.symm (fun i => fromBlocks A 0 0 B i i), Fintype.sum_sum_type]
  simp [fromBlocks_apply₁₁, fromBlocks_apply₂₂]

def sumHom {n m : ℕ} (V : WD x n) (V' : WD x m) : x.W →* Matrix (Fin (n + m)) (Fin (n + m)) ℂ where
  toFun w := blockDiagonalSum₃ (V.ρ w) (V'.ρ w)
  map_one' := by simp [block_sum_one]
  map_mul' := by intro a b; rw [block_sum_mul, map_mul, map_mul]

def sumWeilDeligne {n m : ℕ} (V : WD x n) (V' : WD x m) : WD x (n + m) where
  ρ := sumHom V V'
  N := blockDiagonalSum₃ V.N V'.N
  smooth := by
    have h : weilRepresentationKernel V.ρ ⊓ weilRepresentationKernel V'.ρ ≤ weilRepresentationKernel (sumHom V V') := by
      rintro w ⟨h1, h2⟩
      simp only [weilRepresentationKernel, sumHom, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
        MonoidHom.coe_mk, OneHom.coe_mk] at *
      rw [h1, h2, block_sum_one]
    exact Subgroup.isOpen_mono h (IsOpen.inter V.smooth V'.smooth)
  nil := by
    obtain ⟨a, ha⟩ := V.nil; obtain ⟨b, hb⟩ := V'.nil
    refine ⟨a + b, ?_⟩
    rw [blockDiagonalSum₃, ← map_pow, fromBlocks_pow, pow_add, pow_add]
    rw [ha, hb]; simp
  rel := by
    intro w; simp only [sumHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [block_sum_mul, block_sum_mul, V.rel, V'.rel, block_sum_smul]
  ss := by
    intro w; simp only [sumHom, MonoidHom.coe_mk, OneHom.coe_mk]
    exact (IsSemisimpleMatrix.reindex (IsSemisimpleMatrix.fromBlocks (isKilledBySeparableProduct_of_isSemisimple (V.ss w)) (isKilledBySeparableProduct_of_isSemisimple (V'.ss w))) finSumFinEquiv).ss

theorem sum_weilDeligne_trace {n m : ℕ} (V : WD x n) (V' : WD x m) : (sumWeilDeligne V V').tr = V.tr + V'.tr := by
  funext w; simp [WD.tr, sumWeilDeligne, sumHom, trace_block_sum]
