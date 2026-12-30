import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Defs
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
section
open Matrix Finset
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.ELev1
open IsobaricSumTheory
variable {A : Type} [CommRing A] {r : ℕ} {m : Fin r → ℕ}
def blkIdx (m : Fin r → ℕ) (a : Fin (∑ i, m i)) : Fin r := (finSigmaFinEquiv.symm a).1
theorem blkIdx_sig (x : (i : Fin r) × Fin (m i)) : blkIdx m (finSigmaFinEquiv x) = x.1 := by
  simp [blkIdx]
def blkOf (M : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A) (i : Fin r) : Matrix (Fin (m i)) (Fin (m i)) A :=
  of fun a b => M (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩)
theorem blkOf_apply (M : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A) (i a b) :
    blkOf M i a b = M (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩) := rfl
theorem blkOf_one (i : Fin r) : blkOf (1 : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A) i = 1 := by
  ext a b
  simp only [blkOf_apply, one_apply, Equiv.apply_eq_iff_eq, Sigma.mk.inj_iff, heq_iff_eq, true_and]
theorem blk_mul {M N : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A} (hM : M.BlockTriangular (blkIdx m))
    (hN : N.BlockTriangular (blkIdx m)) (i : Fin r) : blkOf (M * N) i = blkOf M i * blkOf N i := by
  ext a b
  simp only [blkOf_apply, mul_apply]
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Finset.sum_eq_single i]
  · intro j _ hj
    refine Finset.sum_eq_zero fun c _ => ?_
    rcases lt_or_gt_of_ne hj with h | h
    · have := @hM (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨j, c⟩) (by rw [blkIdx_sig, blkIdx_sig]; exact h)
      rw [this, zero_mul]
    · have := @hN (finSigmaFinEquiv ⟨j, c⟩) (finSigmaFinEquiv ⟨i, b⟩) (by rw [blkIdx_sig, blkIdx_sig]; exact h)
      rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h
theorem blockTriangular_inv_of_blockIndex {p : GL (Fin (∑ i, m i)) A} (h : p.val.BlockTriangular (blkIdx m)) :
    (p⁻¹).val.BlockTriangular (blkIdx m) := by
  let _ := p.invertible
  rw [Matrix.coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular h
theorem exists_levi {p : GL (Fin (∑ i, m i)) A} (h : p.val.BlockTriangular (blkIdx m)) : ∃ y, AutomorphicRepresentation.HasLeviBlocks p y := by
  have e1 : ∀ i, blkOf p.val i * blkOf (p⁻¹).val i = 1 := fun i => by
    rw [← blk_mul h (blockTriangular_inv_of_blockIndex h), Units.mul_inv, blkOf_one]
  have e2 : ∀ i, blkOf (p⁻¹).val i * blkOf p.val i = 1 := fun i => by
    rw [← blk_mul (blockTriangular_inv_of_blockIndex h) h, Units.inv_mul, blkOf_one]
  exact ⟨fun i => ⟨blkOf p.val i, blkOf (p⁻¹).val i, e1 i, e2 i⟩, h, fun i a b => rfl⟩
theorem levi_mul {p p' : GL (Fin (∑ i, m i)) A} {y y' : ∀ i, GL (Fin (m i)) A} (h : AutomorphicRepresentation.HasLeviBlocks p y)
    (h' : AutomorphicRepresentation.HasLeviBlocks p' y') : AutomorphicRepresentation.HasLeviBlocks (p * p') (y * y') := by
  refine ⟨h.1.mul h'.1, fun i a b => ?_⟩
  have := congrFun (congrFun (blk_mul (M := p.val) (N := p'.val) h.1 h'.1 i) a) b
  rw [blkOf_apply] at this
  rw [Units.val_mul, this, Pi.mul_apply, Units.val_mul, mul_apply, mul_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [blkOf_apply, blkOf_apply, h.2, h'.2]
theorem levi_inv {p : GL (Fin (∑ i, m i)) A} {y : ∀ i, GL (Fin (m i)) A} (h : AutomorphicRepresentation.HasLeviBlocks p y) :
    AutomorphicRepresentation.HasLeviBlocks p⁻¹ y⁻¹ := by
  refine ⟨blockTriangular_inv_of_blockIndex h.1, fun i a b => ?_⟩
  have hb : blkOf p.val i = (y i).val := Matrix.ext fun a b => h.2 i a b
  have e : blkOf (p⁻¹).val i * (y i).val = 1 := by
    rw [← hb, ← blk_mul (blockTriangular_inv_of_blockIndex h.1) h.1, Units.inv_mul, blkOf_one]
  have e' : blkOf (p⁻¹).val i = ((y i)⁻¹).val := by
    rw [← Matrix.mul_one (blkOf (p⁻¹).val i), ← Units.mul_inv (y i), ← Matrix.mul_assoc, e, Matrix.one_mul]
  exact congrFun (congrFun e' a) b
theorem leviMatrix_val (y : ∀ i, GL (Fin (m i)) A) :
    (blockDiagonalGL₄ y).val = reindex finSigmaFinEquiv finSigmaFinEquiv (blockDiagonal' fun i => (y i).val) := rfl
theorem leviMatrix_apply (y : ∀ i, GL (Fin (m i)) A) (x x') :
    (blockDiagonalGL₄ y).val (finSigmaFinEquiv x) (finSigmaFinEquiv x') = blockDiagonal' (fun i => (y i).val) x x' := by
  rw [leviMatrix_val, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
theorem levi_leviMatrix (y : ∀ i, GL (Fin (m i)) A) : AutomorphicRepresentation.HasLeviBlocks (blockDiagonalGL₄ y) y := by
  refine ⟨fun c d hcd => ?_, fun i a b => by rw [leviMatrix_apply, blockDiagonal'_apply_eq]⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  obtain ⟨⟨j, b⟩, rfl⟩ := finSigmaFinEquiv.surjective d
  have hij : i ≠ j := by
    intro e; subst e; simp at hcd
  rw [leviMatrix_apply, blockDiagonal'_apply_ne _ _ _ hij]
theorem levi_det {p : GL (Fin (∑ i, m i)) A} {y : ∀ i, GL (Fin (m i)) A} (h : AutomorphicRepresentation.HasLeviBlocks p y) :
    p.val.det = ∏ i, (y i).val.det := by
  rw [BlockTriangular.det_fintype h.1]
  refine Finset.prod_congr rfl fun k _ => ?_
  let e : Fin (m k) ≃ {a // (finSigmaFinEquiv.symm a).1 = k} := Equiv.ofBijective
    (fun c => ⟨finSigmaFinEquiv ⟨k, c⟩, by simp⟩) ⟨fun c c' hc => by
      have := finSigmaFinEquiv.injective (congrArg Subtype.val hc)
      simpa using this, fun a => by
      obtain ⟨⟨i, c⟩, hc⟩ := finSigmaFinEquiv.surjective a.1
      have hi : i = k := by simpa [← hc] using a.2
      subst hi
      exact ⟨c, Subtype.ext hc⟩⟩
  refine (det_submatrix_equiv_self e _).symm.trans (congrArg det ?_)
  ext a b
  exact h.2 k a b
theorem map_apply' {B : Type} [CommRing B] (f : A →+* B) {ι : Type} [Fintype ι] [DecidableEq ι] (p : GL ι A) (a b) :
    (GeneralLinearGroup.map f p).val a b = f (p.val a b) := rfl
theorem levi_map {B : Type} [CommRing B] (f : A →+* B) {p : GL (Fin (∑ i, m i)) A} {y : ∀ i, GL (Fin (m i)) A}
    (h : AutomorphicRepresentation.HasLeviBlocks p y) : AutomorphicRepresentation.HasLeviBlocks (GeneralLinearGroup.map f p) fun i => GeneralLinearGroup.map f (y i) :=
  ⟨fun c d hcd => by rw [map_apply', h.1 hcd, map_zero], fun i a b => by rw [map_apply', map_apply', h.2]⟩
theorem map_leviMatrix {B : Type} [CommRing B] (f : A →+* B) (y : ∀ i, GL (Fin (m i)) A) :
    GeneralLinearGroup.map f (blockDiagonalGL₄ y) = blockDiagonalGL₄ fun i => GeneralLinearGroup.map f (y i) := by
  ext c d
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  obtain ⟨⟨j, b⟩, rfl⟩ := finSigmaFinEquiv.surjective d
  rw [map_apply', leviMatrix_apply, leviMatrix_apply]
  by_cases hij : i = j
  · subst hij; rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, map_apply']
  · rw [blockDiagonal'_apply_ne _ _ _ hij, blockDiagonal'_apply_ne _ _ _ hij, map_zero]
end IsobaricSumTheory.ELev1
end
end
section
open Matrix Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.ELev2
open IsobaricSumTheory IsobaricSumTheory.ELev1
variable {r : ℕ} {m : Fin r → ℕ}
theorem leviComponent_mem_unitaryGroup {𝕜 : Type} [RCLike 𝕜] {p : GL (Fin (∑ i, m i)) 𝕜} {y : ∀ i, GL (Fin (m i)) 𝕜}
    (h : AutomorphicRepresentation.HasLeviBlocks p y) (hp : p ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 _) (i : Fin r) : y i ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 _ := by
  have hp' : p.val * p.valᴴ = 1 := hp
  have e : (p⁻¹).val = p.valᴴ := by
    calc (p⁻¹).val = (p⁻¹).val * (p.val * p.valᴴ) := by rw [hp', Matrix.mul_one]
      _ = p.valᴴ := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have e2 : ((y i)⁻¹).val = (y i).valᴴ := by
    ext a b
    have := (levi_inv h).2 i a b
    rw [Pi.inv_apply] at this
    rw [← this, e, conjTranspose_apply, h.2 i b a, conjTranspose_apply]
  show (y i).val * (y i).valᴴ = 1
  rw [← e2, Units.mul_inv]
theorem leviMatrix_mem_unitaryGroup {𝕜 : Type} [RCLike 𝕜] {y : ∀ i, GL (Fin (m i)) 𝕜} (hy : ∀ i, y i ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 _) :
    blockDiagonalGL₄ y ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 _ := by
  show (blockDiagonalGL₄ y).val * (blockDiagonalGL₄ y).valᴴ = 1
  rw [leviMatrix_val, conjTranspose_reindex, blockDiagonal'_conjTranspose, reindex_apply, reindex_apply,
    submatrix_mul_equiv, ← blockDiagonal'_mul]
  have e : ∀ k, (y k).val * ((y k).val)ᴴ = 1 := hy
  have e1 : (blockDiagonal' fun k => (1 : Matrix (Fin (m k)) (Fin (m k)) 𝕜)) = 1 := blockDiagonal'_one
  simp only [e, e1, submatrix_one_equiv]
section loc
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K}
theorem levi_integralGLSubgroup {p : GL (Fin (∑ i, m i)) (AdelicSymplecticBasics.Fv K v)} {y : ∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)}
    (h : AutomorphicRepresentation.HasLeviBlocks p y) (hp : p ∈ SymplecticTransfer.IntegralGLSubgroup v _) (i : Fin r) : y i ∈ SymplecticTransfer.IntegralGLSubgroup v _ := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hp
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [← h.2 i a b]; exact h1 _ _
  · have := (levi_inv h).2 i a b
    rw [Pi.inv_apply] at this
    rw [← this]; exact h2 _ _
theorem integral_leviMatrix {y : ∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)} (hy : ∀ i, SymplecticTransfer.IsIntegralMatrix₃ v (y i).val) :
    SymplecticTransfer.IsIntegralMatrix₃ v (blockDiagonalGL₄ y).val := by
  intro c d
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  obtain ⟨⟨j, b⟩, rfl⟩ := finSigmaFinEquiv.surjective d
  rw [leviMatrix_apply]
  by_cases hij : i = j
  · subst hij; rw [blockDiagonal'_apply_eq]; exact hy i a b
  · rw [blockDiagonal'_apply_ne _ _ _ hij, norm_zero]; exact zero_le_one
theorem levM_integralGLSubgroup {y : ∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)} (hy : ∀ i, y i ∈ SymplecticTransfer.IntegralGLSubgroup v _) :
    blockDiagonalGL₄ y ∈ SymplecticTransfer.IntegralGLSubgroup v _ :=
  SymplecticTransfer.mem_integralGLSubgroup.2 ⟨integral_leviMatrix fun i => (SymplecticTransfer.mem_integralGLSubgroup.1 (hy i)).1, by
    rw [← map_inv]; exact integral_leviMatrix fun i => (SymplecticTransfer.mem_integralGLSubgroup.1 (hy i)).2⟩
end loc
theorem continuous_leviMatrix {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (blockDiagonalGL₄ : (∀ i, GL (Fin (m i)) A) → GL (Fin (∑ i, m i)) A) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun y : (∀ i, GL (Fin (m i)) A) =>
      reindex finSigmaFinEquiv finSigmaFinEquiv (blockDiagonal' fun i => (y i).val)
    exact (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_blockDiagonal'.matrix_reindex _ _
  · have : (fun y : (∀ i, GL (Fin (m i)) A) => ((blockDiagonalGL₄ y)⁻¹).val) =
        fun y => reindex finSigmaFinEquiv finSigmaFinEquiv (blockDiagonal' fun i => ((y i)⁻¹).val) :=
      funext fun y => by rw [← map_inv]; rfl
    rw [this]
    exact (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i)).matrix_blockDiagonal'.matrix_reindex _ _
def blkStart (m : Fin r → ℕ) (k : ℕ) : ℕ := ∑ l ∈ range k, if h : l < r then m ⟨l, h⟩ else 0
theorem sig_val (x : (i : Fin r) × Fin (m i)) : (finSigmaFinEquiv x : ℕ) = blkStart m x.1 + x.2 := by
  rw [finSigmaFinEquiv_apply, blkStart, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dif_pos (lt_trans l.2 x.1.2)]
  rfl
theorem sig_lt {x x' : (i : Fin r) × Fin (m i)} (h : x.1 < x'.1) : finSigmaFinEquiv x < finSigmaFinEquiv x' := by
  rw [Fin.lt_def, sig_val, sig_val]
  have h1 : blkStart m (x.1 + 1) ≤ blkStart m x'.1 :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt (Fin.lt_def.1 h)))
  have h2 : blkStart m (x.1 + 1) = blkStart m x.1 + m x.1 := by
    rw [blkStart, Finset.sum_range_succ, dif_pos x.1.2]; rfl
  have h3 := x.2.2
  omega
theorem blkIdx_lt {a b : Fin (∑ i, m i)} (h : blkIdx m b < blkIdx m a) : b < a := by
  obtain ⟨x, rfl⟩ := finSigmaFinEquiv.surjective a
  obtain ⟨x', rfl⟩ := finSigmaFinEquiv.surjective b
  rw [blkIdx_sig, blkIdx_sig] at h
  exact sig_lt h
theorem blockTriangular_of_upperTriangular {A : Type} [CommRing A] {M : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A}
    (h : M.IsUpperTriangular) : M.BlockTriangular (blkIdx m) :=
  fun a b hab => h (blkIdx_lt hab)
theorem rho_sum (m : Fin r → ℕ) : ∑ i, AutomorphicRepresentation.rho m i * m i = 0 := by
  have key : ∑ i, (∑ j with i < j, (m j : ℝ)) * m i = ∑ i, (∑ j with j < i, (m j : ℝ)) * m i := by
    simp only [Finset.sum_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  calc ∑ i, AutomorphicRepresentation.rho m i * m i
      = (∑ i, (∑ j with i < j, (m j : ℝ)) * m i - ∑ i, (∑ j with j < i, (m j : ℝ)) * m i) / 2 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [AutomorphicRepresentation.rho, Nat.cast_sum]; ring
    _ = 0 := by rw [key, sub_self, zero_div]
theorem rho_gap (m : Fin r → ℕ) (hm : ∀ i, 0 < m i) {i j : Fin r} (h : i < j) : AutomorphicRepresentation.rho m j + 1 ≤ AutomorphicRepresentation.rho m i := by
  have h1 : m j + ∑ k with j < k, m k ≤ ∑ k with i < k, m k := by
    rw [← Finset.sum_insert (f := m) (by simp : j ∉ Finset.univ.filter (fun k => j < k))]
    refine Finset.sum_le_sum_of_subset fun k hk => ?_
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hk
    exacts [h, h.trans hk]
  have h2 : m i + ∑ k with k < i, m k ≤ ∑ k with k < j, m k := by
    rw [← Finset.sum_insert (f := m) (by simp : i ∉ Finset.univ.filter (fun k => k < i))]
    refine Finset.sum_le_sum_of_subset fun k hk => ?_
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hk
    exacts [h, hk.trans h]
  have h1' : (m j : ℝ) + ((∑ k with j < k, m k : ℕ) : ℝ) ≤ ((∑ k with i < k, m k : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : (m i : ℝ) + ((∑ k with k < i, m k : ℕ) : ℝ) ≤ ((∑ k with k < j, m k : ℕ) : ℝ) := by exact_mod_cast h2
  have hi : (1 : ℝ) ≤ m i := by exact_mod_cast hm i
  have hj : (1 : ℝ) ≤ m j := by exact_mod_cast hm j
  simp only [AutomorphicRepresentation.rho]
  linarith
end IsobaricSumTheory.ELev2
end
end
section
open Matrix Finset LocalHarmonicAnalysis.FlathNumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.ELev3
open IsobaricSumTheory IsobaricSumTheory.ELev1 IsobaricSumTheory.ELev2
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem adelicLevi_leviEmbedding (y : ∀ i, RankinSelbergTheory.G K (m i)) : AutomorphicRepComparison.HasAdelicLeviComponent (adelicBlockDiagonal y) y :=
  ⟨fun w => levi_leviMatrix _, fun w => levi_leviMatrix _, levi_leviMatrix _⟩
theorem leviEmbedding_mul₃ (y y' : ∀ i, RankinSelbergTheory.G K (m i)) : adelicBlockDiagonal (y * y') = adelicBlockDiagonal y * adelicBlockDiagonal y' :=
  Prod.ext (Prod.ext (funext fun w => map_mul blockDiagonalGL₄ (fun i => (y i).1.1 w) (fun i => (y' i).1.1 w))
    (funext fun w => map_mul blockDiagonalGL₄ (fun i => (y i).1.2 w) (fun i => (y' i).1.2 w)))
    (map_mul blockDiagonalGL₄ (fun i => (y i).2) (fun i => (y' i).2))
theorem leviEmbedding_one : adelicBlockDiagonal (1 : ∀ i, RankinSelbergTheory.G K (m i)) = 1 :=
  Prod.ext (Prod.ext (funext fun w => map_one blockDiagonalGL₄) (funext fun w => map_one blockDiagonalGL₄)) (map_one blockDiagonalGL₄)
theorem continuous_leviEmbedding₄ : Continuous (adelicBlockDiagonal : (∀ i, RankinSelbergTheory.G K (m i)) → RankinSelbergTheory.G K (∑ i, m i)) := by
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => continuous_leviMatrix.comp (continuous_pi fun i => ?_))
    (continuous_pi fun w => continuous_leviMatrix.comp (continuous_pi fun i => ?_))) (continuous_leviMatrix.comp (continuous_pi fun i => ?_))
  · exact (continuous_apply w).comp (continuous_fst.comp (continuous_fst.comp (continuous_apply i)))
  · exact (continuous_apply w).comp (continuous_snd.comp (continuous_fst.comp (continuous_apply i)))
  · exact continuous_snd.comp (continuous_apply i)
theorem adelicLevi_mul {p p' : RankinSelbergTheory.G K (∑ i, m i)} {y y' : ∀ i, RankinSelbergTheory.G K (m i)} (h : AutomorphicRepComparison.HasAdelicLeviComponent p y) (h' : AutomorphicRepComparison.HasAdelicLeviComponent p' y') :
    AutomorphicRepComparison.HasAdelicLeviComponent (p * p') (y * y') :=
  ⟨fun w => levi_mul (h.1 w) (h'.1 w), fun w => levi_mul (h.2.1 w) (h'.2.1 w), levi_mul h.2.2 h'.2.2⟩
theorem adelicLevi_inv {p : RankinSelbergTheory.G K (∑ i, m i)} {y : ∀ i, RankinSelbergTheory.G K (m i)} (h : AutomorphicRepComparison.HasAdelicLeviComponent p y) : AutomorphicRepComparison.HasAdelicLeviComponent p⁻¹ y⁻¹ :=
  ⟨fun w => levi_inv (h.1 w), fun w => levi_inv (h.2.1 w), levi_inv h.2.2⟩
theorem levi_jG_iff_adelicLevi {p : RankinSelbergTheory.G K (∑ i, m i)} {y : ∀ i, RankinSelbergTheory.G K (m i)} :
    AutomorphicRepresentation.HasLeviBlocks (jG p) (fun i => jG (y i)) ↔ AutomorphicRepComparison.HasAdelicLeviComponent p y := by
  constructor
  · intro hL
    refine ⟨fun w => ⟨fun c d hcd => ?_, fun i a b => ?_⟩, fun w => ⟨fun c d hcd => ?_, fun i a b => ?_⟩,
      ⟨fun c d hcd => ?_, fun i a b => ?_⟩⟩
    · exact congrArg (fun z : AdeleRingProduct K => z.1.1 w) (hL.1 hcd)
    · exact congrArg (fun z : AdeleRingProduct K => z.1.1 w) (hL.2 i a b)
    · exact congrArg (fun z : AdeleRingProduct K => z.1.2 w) (hL.1 hcd)
    · exact congrArg (fun z : AdeleRingProduct K => z.1.2 w) (hL.2 i a b)
    · exact congrArg (fun z : AdeleRingProduct K => z.2) (hL.1 hcd)
    · exact congrArg (fun z : AdeleRingProduct K => z.2) (hL.2 i a b)
  · intro h
    exact ⟨fun c d hcd => Prod.ext (Prod.ext (funext fun w => (h.1 w).1 hcd) (funext fun w => (h.2.1 w).1 hcd))
        (h.2.2.1 hcd),
      fun i a b => Prod.ext (Prod.ext (funext fun w => (h.1 w).2 i a b) (funext fun w => (h.2.1 w).2 i a b))
        (h.2.2.2 i a b)⟩
theorem det_eq_prod_of_adelicLevi {p : RankinSelbergTheory.G K (∑ i, m i)} {y : ∀ i, RankinSelbergTheory.G K (m i)} (h : AutomorphicRepComparison.HasAdelicLeviComponent p y) :
    AutomorphicRepresentationsGL.adelicDet p = ∏ i, AutomorphicRepresentationsGL.adelicDet (y i) := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) (Units.ext ?_)
  · simp only [Prod.fst_prod, Finset.prod_apply, Units.coe_prod]
    exact levi_det (h.1 w)
  · simp only [Prod.fst_prod, Prod.snd_prod, Finset.prod_apply, Units.coe_prod]
    exact levi_det (h.2.1 w)
  · simp only [Prod.snd_prod, Units.coe_prod]
    exact levi_det h.2.2
def abHom : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℝ := ⟨⟨AutomorphicRepresentationsGL.abI, AutomorphicRepresentationsGL.ideleNorm_one₂⟩, AutomorphicRepresentationsGL.ideleNorm_mul₃⟩
theorem logAbsDet_eq_sum_levi {p : RankinSelbergTheory.G K (∑ i, m i)} {y : ∀ i, RankinSelbergTheory.G K (m i)} (h : AutomorphicRepComparison.HasAdelicLeviComponent p y) :
    LogAbsDet p = ∑ i, LogAbsDet (y i) := by
  simp only [LogAbsDet]
  rw [det_eq_prod_of_adelicLevi h, ← Real.log_prod (fun i _ => (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne')]
  congr 1
  exact map_prod abHom (fun i => AutomorphicRepresentationsGL.adelicDet (y i)) _
theorem leviComponent_mem_maximalCompact {P : GL (Fin (∑ i, m i)) (AdeleRingProduct K)} {Y : ∀ i, GL (Fin (m i)) (AdeleRingProduct K)} (h : AutomorphicRepresentation.HasLeviBlocks P Y)
    (hP : P ∈ AdelicMaximalCompact₂ K _) (i : Fin r) : Y i ∈ AdelicMaximalCompact₂ K _ :=
  mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => leviComponent_mem_unitaryGroup (levi_map (eR w) h) ((mem_adelicMaximalCompact_iff.1 hP).1.1 w) i,
    fun w => leviComponent_mem_unitaryGroup (levi_map (eC w) h) ((mem_adelicMaximalCompact_iff.1 hP).1.2 w) i⟩,
    fun v => levi_integralGLSubgroup (levi_map (eV v) h) ((mem_adelicMaximalCompact_iff.1 hP).2 v) i⟩
theorem leviMatrix_mem_maximalCompact {Y : ∀ i, GL (Fin (m i)) (AdeleRingProduct K)} (hY : ∀ i, Y i ∈ AdelicMaximalCompact₂ K _) : blockDiagonalGL₄ Y ∈ AdelicMaximalCompact₂ K _ :=
  mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => by rw [map_leviMatrix]; exact leviMatrix_mem_unitaryGroup fun i => (mem_adelicMaximalCompact_iff.1 (hY i)).1.1 w,
    fun w => by rw [map_leviMatrix]; exact leviMatrix_mem_unitaryGroup fun i => (mem_adelicMaximalCompact_iff.1 (hY i)).1.2 w⟩,
    fun v => by rw [map_leviMatrix]; exact levM_integralGLSubgroup fun i => (mem_adelicMaximalCompact_iff.1 (hY i)).2 v⟩
theorem map_realPlace_jG {n : ℕ} (g : RankinSelbergTheory.G K n) (w) : GeneralLinearGroup.map (eR w) (jG g) = g.1.1 w := Units.ext rfl
theorem map_complexPlace_jG {n : ℕ} (g : RankinSelbergTheory.G K n) (w) : GeneralLinearGroup.map (eC w) (jG g) = g.1.2 w := Units.ext rfl
theorem map_finitePlace_jG {n : ℕ} (g : RankinSelbergTheory.G K n) (v) :
    GeneralLinearGroup.map (eV v) (jG g) = GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) g.2 := Units.ext rfl
theorem jG_levi_eq (y : ∀ i, RankinSelbergTheory.G K (m i)) : jG (adelicBlockDiagonal y) = blockDiagonalGL₄ fun i => jG (y i) := by
  refine Units.ext (mat_ext' (fun w => ?_) (fun w => ?_) (fun v => ?_))
  · have e := map_leviMatrix (eR w) (fun i => jG (y i))
    simp only [map_realPlace_jG] at e
    exact (congrArg Units.val ((map_realPlace_jG (adelicBlockDiagonal y) w).trans e.symm) : _)
  · have e := map_leviMatrix (eC w) (fun i => jG (y i))
    simp only [map_complexPlace_jG] at e
    exact (congrArg Units.val ((map_complexPlace_jG (adelicBlockDiagonal y) w).trans e.symm) : _)
  · have e := map_leviMatrix (eV v) (fun i => jG (y i))
    simp only [map_finitePlace_jG] at e
    have e2 := map_leviMatrix (AutomorphicRepresentationsGL.ev v) (fun i => (y i).2)
    exact (congrArg Units.val (((map_finitePlace_jG (adelicBlockDiagonal y) v).trans e2).trans e.symm) : _)
end IsobaricSumTheory.ELev3
end
end
section
open Matrix Finset LocalHarmonicAnalysis.FlathNumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.ELev4
open IsobaricSumTheory IsobaricSumTheory.ELev1 IsobaricSumTheory.ELev2 IsobaricSumTheory.ELev3
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
variable (K) in
def leviSetSubgroup (m : Fin r → ℕ) : Subgroup (GL (Fin (∑ i, m i)) K) where
  carrier := {γ | ∃ y, AutomorphicRepresentation.HasLeviBlocks γ y}
  one_mem' := ⟨1, by have := levi_leviMatrix (A := K) (m := m) 1; rwa [map_one] at this⟩
  mul_mem' := fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y * y', levi_mul hy hy'⟩
  inv_mem' := fun ⟨y, hy⟩ => ⟨y⁻¹, levi_inv hy⟩
theorem mem_parabolic_iff_exists_levi {γ : GL (Fin (∑ i, m i)) K} : γ ∈ RationalParabolic₂ K m ↔ ∃ y, AutomorphicRepresentation.HasLeviBlocks γ y := by
  constructor
  · intro h; exact (Subgroup.closure_le (leviSetSubgroup K m)).2 (fun x hx => hx) h
  · intro h; exact Subgroup.subset_closure h
theorem adelicLevi_rational {γ : GL (Fin (∑ i, m i)) K} {y : ∀ i, GL (Fin (m i)) K} (h : AutomorphicRepresentation.HasLeviBlocks γ y) :
    AutomorphicRepComparison.HasAdelicLeviComponent (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ) fun i => AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ (y i) :=
  ⟨fun w => levi_map (AutomorphicRepresentationsGL.reE w) h, fun w => levi_map (AutomorphicRepresentationsGL.coE w) h, levi_map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) h⟩
theorem exists_levi_iwasawa_decomposition (hK : ∀ n (g : RankinSelbergTheory.G K n), g ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n ↔ jG g ∈ AdelicMaximalCompact₂ K (Fin n)) (g : RankinSelbergTheory.G K (∑ i, m i)) :
    ∃ p y, ∃ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K _, AutomorphicRepComparison.HasAdelicLeviComponent p y ∧ g = p * k := by
  obtain ⟨b, k, hk, hb, hg⟩ := iwasawa_adelicGL (jG g)
  obtain ⟨Y, hY⟩ := exists_levi (blockTriangular_of_upperTriangular hb)
  refine ⟨tG b, fun i => tG (Y i), tG k, (hK _ _).2 (by rw [jG_tG_eq_self]; exact hk), levi_jG_iff_adelicLevi.1 ?_, ?_⟩
  · simp only [jG_tG_eq_self]; exact hY
  · have e : jG (tG b * tG k) = jG g := by rw [map_mul, jG_tG_eq_self, jG_tG_eq_self, hg]
    have := congrArg tG e
    rw [tG_jG_eq_self, tG_jG_eq_self] at this
    exact this.symm
theorem adelicLeviComponent_mem_maximalCompact (hK : ∀ n (g : RankinSelbergTheory.G K n), g ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n ↔ jG g ∈ AdelicMaximalCompact₂ K (Fin n)) {p : RankinSelbergTheory.G K (∑ i, m i)}
    {y : ∀ i, RankinSelbergTheory.G K (m i)} (h : AutomorphicRepComparison.HasAdelicLeviComponent p y) (hp : p ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K _) (i : Fin r) : y i ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K _ :=
  (hK _ _).2 (leviComponent_mem_maximalCompact (levi_jG_iff_adelicLevi.2 h) ((hK _ _).1 hp) i)
theorem leviEmbedding_mem_maximalCompact (hK : ∀ n (g : RankinSelbergTheory.G K n), g ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n ↔ jG g ∈ AdelicMaximalCompact₂ K (Fin n)) {y : ∀ i, RankinSelbergTheory.G K (m i)}
    (hy : ∀ i, y i ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K _) : adelicBlockDiagonal y ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K _ :=
  (hK _ _).2 (by rw [jG_levi_eq]; exact leviMatrix_mem_maximalCompact fun i => (hK _ _).1 (hy i))
theorem leviMatrix_scalar {A : Type} [CommRing A] (c : Fin r → Aˣ) :
    (blockDiagonalGL₄ fun i => GeneralLinearGroup.scalar (Fin (m i)) (c i)).val = diagonal fun a => (c (blkIdx m a)).val := by
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  rw [leviMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [blockDiagonal'_apply_eq]
    by_cases hab : a = b
    · subst hab; simp [GeneralLinearGroup.scalar, blkIdx_sig]
    · rw [diagonal_apply_ne _ (fun e => hab (eq_of_heq (Sigma.mk.inj_iff.1 (finSigmaFinEquiv.injective e)).2))]
      simp [GeneralLinearGroup.scalar, hab]
  · rw [blockDiagonal'_apply_ne _ _ _ hij,
      diagonal_apply_ne _ (fun e => hij (Sigma.mk.inj_iff.1 (finSigmaFinEquiv.injective e)).1)]
theorem aT_val {n : ℕ} (t : Fin n → ℝ) : (aT t : GL (Fin n) (AdeleRingProduct K)).val = diagonal fun a => (eA (t a) : AdeleRingProduct K) := rfl
theorem aBl_eq (τ : Fin r → ℝ) : (blockSplitTorusElement m τ : RankinSelbergTheory.G K _) = adelicBlockDiagonal fun i => aSc (τ i) := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) (Units.ext ?_)
  · show (aT (fun a => τ (blkIdx m a)) : GL _ (AdeleRingProduct K)).val.map (eR w) =
      (blockDiagonalGL₄ fun i => GeneralLinearGroup.scalar (Fin (m i)) ((AutomorphicRepresentationsGL.aI (K := K) (τ i)).1.1 w)).val
    rw [leviMatrix_scalar, aT_val, diagonal_map (map_zero _)]
    congr 1
  · show (aT (fun a => τ (blkIdx m a)) : GL _ (AdeleRingProduct K)).val.map (eC w) =
      (blockDiagonalGL₄ fun i => GeneralLinearGroup.scalar (Fin (m i)) ((AutomorphicRepresentationsGL.aI (K := K) (τ i)).1.2 w)).val
    rw [leviMatrix_scalar, aT_val, diagonal_map (map_zero _)]
    congr 1
    funext a; simp [eA, eC, AutomorphicRepresentationsGL.aI]
  · show (aT (fun a => τ (blkIdx m a)) : GL _ (AdeleRingProduct K)).val.map (RingHom.snd _ _) =
      (blockDiagonalGL₄ fun i => GeneralLinearGroup.scalar (Fin (m i)) ((AutomorphicRepresentationsGL.aI (K := K) (τ i)).2)).val
    rw [leviMatrix_scalar, aT_val, diagonal_map (map_zero _)]
    congr 1
theorem update_place_zero (v : AdelicSymplecticBasics.Pl K) : AutomorphicRepresentationsGL.upd v (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ K) 0 = 0 :=
  AutomorphicRepresentationsGL.ext_ev fun w => by
    by_cases h : w = v
    · subst h; rw [AutomorphicRepresentationsGL.ev_update_self, map_zero]
    · rw [AutomorphicRepresentationsGL.ev_update_ne h, map_zero]
theorem jF_levi_eq (v : AdelicSymplecticBasics.Pl K) (l : ∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)) :
    AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (blockDiagonalGL₄ l) = adelicBlockDiagonal fun i => AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (l i) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) (Units.ext ?_)
  · exact (map_one blockDiagonalGL₄).symm
  · exact (map_one blockDiagonalGL₄).symm
  · refine Matrix.ext fun c d => ?_
    obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    obtain ⟨⟨j, b⟩, rfl⟩ := finSigmaFinEquiv.surjective d
    show AutomorphicRepresentationsGL.upd v ((1 : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (finSigmaFinEquiv ⟨i, a⟩)
      (finSigmaFinEquiv ⟨j, b⟩)) ((blockDiagonalGL₄ l).val (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨j, b⟩)) =
      (blockDiagonalGL₄ fun i => Units.map (AutomorphicRepresentationsGL.jM v) (l i)).val (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨j, b⟩)
    rw [leviMatrix_apply, leviMatrix_apply]
    by_cases hij : i = j
    · subst hij
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
      have := congrFun (congrFun (blkOf_one (A := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (m := m) i) a) b
      rw [blkOf_apply] at this
      rw [this]; rfl
    · rw [blockDiagonal'_apply_ne _ _ _ hij, blockDiagonal'_apply_ne _ _ _ hij,
        one_apply_ne (fun e => hij (Sigma.mk.inj_iff.1 (finSigmaFinEquiv.injective e)).1), update_place_zero]
end IsobaricSumTheory.ELev4
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open IsobaricSumTheory.ELev1 IsobaricSumTheory.ELev2 IsobaricSumTheory.ELev3 IsobaricSumTheory.ELev4
theorem lev_main : Lev := by
  intro hB K _ _ r m hm
  have hK : ∀ n (g : RankinSelbergTheory.G K n), g ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n ↔ LocalHarmonicAnalysis.FlathNumberField.jG g ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K (Fin n) := fun n => (hB K n).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨adelicLevi_leviEmbedding, leviEmbedding_mul₃, leviEmbedding_one, continuous_leviEmbedding₄, fun p p' y y' => adelicLevi_mul,
    fun p y h => ⟨adelicLevi_inv h, logAbsDet_eq_sum_levi h, adelicLeviComponent_mem_maximalCompact hK h, levi_jG_iff_adelicLevi.2 h⟩, fun p y h => levi_jG_iff_adelicLevi.1 h,
    fun y => leviEmbedding_mem_maximalCompact hK, exists_levi_iwasawa_decomposition hK, fun γ => ⟨mem_parabolic_iff_exists_levi, mem_parabolic_iff_exists_levi.trans ⟨fun ⟨y, h⟩ => h.1, fun h => exists_levi h⟩,
    fun y => adelicLevi_rational⟩, aBl_eq, jF_levi_eq, rho_sum m, fun i j => rho_gap m hm⟩
end IsobaricSumTheory
end
end
