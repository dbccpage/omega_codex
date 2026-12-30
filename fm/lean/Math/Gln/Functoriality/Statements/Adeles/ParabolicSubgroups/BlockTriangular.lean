import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
open Matrix Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Grp
open InducedModule
variable {A : Type} [CommRing A] {r : ℕ} {m : Fin r → ℕ}
def blockIndex₂ (m : Fin r → ℕ) (a : Fin (∑ i, m i)) : Fin r := (finSigmaFinEquiv.symm a).1
theorem blockIndex_finSigmaFinEquiv (x : (i : Fin r) × Fin (m i)) : blockIndex₂ m (finSigmaFinEquiv x) = x.1 := by
  simp [blockIndex₂]
def blkOf (M : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A) (i : Fin r) : Matrix (Fin (m i)) (Fin (m i)) A :=
  of fun a b => M (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩)
theorem blkOf_apply (M : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A) (i a b) :
    blkOf M i a b = M (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩) := rfl
theorem blkOf_one (i : Fin r) : blkOf (1 : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A) i = 1 := by
  ext a b
  simp only [blkOf_apply, one_apply, Equiv.apply_eq_iff_eq, Sigma.mk.inj_iff, heq_iff_eq, true_and]
theorem blk_mul {M N : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A} (hM : M.BlockTriangular (blockIndex₂ m))
    (hN : N.BlockTriangular (blockIndex₂ m)) (i : Fin r) : blkOf (M * N) i = blkOf M i * blkOf N i := by
  ext a b
  simp only [blkOf_apply, mul_apply]
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Finset.sum_eq_single i]
  · intro j _ hj
    refine Finset.sum_eq_zero fun c _ => ?_
    rcases lt_or_gt_of_ne hj with h | h
    · have := @hM (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨j, c⟩) (by rw [blockIndex_finSigmaFinEquiv, blockIndex_finSigmaFinEquiv]; exact h)
      rw [this, zero_mul]
    · have := @hN (finSigmaFinEquiv ⟨j, c⟩) (finSigmaFinEquiv ⟨i, b⟩) (by rw [blockIndex_finSigmaFinEquiv, blockIndex_finSigmaFinEquiv]; exact h)
      rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h
theorem blockTriangular_inv₄ {p : GL (Fin (∑ i, m i)) A} (h : p.val.BlockTriangular (blockIndex₂ m)) :
    (p⁻¹).val.BlockTriangular (blockIndex₂ m) := by
  letI := p.invertible
  rw [Matrix.coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular h
theorem exists_levi {p : GL (Fin (∑ i, m i)) A} (h : p.val.BlockTriangular (blockIndex₂ m)) : ∃ y, AutomorphicRepresentation.HasLeviBlocks p y := by
  have e1 : ∀ i, blkOf p.val i * blkOf (p⁻¹).val i = 1 := fun i => by
    rw [← blk_mul h (blockTriangular_inv₄ h), Units.mul_inv, blkOf_one]
  have e2 : ∀ i, blkOf (p⁻¹).val i * blkOf p.val i = 1 := fun i => by
    rw [← blk_mul (blockTriangular_inv₄ h) h, Units.inv_mul, blkOf_one]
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
  refine ⟨blockTriangular_inv₄ h.1, fun i a b => ?_⟩
  have hb : blkOf p.val i = (y i).val := Matrix.ext fun a b => h.2 i a b
  have e : blkOf (p⁻¹).val i * (y i).val = 1 := by
    rw [← hb, ← blk_mul (blockTriangular_inv₄ h.1) h.1, Units.inv_mul, blkOf_one]
  have e' : blkOf (p⁻¹).val i = ((y i)⁻¹).val := by
    rw [← Matrix.mul_one (blkOf (p⁻¹).val i), ← Units.mul_inv (y i), ← Matrix.mul_assoc, e, Matrix.one_mul]
  exact congrFun (congrFun e' a) b
theorem leviMatrix_val₂ (y : ∀ i, GL (Fin (m i)) A) :
    (leviBlockDiagonalHom y).val = reindex finSigmaFinEquiv finSigmaFinEquiv (blockDiagonal' fun i => (y i).val) := rfl
theorem leviMatrix_apply₂ (y : ∀ i, GL (Fin (m i)) A) (x x') :
    (leviBlockDiagonalHom y).val (finSigmaFinEquiv x) (finSigmaFinEquiv x') = blockDiagonal' (fun i => (y i).val) x x' := by
  rw [leviMatrix_val₂, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
theorem levi_leviMatrix₂ (y : ∀ i, GL (Fin (m i)) A) : AutomorphicRepresentation.HasLeviBlocks (leviBlockDiagonalHom y) y := by
  refine ⟨fun c d hcd => ?_, fun i a b => by rw [leviMatrix_apply₂, blockDiagonal'_apply_eq]⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  obtain ⟨⟨j, b⟩, rfl⟩ := finSigmaFinEquiv.surjective d
  have hij : i ≠ j := by
    intro e; subst e; simp at hcd
  rw [leviMatrix_apply₂, blockDiagonal'_apply_ne _ _ _ hij]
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
theorem map_leviMatrix₂ {B : Type} [CommRing B] (f : A →+* B) (y : ∀ i, GL (Fin (m i)) A) :
    GeneralLinearGroup.map f (leviBlockDiagonalHom y) = leviBlockDiagonalHom fun i => GeneralLinearGroup.map f (y i) := by
  ext c d
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  obtain ⟨⟨j, b⟩, rfl⟩ := finSigmaFinEquiv.surjective d
  rw [map_apply', leviMatrix_apply₂, leviMatrix_apply₂]
  by_cases hij : i = j
  · subst hij; rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, map_apply']
  · rw [blockDiagonal'_apply_ne _ _ _ hij, blockDiagonal'_apply_ne _ _ _ hij, map_zero]
theorem levi_component_mem_unitaryGroup {𝕜 : Type} [RCLike 𝕜] {p : GL (Fin (∑ i, m i)) 𝕜} {y : ∀ i, GL (Fin (m i)) 𝕜}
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
theorem leviMatrix_mem_unitaryGroup₂ {𝕜 : Type} [RCLike 𝕜] {y : ∀ i, GL (Fin (m i)) 𝕜} (hy : ∀ i, y i ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 _) :
    leviBlockDiagonalHom y ∈ LocalHarmonicAnalysis.FlathNumberField.UG 𝕜 _ := by
  show (leviBlockDiagonalHom y).val * (leviBlockDiagonalHom y).valᴴ = 1
  rw [leviMatrix_val₂, conjTranspose_reindex, blockDiagonal'_conjTranspose, reindex_apply, reindex_apply,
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
theorem integral_leviMatrix₂ {y : ∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)} (hy : ∀ i, SymplecticTransfer.IsIntegralMatrix₃ v (y i).val) :
    SymplecticTransfer.IsIntegralMatrix₃ v (leviBlockDiagonalHom y).val := by
  intro c d
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  obtain ⟨⟨j, b⟩, rfl⟩ := finSigmaFinEquiv.surjective d
  rw [leviMatrix_apply₂]
  by_cases hij : i = j
  · subst hij; rw [blockDiagonal'_apply_eq]; exact hy i a b
  · rw [blockDiagonal'_apply_ne _ _ _ hij, norm_zero]; exact zero_le_one
theorem levM_integralGLSubgroup {y : ∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)} (hy : ∀ i, y i ∈ SymplecticTransfer.IntegralGLSubgroup v _) :
    leviBlockDiagonalHom y ∈ SymplecticTransfer.IntegralGLSubgroup v _ :=
  SymplecticTransfer.mem_integralGLSubgroup.2 ⟨integral_leviMatrix₂ fun i => (SymplecticTransfer.mem_integralGLSubgroup.1 (hy i)).1, by
    rw [← map_inv]; exact integral_leviMatrix₂ fun i => (SymplecticTransfer.mem_integralGLSubgroup.1 (hy i)).2⟩
end loc
theorem continuous_leviMatrix₂ {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (leviBlockDiagonalHom : (∀ i, GL (Fin (m i)) A) → GL (Fin (∑ i, m i)) A) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun y : (∀ i, GL (Fin (m i)) A) =>
      reindex finSigmaFinEquiv finSigmaFinEquiv (blockDiagonal' fun i => (y i).val)
    exact (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_blockDiagonal'.matrix_reindex _ _
  · have : (fun y : (∀ i, GL (Fin (m i)) A) => ((leviBlockDiagonalHom y)⁻¹).val) =
        fun y => reindex finSigmaFinEquiv finSigmaFinEquiv (blockDiagonal' fun i => ((y i)⁻¹).val) :=
      funext fun y => by rw [← map_inv]; rfl
    rw [this]
    exact (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i)).matrix_blockDiagonal'.matrix_reindex _ _
def bst (m : Fin r → ℕ) (k : ℕ) : ℕ := ∑ l ∈ range k, if h : l < r then m ⟨l, h⟩ else 0
theorem sig_val (x : (i : Fin r) × Fin (m i)) : (finSigmaFinEquiv x : ℕ) = bst m x.1 + x.2 := by
  rw [finSigmaFinEquiv_apply, bst, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dif_pos (lt_trans l.2 x.1.2)]
  rfl
theorem sig_lt {x x' : (i : Fin r) × Fin (m i)} (h : x.1 < x'.1) : finSigmaFinEquiv x < finSigmaFinEquiv x' := by
  rw [Fin.lt_def, sig_val, sig_val]
  have h1 : bst m (x.1 + 1) ≤ bst m x'.1 :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt (Fin.lt_def.1 h)))
  have h2 : bst m (x.1 + 1) = bst m x.1 + m x.1 := by
    rw [bst, Finset.sum_range_succ, dif_pos x.1.2]; rfl
  have h3 := x.2.2
  omega
theorem lt_of_blockIndex_lt {a b : Fin (∑ i, m i)} (h : blockIndex₂ m b < blockIndex₂ m a) : b < a := by
  obtain ⟨x, rfl⟩ := finSigmaFinEquiv.surjective a
  obtain ⟨x', rfl⟩ := finSigmaFinEquiv.surjective b
  rw [blockIndex_finSigmaFinEquiv, blockIndex_finSigmaFinEquiv] at h
  exact sig_lt h
theorem blockTriangular_of_isUpperTriangular {A : Type} [CommRing A] {M : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A}
    (h : M.IsUpperTriangular) : M.BlockTriangular (blockIndex₂ m) :=
  fun a b hab => h (lt_of_blockIndex_lt hab)
end InducedModule.Grp
