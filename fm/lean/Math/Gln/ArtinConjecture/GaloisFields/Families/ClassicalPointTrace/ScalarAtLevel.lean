import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.EtaleNeighbourhood
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8t_cl
open ArtinGalois.Fam ArtinGalois.Fam.F8t_cl
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
set_option genInjectivity false
set_option genSizeOf false
set_option maxHeartbeats 800000
variable {B : Base} {D : Datum B} {c : Coef B}

theorem matrixAtPoint_levelProj_finCongr {L : Type} [Field L] (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L) {rk rk' : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint (f.comp (prT D c n)) M = ((M n).map (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))).submatrix
      (finCongr (rankAtPoint_comp_levelProj n f rk')) (finCongr (rankAtPoint_comp_levelProj n f rk)) := by
  rw [matrixAtPoint_levelProj_cast]; rfl

theorem sub_pow_submatrix {L : Type} [Field L] {a b : ℕ} (e : Fin a ≃ Fin b) (A : Matrix (Fin b) (Fin b) L) (z : L)
    (k : ℕ) : (A.submatrix e e - z • 1) ^ k = ((A - z • 1) ^ k).submatrix e e := by
  have h : A.submatrix e e - z • 1 = (A - z • 1).submatrix e e := by
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff]
  rw [h]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ, submatrix_mul_equiv]

theorem mulVec_sub_comp {L : Type} [Field L] {a b a' b' : ℕ} (e1 : Fin a ≃ Fin b) (e2 : Fin a' ≃ Fin b')
    (M : Matrix (Fin b') (Fin b) L) (v : Fin b → L) :
    M.submatrix e2 e1 *ᵥ (v ∘ e1) = (M *ᵥ v) ∘ e2 := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext j
  simp

theorem mulVec_sub_eq {L : Type} [Field L] {a b a' b' : ℕ} (e1 : Fin a ≃ Fin b) (e2 : Fin a' ≃ Fin b')
    (M : Matrix (Fin b') (Fin b) L) (x : Fin a → L) :
    M.submatrix e2 e1 *ᵥ x = (M *ᵥ (x ∘ e1.symm)) ∘ e2 := submatrix_mulVec_equiv _ _ _ _

theorem actsBy_at_level_point [CanP] {H : Type} (C : Cx D c H) (m n : ℕ)
    (u : Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (Sbr D c n)) (χ : Arith D)
    (φ : RamanujanSelberg.G D.K D.N → ℂ) (z : ℂ_[B.p]) (hA : ActsBy C.loci m n u χ φ z) (e : Sbr D c n →+* ℂ_[B.p])
    (he : IsEvalByCharacter χ n e) (fn : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hf : EvF n χ φ fn)
    (hcoh : ∀ s, e (toBreveLevelRing D c n s) = algebraMap (Ql B.p) ℂ_[B.p] (fn (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s))) :
    ∀ x ∈ GEy ((((algebraMap (Ql B.p) ℂ_[B.p]).comp fn)).comp (prT D c n)) C.rk C.d C.opT (m + 1),
      (u.map e).submatrix (finCongr (rankAtPoint_comp_levelProj n ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) fun n => C.rk n (m + 1)))
        (finCongr (rankAtPoint_comp_levelProj n ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) fun n => C.rk n (m + 1))) *ᵥ x - z • x ∈
        BoundariesAtPoint₂ ((((algebraMap (Ql B.p) ℂ_[B.p]).comp fn)).comp (prT D c n)) C.rk C.d (m + 1) := by
  intro x hx
  have hmap : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) (LevelWeightDiamondAlgebra D c n)),
      (M.map (toBreveLevelRing D c n)).map e = M.map (((algebraMap (Ql B.p) ℂ_[B.p]).comp fn).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) := by
    intro a b M; ext i j; simp [hcoh]
  obtain ⟨hZ, hGE⟩ := hx
  have hZ' : (extendedDifferential C.loci n (m + 1)).map e *ᵥ (x ∘ (finCongr (rankAtPoint_comp_levelProj n ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) fun n => C.rk n (m + 1))).symm) = 0 := by
    have h1 : matrixFamilyAtPoint (((algebraMap (Ql B.p) ℂ_[B.p]).comp fn).comp (prT D c n)) (fun n => C.d n (m + 1)) *ᵥ x = 0 := LinearMap.mem_ker.mp hZ
    rw [matrixAtPoint_levelProj_finCongr, mulVec_sub_eq] at h1
    funext i
    have h2 := congrFun h1 ((finCongr (rankAtPoint_comp_levelProj n ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) fun n => C.rk n (m + 1 + 1))).symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] at h2
    unfold extendedDifferential
    rw [hmap]
    exact h2
  have hG' : ∀ t, ∃ k : ℕ, ∃ y, (((C.loci.opT n t (m + 1)).map (toBreveLevelRing D c n)).map e -
      algebraMap (Ql B.p) ℂ_[B.p] (fn t) • 1) ^ k *ᵥ (x ∘ (finCongr (rankAtPoint_comp_levelProj n ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) fun n => C.rk n (m + 1))).symm) = (extendedDifferential C.loci n m).map e *ᵥ y := by
    intro t
    obtain ⟨k, hk⟩ := hGE (sg n t)
    obtain ⟨y, hy⟩ := hk
    rw [Matrix.mulVecLin_apply] at hy
    refine ⟨k, y ∘ (finCongr (rankAtPoint_comp_levelProj n ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) fun n => C.rk n m)).symm, ?_⟩
    have hy' : matrixFamilyAtPoint (((algebraMap (Ql B.p) ℂ_[B.p]).comp fn).comp (prT D c n)) (fun n => C.d n m) *ᵥ y =
        ((matrixFamilyAtPoint (((algebraMap (Ql B.p) ℂ_[B.p]).comp fn).comp (prT D c n)) fun n' => C.opT n' ((sg n t : bT D c).at n') (m + 1)) -
          (((algebraMap (Ql B.p) ℂ_[B.p]).comp fn).comp (prT D c n)) (sg n t) • 1) ^ k *ᵥ x := hy
    rw [matrixAtPoint_levelProj_finCongr, matrixAtPoint_levelProj_finCongr, mulVec_sub_eq] at hy'
    have hsn : (sg n t : bT D c).at n = t := by
      show Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n t n = t
      exact Pi.single_eq_same n t
    have hval : (((algebraMap (Ql B.p) ℂ_[B.p]).comp fn).comp (prT D c n)) (sg n t) = algebraMap (Ql B.p) ℂ_[B.p] (fn t) := by
      show ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) ((sg n t : bT D c) n) = _
      rw [show (sg n t : bT D c) n = t from hsn]; rfl
    rw [hval, sub_pow_submatrix, mulVec_sub_eq] at hy'
    funext i
    have h2 := congrFun hy' ((finCongr (rankAtPoint_comp_levelProj n ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) fun n => C.rk n (m + 1))).symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
    unfold extendedDifferential
    rw [hmap, hmap]
    simp only [hsn] at h2
    exact h2.symm
  obtain ⟨y, hy⟩ := hA e fn he hf (x ∘ (finCongr (rankAtPoint_comp_levelProj n ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) fun n => C.rk n (m + 1))).symm) hZ' hG'
  refine ⟨y ∘ finCongr (rankAtPoint_comp_levelProj n ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) fun n => C.rk n m), ?_⟩
  rw [Matrix.mulVecLin_apply, matrixAtPoint_levelProj_finCongr]
  refine (mulVec_sub_comp _ _ _ y).trans ?_
  rw [mulVec_sub_eq]
  unfold extendedDifferential at hy
  rw [hmap] at hy
  funext i
  have h2 := congrFun hy (finCongr (rankAtPoint_comp_levelProj n ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) fun n => C.rk n (m + 1)) i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.sub_apply, Pi.smul_apply] at h2 ⊢
  exact h2.symm

theorem lvl_stage [CanP] (hL : ChainRelationOfCohomologyAction) {H : Type} (C : Cx D c H) (m : ℕ) {A' : Type} [CommRing A']
    {s' : bS D c →+* A'} {θ : bT D c →+* A'} {e : List (bT D c × A')} {r rD : ℕ → ℕ}
    {dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) A'} {f' : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) A'}
    {g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) A'} (hS : IsFreeSummandComplex C m s' θ e r rD dD f' g) (n : ℕ)
    (σn : A' →+* Ql B.p) (fn : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hσ : σn.comp θ = fn.comp (prT D c n))
    (u : Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (Sbr D c n)) (χ : Arith D)
    (φ : RamanujanSelberg.G D.K D.N → ℂ) (z : ℂ_[B.p]) (hA : ActsBy C.loci m n u χ φ z) (en : Sbr D c n →+* ℂ_[B.p])
    (he : IsEvalByCharacter χ n en) (hf : EvF n χ φ fn)
    (hcoh : ∀ s, en (toBreveLevelRing D c n s) = algebraMap (Ql B.p) ℂ_[B.p] (fn (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)))
    (hrn : C.rk n (m + 1) = r (m + 1)) :
    (g (m + 1)).map ((algebraMap (Ql B.p) ℂ_[B.p]).comp σn) *
      (u.map en).submatrix (Fin.cast hrn.symm) (Fin.cast hrn.symm) *
      (f' (m + 1)).map ((algebraMap (Ql B.p) ℂ_[B.p]).comp σn) = z • 1 := by
  have hyt : ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn).comp (prT D c n) =
      ((algebraMap (Ql B.p) ℂ_[B.p]).comp σn).comp θ := by
    rw [RingHom.comp_assoc, ← hσ, RingHom.comp_assoc]
  have h1 := rankAtPoint_comp_levelProj n ((algebraMap (Ql B.p) ℂ_[B.p]).comp fn) (fun n => C.rk n (m + 1))
  have h2 := hL B D c H C m A' s' θ e r rD dD f' g hS ℂ_[B.p] ((algebraMap (Ql B.p) ℂ_[B.p]).comp σn)
    (((algebraMap (Ql B.p) ℂ_[B.p]).comp fn).comp (prT D c n)) hyt
    ((u.map en).submatrix (finCongr h1) (finCongr h1)) z (actsBy_at_level_point C m n u χ φ z hA en he fn hf hcoh) (h1.trans hrn)
  convert h2 using 2
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
  rfl

end ArtinGaloisProofs.F8t_cl
