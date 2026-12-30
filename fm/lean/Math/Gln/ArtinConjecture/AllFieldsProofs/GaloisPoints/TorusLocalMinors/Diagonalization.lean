import Mathlib
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YTorus2
open ArtinAllFields.Gal Polynomial IsLocalRing
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (t : Fin n → R) (f : R →+* R')

def twistedBaseChange : Ot t →+* Ot (f ∘ t) where
  toFun z := Ot.of _ (((Ot.of t).symm z).map f)
  map_one' := by rw [Ot.symm_one, Matrix.map_one f (map_zero f) (map_one f)]; rfl
  map_mul' x y := by rw [Ot.symm_mul, map_orderMul, Ot.of_algebraMul]
  map_zero' := by rw [map_zero, Matrix.map_zero f (map_zero f), map_zero]
  map_add' x y := by rw [map_add, Matrix.map_add f (map_add f), map_add]

theorem otMap_of (y : Mat n R) : twistedBaseChange t f (Ot.of t y) = Ot.of _ (y.map f) := rfl

theorem otMap_aeval (y : Mat n R) (q : R[X]) :
    twistedBaseChange t f (aeval (Ot.of t y) q) = aeval (Ot.of (f ∘ t) (y.map f)) (q.map f) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
  | monomial k a =>
    simp only [aeval_monomial, map_monomial, map_mul, map_pow, otMap_of]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Ot.of_one, ← map_smul, otMap_of,
      ← Ot.of_one, ← map_smul]
    congr 1
    ext i l
    by_cases hil : i = l <;> simp [hil]

variable {t} {up : Bool}

theorem mem_tri' {y : Mat n R} : y ∈ ArtinAllFields.Gal.tri n R up ↔ ∀ i k, Out up i k → y i k = 0 := Iff.rfl

theorem one_mem_tri : (1 : Mat n R) ∈ ArtinAllFields.Gal.tri n R up := fun i k h =>
  Matrix.one_apply_ne fun e => by subst e; cases up <;> simp [Out] at h

theorem diagonal_mem_tri (d : Fin (n + 1) → R) : Matrix.diagonal d ∈ ArtinAllFields.Gal.tri n R up := fun i k h =>
  Matrix.diagonal_apply_ne _ fun e => by subst e; cases up <;> simp [Out] at h

theorem aeval_mem_tri {y : Mat n R} (hy : y ∈ ArtinAllFields.Gal.tri n R up) (q : R[X]) :
    (Ot.of t).symm (aeval (Ot.of t y) q) ∈ ArtinAllFields.Gal.tri n R up ∧
      ∀ i, (Ot.of t).symm (aeval (Ot.of t y) q) i i = q.eval (y i i) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, Ot.symm_one]
    exact ⟨Submodule.smul_mem _ _ one_mem_tri, fun i => by simp⟩
  | add a b ha hb =>
    rw [map_add, map_add]
    exact ⟨add_mem ha.1 hb.1, fun i => by simp [ha.2 i, hb.2 i]⟩
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Ot.symm_mul, LinearEquiv.symm_apply_apply]
    obtain ⟨a1, a2⟩ := triangularAlgebraMul_mem_triangular t ih.1 hy
    exact ⟨a1, fun i => by rw [a2, ih.2]; simp⟩

theorem of_single_mul_diagonal (d : Fin (n + 1) → R) (i : Fin (n + 1)) :
    Ot.of t (Matrix.single i i 1) * Ot.of t (Matrix.diagonal d) = d i • Ot.of t (Matrix.single i i 1) := by
  rw [← Ot.of_algebraMul, ← map_smul]
  congr 1
  ext a c
  rw [orderMul_apply, Finset.sum_eq_single i]
  · by_cases ha : a = i
    · subst ha; by_cases hc : c = a
      · subst hc; simp
      · simp [Matrix.diagonal_apply_ne _ (Ne.symm hc), Matrix.single_apply, Ne.symm hc]
    · simp [Matrix.single_apply, Ne.symm ha]
  · intro m _ hm; simp [Matrix.single_apply, Ne.symm hm]
  · simp

theorem exists_flag [IsLocalRing R] (ht : ∀ j, t j ∈ maximalIdeal R) (y : Mat n R) (r : Fin (n + 1) → R)
    (hc : (toMat t y).charpoly = ∏ i, (X - C (r i))) (ho : ∀ i, r i - y i i ∈ maximalIdeal R)
    (hd : Pairwise fun i l => IsUnit (r i - r l)) :
    ∃ k, IsUni false k ∧ ∀ q : R[X],
      triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) ((Ot.of t).symm (aeval (Ot.of t y) q))) k ∈ ArtinAllFields.Gal.tri n R true ∧
      ∀ i, triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) ((Ot.of t).symm (aeval (Ot.of t y) q))) k i i = q.eval (r i) := by
  classical
  set Y : Ot t := Ot.of t y with hY
  let L : Fin (n + 1) → R[X] := fun i =>
    C (Ring.inverse (∏ l ∈ Finset.univ.erase i, (r i - r l))) * ∏ l ∈ Finset.univ.erase i, (X - C (r l))
  have hL : ∀ i, (L i).eval (r i) = 1 := fun i => by
    simp only [L, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    exact Ring.inverse_mul_cancel _ (IsUnit.prod_iff.2 fun l hl => hd (Finset.ne_of_mem_erase hl).symm)
  have hYL : ∀ (i) (q : R[X]), aeval Y q * aeval Y (L i) = q.eval (r i) • aeval Y (L i) := by
    intro i q
    obtain ⟨w, hw⟩ := X_sub_C_dvd_sub_C_eval (a := r i) (p := q)
    have h0 : aeval Y ((X - C (r i)) * L i) = 0 := by
      have : (X - C (r i)) * L i = C (Ring.inverse (∏ l ∈ Finset.univ.erase i, (r i - r l))) * (toMat t y).charpoly := by
        rw [hc, ← Finset.mul_prod_erase Finset.univ (fun l => X - C (r l)) (Finset.mem_univ i)]
        simp only [L]; ring
      rw [this, map_mul, hY, Ot.aeval_charpoly, mul_zero]
    have : aeval Y ((q - C (q.eval (r i))) * L i) = 0 := by
      rw [hw, mul_comm (X - C (r i)) w, mul_assoc, map_mul, h0, mul_zero]
    rw [map_mul, map_sub, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at this
    exact this
  let e : Fin (n + 1) → Ot t := fun i => Ot.of t (Matrix.single i i 1)
  let Z : Ot t := ∑ i, aeval Y (L i) * e i
  have hZ : ∀ q : R[X], aeval Y q * Z = Z * Ot.of t (Matrix.diagonal fun i => q.eval (r i)) := fun q => by
    simp only [Z, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hYL, mul_assoc, of_single_mul_diagonal, mul_smul_comm, smul_mul_assoc]
  have hZu : IsUnit Z := by
    rw [← (Ot.of t).apply_symm_apply Z, Ot.isUnit_iff, ← Ot.mat_of, (Ot.of t).apply_symm_apply]
    apply isUnit_of_map_unit (residue R)
    rw [RingHom.map_det]
    let M : Mat n (ResidueField R) := (toMat t y).map (residue R)
    have hM : M.BlockTriangular id := fun i l hil => by
      simp only [id_eq] at hil
      simp only [M, Matrix.map_apply, toMat_apply, map_mul]
      have : residue R (wt t i l) = 0 := by
        rw [map_wt, wt]
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨l.1, by omega⟩) ?_
        rw [if_pos ⟨le_refl _, hil⟩]
        exact (residue_eq_zero_iff _).2 (ht _)
      rw [this, zero_mul]
    have hMd : ∀ i, M i i = residue R (r i) := fun i => by
      simp only [M, Matrix.map_apply, toMat_apply, wt_self, one_mul]
      exact (Ideal.Quotient.eq.2 (ho i)).symm
    have hpoly : ∀ q : (ResidueField R)[X], (aeval M q).BlockTriangular id ∧ ∀ i, aeval M q i i = q.eval (M i i) := by
      intro q
      induction q using Polynomial.induction_on with
      | C a =>
        rw [aeval_C, Matrix.algebraMap_eq_diagonal]
        exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
      | add a b ha hb => rw [map_add]; exact ⟨ha.1.add hb.1, fun i => by simp [ha.2 i, hb.2 i]⟩
      | monomial k a ih =>
        rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
        refine ⟨ih.1.mul hM, fun i => ?_⟩
        rw [Matrix.mul_apply, Finset.sum_eq_single i, ih.2]
        · simp
        · intro m _ hm
          rcases lt_or_gt_of_ne hm with h | h
          · rw [ih.1 h, zero_mul]
          · rw [hM h, mul_zero]
        · simp
    have hsum : (residue R).mapMatrix (Ot.mat t Z) =
        ∑ i, aeval M ((L i).map (residue R)) * Matrix.single i i 1 := by
      simp only [Z, map_sum, map_mul, e, Ot.mat_of]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      · rw [← aeval_algHom_apply, hY, Ot.mat_of]
        induction L i using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
        | monomial k a =>
          simp only [aeval_monomial, map_monomial, map_mul, map_pow, Matrix.algebraMap_eq_diagonal, RingHom.mapMatrix_apply,
            Matrix.diagonal_map (map_zero _)]
          rfl
      · ext a c
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, toMat_apply, Matrix.single_apply]
        split_ifs with hh
        · obtain ⟨rfl, rfl⟩ := hh; simp
        · simp
    rw [hsum, Matrix.det_of_upperTriangular]
    · refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      rw [Matrix.sum_apply, Finset.sum_eq_single i, Matrix.mul_apply, Finset.sum_eq_single i, (hpoly _).2, hMd,
        eval_map_apply, hL]
      · simp
      · intro m _ hm; simp [Matrix.single_apply, Ne.symm hm]
      · simp
      · intro m _ hm; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ => by simp [Matrix.single_apply, hm]
      · simp
    · intro a c hac
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hh : i = l ∧ i = c
      · obtain ⟨rfl, rfl⟩ := hh; rw [(hpoly _).1 hac, zero_mul]
      · rw [Matrix.single_apply, if_neg hh, mul_zero]
  obtain ⟨k, hk, X₀, hX, hZk⟩ := exists_luDecomposition t (fun j => by rw [ringJacobson_eq_maximalIdeal]; exact ht j) true
    (y := (Ot.of t).symm Z) (by rwa [(Ot.of t).apply_symm_apply])
  replace hk : IsUni false k := hk
  have hZ' : Z = Ot.of t k * Ot.of t X₀ := by rw [← Ot.of_algebraMul, ← hZk, (Ot.of t).apply_symm_apply]
  have hku : Ot.of t (uinv t k) * Ot.of t k = 1 ∧ Ot.of t k * Ot.of t (uinv t k) = 1 :=
    ⟨congrArg (fun g : El n R => Ot.of t g.y) (IsUni.uinv t hk).2.1, congrArg (fun g : El n R => Ot.of t g.y) (IsUni.uinv t hk).2.2⟩
  have hXu : IsUnit (Ot.of t X₀) := by
    have : Ot.of t X₀ = Ot.of t (uinv t k) * Z := by rw [hZ', ← mul_assoc, hku.1, one_mul]
    rw [this]; exact (IsUnit.mul ⟨⟨_, _, hku.1, hku.2⟩, rfl⟩ hZu)
  obtain ⟨X', hX', hXX⟩ : ∃ X' ∈ ArtinAllFields.Gal.tri n R true, Ot.of t X₀ * Ot.of t X' = 1 := by
    set c := (toMat t X₀).charpoly
    have hu : IsUnit (c.coeff 0) := by
      have := (Ot.isUnit_iff t).1 hXu
      rw [Matrix.det_eq_sign_charpoly_coeff] at this
      exact (IsUnit.mul_iff.1 this).2
    refine ⟨(Ot.of t).symm (aeval (Ot.of t X₀) (C (-Ring.inverse (c.coeff 0)) * c.divX)), (aeval_mem_tri hX _).1, ?_⟩
    rw [(Ot.of t).apply_symm_apply]
    have h0 : aeval (Ot.of t X₀) (X * c.divX + C (c.coeff 0)) = 0 := by
      rw [X_mul_divX_add]; exact Ot.aeval_charpoly t X₀
    rw [map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at h0
    rw [map_mul, aeval_C, ← Algebra.smul_def, mul_smul_comm, h0, Algebra.smul_def, ← map_neg, ← map_mul, neg_mul_neg,
      Ring.inverse_mul_cancel _ hu, map_one]
  refine ⟨k, hk, fun q => ?_⟩
  set T := triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) ((Ot.of t).symm (aeval (Ot.of t y) q))) k with hT
  have eT : Ot.of t T * Ot.of t X₀ = Ot.of t X₀ * Ot.of t (Matrix.diagonal fun i => q.eval (r i)) := by
    rw [hT, Ot.of_algebraMul, Ot.of_algebraMul, (Ot.of t).apply_symm_apply, mul_assoc, ← hZ', mul_assoc, hZ, hZ', ← mul_assoc,
      ← mul_assoc, hku.1, one_mul]
  have eT' : Ot.of t T = Ot.of t X₀ * Ot.of t (Matrix.diagonal fun i => q.eval (r i)) * Ot.of t X' := by
    rw [← eT, mul_assoc, hXX, mul_one]
  rw [← Ot.of_algebraMul, ← Ot.of_algebraMul] at eT'
  replace eT' := (Ot.of t).injective eT'
  obtain ⟨a1, a2⟩ := triangularAlgebraMul_mem_triangular t hX (diagonal_mem_tri fun i => q.eval (r i))
  obtain ⟨b1, b2⟩ := triangularAlgebraMul_mem_triangular t a1 hX'
  rw [eT']
  refine ⟨b1, fun i => ?_⟩
  have hd' : X₀ i i * X' i i = 1 := by
    have := (triangularAlgebraMul_mem_triangular t hX hX').2 i
    rw [← Ot.of_algebraMul, ← Ot.of_one, (Ot.of t).injective.eq_iff] at hXX
    rw [hXX, Matrix.one_apply_eq] at this
    exact this.symm
  rw [b2, a2, Matrix.diagonal_apply_eq, mul_right_comm, hd', one_mul]

end ArtinAllFieldsProofs.YTorus2
