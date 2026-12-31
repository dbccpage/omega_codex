import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YGroup1
open ArtinAllFields ArtinAllFields.Gal Polynomial Matrix
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (t : Fin n → R) {up : Bool} {k x y : Mat n R} {g h : El n R}

def twistedAlgebraMap (f : R →+* R') : Ot t →+* Ot (f ∘ t) where
  toFun z := Ot.of _ (((Ot.of t).symm z).map f)
  map_one' := by simp
  map_mul' a b := by simp [Ot.symm_mul, map_orderMul]
  map_zero' := by simp
  map_add' a b := by
    rw [map_add, Matrix.map_add _ (map_add f), map_add]

theorem otMap_of (f : R →+* R') (y : Mat n R) : twistedAlgebraMap t f (Ot.of t y) = Ot.of (f ∘ t) (y.map f) := by
  simp [twistedAlgebraMap]

theorem twistedAlgebraMap_comp (f : R →+* R') :
    (algebraMap R' (Ot (f ∘ t))).comp f = (twistedAlgebraMap t f).comp (algebraMap R (Ot t)) := by
  ext r
  rw [RingHom.comp_apply, RingHom.comp_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ← Ot.of_one, ← Ot.of_one, ← map_smul, ← map_smul, otMap_of]
  congr 1
  ext i k
  rcases eq_or_ne i k with rfl | h <;> simp [*]

theorem otMap_aeval (f : R →+* R') (P : R[X]) (y : Mat n R) :
    twistedAlgebraMap t f (aeval (Ot.of t y) P) = aeval (Ot.of (f ∘ t) (y.map f)) (P.map f) := by
  rw [← otMap_of, Polynomial.map_aeval_eq_aeval_map (twistedAlgebraMap_comp t f)]

theorem toMat_injective (ht : ∀ j, t j ∈ nonZeroDivisors R) : Function.Injective (toMat t) := by
  intro a b e
  ext i k
  have hw : wt t i k ∈ nonZeroDivisors R := by
    refine prod_mem fun j _ => ?_
    split_ifs
    · exact ht j
    · exact one_mem _
  have e' := congrFun (congrFun e i) k
  simp only [toMat_apply] at e'
  exact (mul_cancel_left_mem_nonZeroDivisors hw).1 e'

theorem map_surj {f : R →+* R'} (hf : Function.Surjective f) (y : Mat n R') : ∃ y' : Mat n R, y'.map f = y := by
  choose a ha using fun i k => hf (y i k)
  exact ⟨Matrix.of a, by ext i k; simp [ha]⟩

theorem aeval_charpoly (y : Mat n R) : aeval (Ot.of t y) (toMat t y).charpoly = 0 := by
  obtain ⟨D, _, _, f, s, hs, rfl, hf, -⟩ := exists_generic t
  obtain ⟨y, rfl⟩ := map_surj hf y
  have h0 : aeval (Ot.of s y) (toMat s y).charpoly = 0 := by
    have : Function.Injective (Ot.mat s) := (toMat_injective s fun j => mem_nonZeroDivisors_of_ne_zero (hs j)).comp
      (Ot.of s).symm.injective
    apply this
    rw [← Polynomial.aeval_algHom_apply, Ot.mat_of, Matrix.aeval_self_charpoly, map_zero]
  rw [← map_toMat, Matrix.charpoly_map, ← otMap_aeval, h0, map_zero]

theorem twisted_isUnit_iff_isUnit_det : IsUnit (Ot.of t y) ↔ IsUnit (toMat t y).det := by
  refine ⟨fun h => (Matrix.isUnit_iff_isUnit_det _).1 (by simpa using h.map (Ot.mat t)), fun h => ?_⟩
  set P := (toMat t y).charpoly with hP
  have hc : IsUnit (P.coeff 0) := by
    rw [Matrix.det_eq_sign_charpoly_coeff] at h
    exact isUnit_of_mul_isUnit_right h
  have e := aeval_charpoly t y
  rw [← hP, ← X_mul_divX_add P, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at e
  have hu : IsUnit (Ot.of t y * aeval (Ot.of t y) P.divX) := by
    rw [e]; exact (hc.map (algebraMap R (Ot t))).neg
  have hcomm : Commute (Ot.of t y) (aeval (Ot.of t y) P.divX) := by
    have := (Commute.all (X : R[X]) P.divX).map (aeval (Ot.of t y))
    simpa using this
  exact (hcomm.isUnit_mul_iff.1 hu).1

theorem gt_isUnit_iff : IsUnit (TriangularMonoid.of t g) ↔ IsUnit (toMat t g.y).det ∧ ∀ j, IsUnit (g.a t j) := by
  rw [← twisted_isUnit_iff_isUnit_det t]
  constructor
  · intro hu
    obtain ⟨b, h1, h2⟩ := isUnit_iff_exists.1 hu
    have h1' : groupLaw₂ t g ((TriangularMonoid.of t).symm b) = 1 := h1
    have h2' : groupLaw₂ t ((TriangularMonoid.of t).symm b) g = 1 := h2
    refine ⟨isUnit_iff_exists.2 ⟨Ot.of t ((TriangularMonoid.of t).symm b).y, ?_, ?_⟩, fun j => ?_⟩
    · rw [← Ot.of_algebraMul, ← groupMul_y_eq_algebraMul, h1', El.one_y, Ot.of_one]
    · rw [← Ot.of_algebraMul, ← groupMul_y_eq_algebraMul, h2', El.one_y, Ot.of_one]
    · refine IsUnit.of_mul_eq_one (((TriangularMonoid.of t).symm b).a t j) ?_
      rw [← a_groupMul, h1', a_one]
  · rintro ⟨hy, ha⟩
    obtain ⟨b, h1, h2⟩ := isUnit_iff_exists.1 hy
    obtain ⟨z, rfl⟩ := (Ot.of t).surjective b
    rw [← Ot.of_algebraMul, ← Ot.of_one] at h1 h2
    replace h1 := (Ot.of t).injective h1
    replace h2 := (Ot.of t).injective h2
    choose u hu using ha
    obtain ⟨h, hgh⟩ : ∃ h, groupLaw₂ t g h = 1 := by
      refine ⟨⟨z, fun j => -(↑(u j)⁻¹ * (defect t j g.y z + g.e j * minor t j z))⟩, El.ext h1 (funext fun j => ?_)⟩
      have hu1 := (u j).mul_inv
      rw [hu j, El.a] at hu1
      simp only [groupLaw₂, El.one_e, Pi.zero_apply]
      linear_combination -(defect t j g.y z + g.e j * minor t j z) * hu1
    obtain ⟨h', hhg⟩ : ∃ h, groupLaw₂ t h g = 1 := by
      refine ⟨⟨z, fun j => -(↑(u j)⁻¹ * (defect t j z g.y + g.e j * minor t j z))⟩, El.ext h2 (funext fun j => ?_)⟩
      have hu1 := (u j).mul_inv
      rw [hu j, El.a] at hu1
      simp only [groupLaw₂, El.one_e, Pi.zero_apply]
      linear_combination -(defect t j z g.y + g.e j * minor t j z) * hu1
    have e : h' = h := by
      rw [← groupMul_one t h', ← hgh, ← groupMul_assoc, hhg, one_groupMul]
    exact isUnit_iff_exists.2 ⟨TriangularMonoid.of t h, hgh, e ▸ hhg⟩

theorem gmul_comm_of_mem_adjoin (y : Mat n R) (hg : Ot.of t g.y ∈ Algebra.adjoin R {Ot.of t y})
    (hh : Ot.of t h.y ∈ Algebra.adjoin R {Ot.of t y}) : groupLaw₂ t g h = groupLaw₂ t h g := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg hh
  obtain ⟨P, hP⟩ := hg
  obtain ⟨Q, hQ⟩ := hh
  obtain ⟨D, _, _, f, s, hs, rfl, hf, -⟩ := exists_generic t
  obtain ⟨y, rfl⟩ := map_surj hf y
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective f hf P
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective f hf Q
  choose ge hge using fun j => hf (g.e j)
  choose he hhe using fun j => hf (h.e j)
  have hP' : aeval (Ot.of (f ∘ s) (y.map f)) (P.map f) = Ot.of (f ∘ s) g.y := hP
  have hQ' : aeval (Ot.of (f ∘ s) (y.map f)) (Q.map f) = Ot.of (f ∘ s) h.y := hQ
  rw [← otMap_aeval] at hP' hQ'
  obtain ⟨yP, hyP⟩ := (Ot.of s).surjective (aeval (Ot.of s y) P)
  obtain ⟨yQ, hyQ⟩ := (Ot.of s).surjective (aeval (Ot.of s y) Q)
  rw [← hyP, otMap_of] at hP'
  rw [← hyQ, otMap_of] at hQ'
  replace hP' := (Ot.of (f ∘ s)).injective hP'
  replace hQ' := (Ot.of (f ∘ s)).injective hQ'
  have eg : g = El.map f ⟨yP, ge⟩ := El.ext hP'.symm (funext fun j => (hge j).symm)
  have eh : h = El.map f ⟨yQ, he⟩ := El.ext hQ'.symm (funext fun j => (hhe j).symm)
  rw [eg, eh, ← map_groupMul, ← map_groupMul]
  refine congrArg _ (El.ext_a s hs ?_ fun j => by rw [a_groupMul, a_groupMul, mul_comm])
  apply (Ot.of s).injective
  rw [groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, Ot.of_algebraMul, Ot.of_algebraMul, hyP, hyQ, ← map_mul, ← map_mul, mul_comm]

theorem ddet_zero_direction {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (s : R) :
    detDifferenceQuotient A 0 s = 0 := by
  have h : (Matrix.of fun i k => C (A i k) + X * C ((0 : Matrix ι ι R) i k)) = A.map C := by
    ext i k; simp
  rw [detDifferenceQuotient, h, ← RingHom.mapMatrix_apply, ← RingHom.map_det, divX_C, eval_zero]

theorem defect_eq_zero (j : Fin n) (x y : Mat n R)
    (h : ∀ i m k : Fin (n + 1), j.1 < i.1 → ¬ j.1 < m.1 → j.1 < k.1 → x i m = 0 ∨ y m k = 0) :
    defect t j x y = 0 := by
  have : cross t j x y = 0 := by
    ext i k
    simp only [cross, of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases h i m k i.2 m.2 k.2 with e | e <;> simp [e]
  rw [defect, this, ddet_zero_direction]

theorem defect_one (j : Fin n) (y : Mat n R) : defect t j 1 y = 0 ∧ defect t j y 1 = 0 :=
  ⟨defect_eq_zero t j _ _ fun i m k hi hm hk => Or.inl (Matrix.one_apply_ne (by intro e; subst e; exact hm hi)),
   defect_eq_zero t j _ _ fun i m k hi hm hk => Or.inr (Matrix.one_apply_ne (by intro e; subst e; exact hm hk))⟩

theorem out_trans {up : Bool} {i m k : Fin (n + 1)} (h : Out up i k) : Out up i m ∨ Out up m k := by
  cases up <;> simp only [Out, if_true, if_false, Bool.false_eq_true] at * <;> omega

theorem omul_mem_tri_and_apply_diag (hx : x ∈ tri n R up) (hy : y ∈ tri n R up) :
    triangularAlgebraMul t x y ∈ tri n R up ∧ ∀ i, triangularAlgebraMul t x y i i = x i i * y i i := by
  rw [triangularAlgebraMul_eq_mul_of_triangular t hx hy]
  refine ⟨fun i k h => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases out_trans (m := m) h with e | e <;> simp [hx _ _, hy _ _, e]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun m _ hm => ?_) (by simp)
    have : Out up i m ∨ Out up m i := by
      cases up <;> simp only [Out, if_true, if_false, Bool.false_eq_true] <;> omega
    rcases this with e | e <;> simp [hx _ _, hy _ _, e]

theorem defect_tri (hx : x ∈ tri n R up) (hy : y ∈ tri n R up) (j : Fin n) : defect t j x y = 0 := by
  refine defect_eq_zero t j _ _ fun i m k hi hm hk => ?_
  cases up
  · exact Or.inr (hy _ _ (by simp only [Out, if_false, Bool.false_eq_true]; omega))
  · exact Or.inl (hx _ _ (by simp only [Out, if_true]; omega))

theorem det_triangle {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {S : Type} [CommRing S]
    (M : Matrix ι ι S) (up : Bool) (h : ∀ i k, (if up then k < i else i < k) → M i k = 0) :
    M.det = ∏ i, M i i := by
  cases up
  · exact Matrix.det_of_isLowerTriangular M fun i k hik => h i k (by simpa using hik)
  · exact Matrix.det_of_isUpperTriangular fun i k hik => h i k (by simpa using hik)

theorem minor_tri (hy : y ∈ tri n R up) (j : Fin n) :
    minor t j y = ∏ i : Fin (n + 1) with j.1 < i.1, y i i := by
  rw [minor, det_triangle (blk t j y) up fun i k h => ?_]
  · rw [Finset.prod_subtype _ (p := fun i : Fin (n + 1) => j.1 < i.1) (by simp)]
    exact Finset.prod_congr rfl fun i _ => by simp [blk, toMat_apply]
  · have e : y i k = 0 := hy _ _ (by cases up <;> simpa [Out] using h)
    simp [blk, toMat_apply, e]

theorem charpoly_tri (hy : y ∈ tri n R up) : (toMat t y).charpoly = ∏ i, (X - C (y i i)) := by
  rw [Matrix.charpoly, det_triangle _ up fun i k h => ?_]
  · exact Finset.prod_congr rfl fun i _ => by simp [charmatrix_apply_eq, toMat_apply]
  · have hne : i ≠ k := by rintro rfl; cases up <;> simp at h
    have e : y i k = 0 := hy _ _ (by cases up <;> simpa [Out] using h)
    simp [charmatrix_apply_ne _ _ _ hne, toMat_apply, e]

theorem uinv (hk : IsUni up k) :
    IsUni up (ArtinAllFields.Gal.uinv t k) ∧ groupLaw₂ t ⟨ArtinAllFields.Gal.uinv t k, 0⟩ ⟨k, 0⟩ = 1 ∧
      groupLaw₂ t ⟨k, 0⟩ ⟨ArtinAllFields.Gal.uinv t k, 0⟩ = 1 := by
  have h1 : (1 : Mat n R) ∈ tri n R up := fun i k h =>
    Matrix.one_apply_ne (by rintro rfl; cases up <;> simp [Out] at h)
  have hm : k - 1 ∈ tri n R up := Submodule.sub_mem _ hk.1 h1
  have hd : ∀ i, (k - 1) i i = 0 := fun i => by simp [hk.2 i]
  have hp : ∀ m, opow t (k - 1) m ∈ tri n R up ∧ ∀ i, opow t (k - 1) m i i = 0 ^ m := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using h1, fun i => by simp⟩
    | succ m ih =>
      rw [opow_succ]
      obtain ⟨a, b⟩ := omul_mem_tri_and_apply_diag t ih.1 hm
      exact ⟨a, fun i => by rw [b, hd, mul_zero, zero_pow (Nat.succ_ne_zero m)]⟩
  have ht : ArtinAllFields.Gal.uinv t k ∈ tri n R up := by
    rw [ArtinAllFields.Gal.uinv, orderPolyShift]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hp i).1
  have hdu : ∀ i, ArtinAllFields.Gal.uinv t k i i = 1 := fun i => by
    simp only [ArtinAllFields.Gal.uinv, orderPolyShift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, (hp _).2 i]
    rw [Fin.sum_univ_succ]
    simp [zero_pow]
  have hnil : Ot.of t (k - 1) ^ (n + 1) = 0 := by
    have := aeval_charpoly t (k - 1)
    rw [charpoly_tri t hm] at this
    simpa [hd] using this
  have hu : Ot.of t (ArtinAllFields.Gal.uinv t k) = ∑ i ∈ Finset.range (n + 1), (-Ot.of t (k - 1)) ^ i := by
    rw [ArtinAllFields.Gal.uinv, orderPolyShift, map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Ot.of_opow, ← _root_.smul_pow, neg_one_smul]
  have hk' : Ot.of t k = 1 - -Ot.of t (k - 1) := by
    rw [sub_neg_eq_add, map_sub, Ot.of_one, add_sub_cancel]
  have hn : (-Ot.of t (k - 1)) ^ (n + 1) = 0 := by rw [neg_pow, hnil, mul_zero]
  have e1 : triangularAlgebraMul t k (ArtinAllFields.Gal.uinv t k) = 1 := (Ot.of t).injective <| by
    rw [Ot.of_algebraMul, Ot.of_one, hu, hk', mul_neg_geom_sum, hn, sub_zero]
  have e2 : triangularAlgebraMul t (ArtinAllFields.Gal.uinv t k) k = 1 := (Ot.of t).injective <| by
    rw [Ot.of_algebraMul, Ot.of_one, hu, hk', geom_sum_mul_neg, hn, sub_zero]
  refine ⟨⟨ht, hdu⟩, El.ext e2 (funext fun j => ?_), El.ext e1 (funext fun j => ?_)⟩
  · simp [groupLaw₂, defect_tri t ht hk.1 j]
  · simp [groupLaw₂, defect_tri t hk.1 ht j]

end ArtinAllFieldsProofs.YGroup1
