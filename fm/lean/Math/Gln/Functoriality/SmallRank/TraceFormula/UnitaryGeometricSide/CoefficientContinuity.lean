import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.FrobeniusElements
section
open Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
theorem continuous_matrix_charpoly_coeff {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (j : ℕ) : Continuous fun M : Matrix n n R => M.charpoly.coeff j := by
  have e : ∀ M : Matrix n n R, M.charpoly.coeff j =
      MvPolynomial.eval (fun ij : n × n => M ij.1 ij.2) (((Matrix.charpoly.univ ℤ n).coeff j).map (Int.castRingHom R)) := by
    intro M
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, Matrix.charpoly.univ_coeff_eval₂Hom]
    rfl
  simp_rw [e]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1))
def lcp {R B ι : Type*} [CommRing R] [Ring B] [Algebra R B] [Fintype ι] [DecidableEq ι] (bs : Module.Basis ι R B)
    (b : B) : R[X] := (Algebra.leftMulMatrix bs b).charpoly
theorem leftMulCharpoly_conj {R B ι : Type*} [CommRing R] [Ring B] [Algebra R B] [Fintype ι] [DecidableEq ι]
    (bs : Module.Basis ι R B) (x : Bˣ) (r : B) : lcp bs (x⁻¹.val * r * x.val) = lcp bs r := by
  let u : (Matrix ι ι R)ˣ := Units.map (Algebra.leftMulMatrix bs).toMonoidHom x
  have : Algebra.leftMulMatrix bs (x⁻¹.val * r * x.val) = u.val⁻¹ * Algebra.leftMulMatrix bs r * u.val := by
    rw [map_mul, map_mul, ← Matrix.coe_units_inv]; rfl
  rw [lcp, this, Matrix.charpoly_units_conj']; rfl
theorem leftMulCharpoly_monic {R B ι : Type*} [CommRing R] [Nontrivial R] [Ring B] [Algebra R B] [Fintype ι] [DecidableEq ι]
    (bs : Module.Basis ι R B) (b : B) : (lcp bs b).Monic := Matrix.charpoly_monic _
theorem minpoly_dvd_leftMulCharpoly {K B ι : Type*} [Field K] [Ring B] [Algebra K B] [Fintype ι] [DecidableEq ι]
    (bs : Module.Basis ι K B) (b : B) : minpoly K b ∣ lcp bs b := by
  apply minpoly.dvd
  have h := Matrix.aeval_self_charpoly (Algebra.leftMulMatrix bs b)
  rw [Polynomial.aeval_algHom_apply] at h
  exact (Algebra.leftMulMatrix_injective bs) (h.trans (map_zero _).symm)
theorem fin_monic_dvd {K L : Type*} [Field K] [Field L] [IsAlgClosed L] (ι : K →+* L) {f : K[X]} (hf : f ≠ 0) :
    {q : K[X] | q.Monic ∧ q ∣ f}.Finite := by
  have hfin : ((f.map ι).roots.powerset.toFinset : Set (Multiset L)).Finite := Finset.finite_toSet _
  refine Set.Finite.of_finite_image (f := fun q : K[X] => (q.map ι).roots) (hfin.subset ?_) ?_
  · rintro _ ⟨q, hq, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
    exact Polynomial.roots.le_of_dvd (map_ne_zero hf) (Polynomial.map_dvd ι hq.2)
  · intro q hq q' hq' e
    have h1 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.1.map ι) IsAlgClosed.card_roots_eq_natDegree
    have h2 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq'.1.map ι) IsAlgClosed.card_roots_eq_natDegree
    apply map_injective ι ι.injective
    rw [← h1, ← h2]
    exact congrArg (fun m : Multiset L => (m.map fun a => X - C a).prod) e
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {R S B C ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring B] [Algebra R B] [Ring C] [Algebra R C]
  [Fintype ι] [DecidableEq ι]
theorem leftMulMatrix_one_tmul (bs : Module.Basis ι R B) (b : B) :
    Algebra.leftMulMatrix (Algebra.TensorProduct.basis S bs) ((1 : S) ⊗ₜ[R] b) =
      (Algebra.leftMulMatrix bs b).map (algebraMap R S) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    Algebra.TensorProduct.basis_repr_tmul]
  simp
theorem lcp_one_tmul (bs : Module.Basis ι R B) (b : B) :
    lcp (Algebra.TensorProduct.basis S bs) ((1 : S) ⊗ₜ[R] b) = (lcp bs b).map (algebraMap R S) := by
  rw [lcp, leftMulMatrix_one_tmul, Matrix.charpoly_map]; rfl
theorem lcp_map_algEquiv (bs : Module.Basis ι R B) (f : B ≃ₐ[R] C) (x : B) :
    lcp (bs.map f.toLinearEquiv) (f x) = lcp bs x := by
  rw [lcp, lcp]; congr 1; ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.map_repr,
    Module.Basis.map_apply]
  simp [← map_mul]
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {N : ℕ}
theorem exists_l (M : Matrix (Fin N) (Fin N) ℂ) (hs : M.charpoly.Separable) :
    ∃ l : Fin N → ℂ, Function.Injective l ∧ ∀ j, M.charpoly.IsRoot (l j) := by
  have hc : M.charpoly.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), IsAlgClosed.card_roots_eq_natDegree,
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e := M.charpoly.roots.toFinset.equivFin.trans (finCongr hc)
  refine ⟨fun j => (e.symm j).1, fun a b h => e.symm.injective (Subtype.ext h), fun j => ?_⟩
  have := (e.symm j).2
  rw [Multiset.mem_toFinset, mem_roots (Monic.ne_zero (charpoly_monic M))] at this
  exact this
theorem eig_l (M : Matrix (Fin N) (Fin N) ℂ) (l : Fin N → ℂ) (hl : Function.Injective l)
    (hr : ∀ j, M.charpoly.IsRoot (l j)) : ∃ P : Matrix (Fin N) (Fin N) ℂ, IsUnit P.det ∧ M * P = P * diagonal l := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, by simp, Subsingleton.elim _ _⟩
  obtain ⟨u, hu⟩ := ImprimitiveImage.eigenbasis (Matrix.toLin' M) l hN (by simp) hl fun j => by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hr j
  refine ⟨of fun r j => u j r, ?_, ?_⟩
  · have : (of fun r j => u j r) = (Pi.basisFun ℂ (Fin N)).toMatrix u := by
      ext r j; simp [Module.Basis.toMatrix_apply]
    rw [this]
    have := (Pi.basisFun ℂ (Fin N)).invertibleToMatrix u
    exact isUnit_det_of_invertible _
  · ext r j
    rw [mul_diagonal]
    have := congrFun (hu j) r
    simp only [toLin'_apply, Pi.smul_apply, smul_eq_mul] at this
    simp [Matrix.mul_apply, mulVec, dotProduct] at this ⊢
    rw [this, mul_comm]
theorem eig (M : Matrix (Fin N) (Fin N) ℂ) (hs : M.charpoly.Separable) : ∃ (P : Matrix (Fin N) (Fin N) ℂ)
    (l : Fin N → ℂ), IsUnit P.det ∧ Function.Injective l ∧ (∀ j, M.charpoly.IsRoot (l j)) ∧
      M * P = P * diagonal l := by
  obtain ⟨l, hl, hr⟩ := exists_l M hs
  obtain ⟨P, hP, h⟩ := eig_l M l hl hr
  exact ⟨P, l, hP, hl, hr, h⟩
theorem conj_of_charpoly (M M' : Matrix (Fin N) (Fin N) ℂ) (hs : M.charpoly.Separable)
    (h : M.charpoly = M'.charpoly) : ∃ Q : Matrix (Fin N) (Fin N) ℂ, IsUnit Q.det ∧ M' * Q = Q * M := by
  obtain ⟨l, hl, hr⟩ := exists_l M hs
  obtain ⟨P, hP, e⟩ := eig_l M l hl hr
  obtain ⟨P', hP', e'⟩ := eig_l M' l hl (fun j => h ▸ hr j)
  refine ⟨P' * P⁻¹, by rw [det_mul, det_nonsing_inv]; exact hP'.mul (by simpa using hP.ringInverse), ?_⟩
  calc M' * (P' * P⁻¹) = P' * diagonal l * P⁻¹ := by rw [← Matrix.mul_assoc, e']
    _ = P' * (P⁻¹ * (M * P)) * P⁻¹ := by rw [e, ← Matrix.mul_assoc P⁻¹, nonsing_inv_mul _ hP, Matrix.one_mul]
    _ = P' * P⁻¹ * M * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hP, Matrix.mul_one]
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {N : ℕ}
theorem offdiag {B : Matrix (Fin N) (Fin N) ℂ} {l : Fin N → ℂ} (hl : Function.Injective l) (h1 : ∀ j, ‖l j‖ = 1)
    (hB : B = Bᴴ * diagonal l) {j k : Fin N} (hjk : j ≠ k) : B j k = 0 := by
  have e : ∀ a b, B a b = star (B b a) * l b := fun a b => by
    conv_lhs => rw [hB]
    rw [mul_diagonal, conjTranspose_apply]
  by_contra h
  have h2 := e j k
  rw [e k j, star_mul, star_star] at h2
  have h3 : star (l j) * l k = 1 := by
    have : B j k * (star (l j) * l k) = B j k * 1 := by rw [mul_one]; linear_combination -h2
    exact mul_left_cancel₀ h this
  have h4 : l j = l k := by
    have hn : star (l j) * l j = 1 := by
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1 j]; norm_num
    calc l j = l j * (star (l j) * l k) := by rw [h3, mul_one]
      _ = (star (l j) * l j) * l k := by ring
      _ = l k := by rw [hn, one_mul]
  exact hjk (hl h4)
theorem cong (X : Matrix (Fin N) (Fin N) ℂ) (hX : IsUnit X.det) (hs : ((Xᴴ)⁻¹ * X).charpoly.Separable)
    (hu : ∀ z, ((Xᴴ)⁻¹ * X).charpoly.IsRoot z → ‖z‖ = 1) :
    ∃ y : Matrix (Fin N) (Fin N) ℂ, IsUnit y.det ∧ (yᴴ * X * y)ᴴ * (yᴴ * X * y) = 1 := by
  obtain ⟨P, l, hP, hl, hr, hMP⟩ := eig _ hs
  have hXH : IsUnit Xᴴ.det := by rw [det_conjTranspose]; exact hX.star
  have hXM : Xᴴ * ((Xᴴ)⁻¹ * X) = X := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hXH, Matrix.one_mul]
  set B := Pᴴ * X * P with hBdef
  have hB : B = Bᴴ * diagonal l := by
    rw [hBdef, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Pᴴ * X * P = Pᴴ * (Xᴴ * (((Xᴴ)⁻¹ * X) * P)) := by rw [← Matrix.mul_assoc Xᴴ, hXM, Matrix.mul_assoc]
      _ = _ := by rw [hMP]; simp only [Matrix.mul_assoc]
  have h1 : ∀ j, ‖l j‖ = 1 := fun j => hu _ (hr j)
  have hD : B = diagonal fun j => B j j := by
    ext j k
    by_cases h : j = k
    · subst h; simp
    · rw [offdiag hl h1 hB h, diagonal_apply_ne _ h]
  have hBu : IsUnit B.det := by
    rw [hBdef, det_mul, det_mul, det_conjTranspose]; exact (hP.star.mul hX).mul hP
  have hd : ∀ j, B j j ≠ 0 := by
    intro j h0
    rw [hD, det_diagonal] at hBu
    exact (Finset.prod_ne_zero_iff.mp hBu.ne_zero) j (Finset.mem_univ _) h0
  let c : Fin N → ℂ := fun j => ((Real.sqrt ‖B j j‖)⁻¹ : ℝ)
  have hc : star c = c := by ext j; simp [c]
  refine ⟨P * diagonal c, ?_, ?_⟩
  · rw [det_mul, det_diagonal]
    refine hP.mul (Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun j _ => ?_))
    simp only [c, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
    exact (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hd j))).ne'
  · have e : (P * diagonal c)ᴴ * X * (P * diagonal c) = diagonal fun j => c j * B j j * c j := by
      rw [conjTranspose_mul, diagonal_conjTranspose, hc]
      calc diagonal c * Pᴴ * X * (P * diagonal c) = diagonal c * B * diagonal c := by
            simp only [hBdef, Matrix.mul_assoc]
        _ = diagonal c * (diagonal fun j => B j j) * diagonal c := by rw [← hD]
        _ = _ := by rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    rw [e, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j
    have hs0 : 0 < Real.sqrt ‖B j j‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr (hd j))
    have hsq := Real.sq_sqrt (norm_nonneg (B j j))
    simp only [Pi.star_apply, RCLike.star_def, c, map_mul, Complex.conj_ofReal]
    rw [show ∀ a b b' : ℂ, a * b' * a * (a * b * a) = a ^ 4 * (b' * b) from fun a b b' => by ring,
      Complex.conj_mul']
    have key : ∀ s : ℝ, 0 < s → ((s⁻¹ : ℝ) : ℂ) ^ 4 * ((s ^ 2 : ℝ) : ℂ) ^ 2 = 1 := by
      intro s hs; have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      push_cast; field_simp
    have := key _ hs0
    rwa [hsq] at this
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {N : ℕ}
def sgM (s : Fin N → ℤˣ) : Matrix (Fin N) (Fin N) ℂ := diagonal fun a => ((s a : ℤ) : ℂ)
theorem re_dotProduct_sgM_mulVec (s : Fin N → ℤˣ) (v : Fin N → ℂ) :
    (star v ⬝ᵥ (sgM s *ᵥ v)).re = ∑ a, ((s a : ℤ) : ℝ) * Complex.normSq (v a) := by
  simp only [sgM, mulVec_diagonal, dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (starRingEnd ℂ) (v a) * (((s a : ℤ) : ℂ) * v a) = ((s a : ℤ) : ℂ) * ((starRingEnd ℂ) (v a) * v a) by ring,
    ← Complex.normSq_eq_conj_mul_self]
  simp
theorem form_mul (P M : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    star (P *ᵥ v) ⬝ᵥ (M *ᵥ (P *ᵥ v)) = star v ⬝ᵥ ((Pᴴ * M * P) *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
theorem sgn_cases (u : ℤˣ) : ((u : ℤ) : ℝ) = 1 ∨ ((u : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]
theorem sylvester_card_pos_le (s d : Fin N → ℤˣ) (P : Matrix (Fin N) (Fin N) ℂ) (h : Pᴴ * sgM s * P = sgM d) :
    Fintype.card {j // d j = 1} ≤ Fintype.card {j // s j = 1} := by
  let f : {j // d j = 1} ⊕ {j // ¬ s j = 1} → Fin N → ℂ := Sum.elim (fun j => P *ᵥ Pi.single j.1 1)
    (fun j => Pi.single j.1 1)
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let v : Fin N → ℂ := ∑ j : {j // d j = 1}, c (Sum.inl j) • Pi.single j.1 1
    let w : Fin N → ℂ := ∑ j : {j // ¬ s j = 1}, c (Sum.inr j) • Pi.single j.1 1
    have hv : ∀ a, ¬ d a = 1 → v a = 0 := fun a ha => by
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [Pi.single_apply, if_neg (fun (e : a = j.1) => ha (e ▸ j.2)), mul_zero]
    have hw : ∀ a, s a = 1 → w a = 0 := fun a ha => by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [Pi.single_apply, if_neg (fun (e : a = j.1) => j.2 (e ▸ ha)), mul_zero]
    have hvj : ∀ j : {j // d j = 1}, v j.1 = c (Sum.inl j) := fun j => by
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j (fun b _ hb => by rw [if_neg (fun e => hb (Subtype.ext e).symm), mul_zero])
        (by simp)]; simp
    have hwj : ∀ j : {j // ¬ s j = 1}, w j.1 = c (Sum.inr j) := fun j => by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j (fun b _ hb => by rw [if_neg (fun e => hb (Subtype.ext e).symm), mul_zero])
        (by simp)]; simp
    have hPw : P *ᵥ v = -w := by
      have : P *ᵥ v + w = 0 := by
        rw [← hc, Fintype.sum_sum_type]
        simp only [f, Sum.elim_inl, Sum.elim_inr, v, w, mulVec_sum, mulVec_smul]
      exact eq_neg_of_add_eq_zero_left this
    have e := congrArg Complex.re (form_mul P (sgM s) v)
    rw [h, hPw, re_dotProduct_sgM_mulVec, re_dotProduct_sgM_mulVec] at e
    simp only [Pi.neg_apply, Complex.normSq_neg] at e
    have e1 : ∑ a, ((d a : ℤ) : ℝ) * Complex.normSq (v a) = ∑ a, Complex.normSq (v a) :=
      Finset.sum_congr rfl fun a _ => by
        by_cases ha : d a = 1
        · simp [ha]
        · simp [hv a ha]
    have e2 : ∑ a, ((s a : ℤ) : ℝ) * Complex.normSq (w a) = -∑ a, Complex.normSq (w a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : s a = 1
      · simp [hw a ha]
      · rcases Int.units_eq_one_or (s a) with h' | h'
        · exact absurd h' ha
        · simp [h']
    rw [e1, e2] at e
    have hsum : ∑ a, Complex.normSq (v a) + ∑ a, Complex.normSq (w a) = 0 := by linarith
    have h0 := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _)
      (Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _)).mp hsum
    have hv0 : ∀ a, v a = 0 := fun a => Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => Complex.normSq_nonneg _).mp h0.1 a (Finset.mem_univ _))
    have hw0 : ∀ a, w a = 0 := fun a => Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => Complex.normSq_nonneg _).mp h0.2 a (Finset.mem_univ _))
    rintro (j | j)
    · rw [← hvj]; exact hv0 _
    · rw [← hwj]; exact hw0 _
  have hc := hli.fintype_card_le_finrank
  rw [Fintype.card_sum, Module.finrank_fin_fun, Fintype.card_subtype_compl, Fintype.card_fin] at hc
  have : Fintype.card {j // s j = 1} ≤ N := by
    simpa using Fintype.card_subtype_le (fun j => s j = 1)
  omega
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {N : ℕ}
theorem sgM_mul_self (s : Fin N → ℤˣ) : sgM s * sgM s = 1 := by
  rw [sgM, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext a
  rcases Int.units_eq_one_or (s a) with h | h <;> simp [h]
theorem sgM_conjTranspose (s : Fin N → ℤˣ) : (sgM s)ᴴ = sgM s := by
  rw [sgM, diagonal_conjTranspose]; congr 1; ext a; simp
theorem offDiagonal_eq_zero_of_unit_conj {B : Matrix (Fin N) (Fin N) ℂ} {l : Fin N → ℂ} (hl : Function.Injective l) (h1 : ∀ j, ‖l j‖ = 1)
    {j k : Fin N} (e : B j k = star (l j) * B j k * l k) (hjk : j ≠ k) : B j k = 0 := by
  by_contra h
  have h3 : star (l j) * l k = 1 := by
    have : B j k * (star (l j) * l k) = B j k * 1 := by rw [mul_one]; linear_combination -e
    exact mul_left_cancel₀ h this
  have hn : star (l j) * l j = 1 := by
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1 j]; norm_num
  exact hjk (hl (calc l j = l j * (star (l j) * l k) := by rw [h3, mul_one]
      _ = (star (l j) * l j) * l k := by ring
      _ = l k := by rw [hn, one_mul]))
theorem mul_sgM_mul_conjTranspose_of_unitary (s : Fin N → ℤˣ) {y : Matrix (Fin N) (Fin N) ℂ} (h : yᴴ * sgM s * y = sgM s) :
    y * sgM s * yᴴ = sgM s := by
  have h1 : yᴴ * (sgM s * y * sgM s) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, sgM_mul_self]
  have h2 := mul_eq_one_comm.mp h1
  calc y * sgM s * yᴴ = sgM s * ((sgM s * y * sgM s) * yᴴ) := by
        simp only [← Matrix.mul_assoc, sgM_mul_self, Matrix.one_mul]
    _ = sgM s := by rw [h2, Matrix.mul_one]
theorem perm_of_card (s e : Fin N → ℤˣ) (h : Fintype.card {j // e j = 1} = Fintype.card {j // s j = 1}) :
    ∃ σ : Fin N ≃ Fin N, ∀ j, e (σ j) = s j := by
  have h2 : Fintype.card {j // ¬ s j = 1} = Fintype.card {j // ¬ e j = 1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h]
  let e1 := Fintype.equivOfCardEq h.symm
  let e2 := Fintype.equivOfCardEq h2
  refine ⟨(Equiv.sumCompl (fun j => s j = 1)).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl _)), fun j => ?_⟩
  by_cases hj : s j = 1
  · have := (e1 ⟨j, hj⟩).2
    simp [Equiv.sumCompl, hj, this]
  · simp only [Equiv.trans_apply, Equiv.sumCompl, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, dif_neg hj,
      Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
    have a := (e2 ⟨j, hj⟩).2
    rcases Int.units_eq_one_or (s j) with h' | h'
    · exact absurd h' hj
    · rcases Int.units_eq_one_or (e (e2 ⟨j, hj⟩).1) with h'' | h''
      · exact absurd h'' a
      · exact h''.trans h'.symm
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {N : ℕ}
theorem exists_unitary_diagonalisation_sgM (s : Fin N → ℤˣ) (X : Matrix (Fin N) (Fin N) ℂ) (hX : X * sgM s * Xᴴ = sgM s)
    (hsep : X.charpoly.Separable) (hu : ∀ z, X.charpoly.IsRoot z → ‖z‖ = 1) :
    ∃ y : Matrix (Fin N) (Fin N) ℂ, IsUnit y.det ∧ y * sgM s * yᴴ = sgM s ∧ ∃ l : Fin N → ℂ, (∀ j, ‖l j‖ = 1) ∧
      (∀ j k, j ≠ k → l j ≠ l k) ∧ X * y = y * diagonal l := by
  have hXH : Xᴴ * sgM s * X = sgM s := by
    have h1 : X * (sgM s * Xᴴ * sgM s) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hX, sgM_mul_self]
    have h2 := mul_eq_one_comm.mp h1
    calc Xᴴ * sgM s * X = sgM s * ((sgM s * Xᴴ * sgM s) * X) := by
          simp only [← Matrix.mul_assoc, sgM_mul_self, Matrix.one_mul]
      _ = sgM s := by rw [h2, Matrix.mul_one]
  obtain ⟨P, l, hP, hl, hr, hMP⟩ := eig _ hsep
  have h1 : ∀ j, ‖l j‖ = 1 := fun j => hu _ (hr j)
  set B := Pᴴ * sgM s * P with hBdef
  have hB : B = (diagonal l)ᴴ * B * diagonal l := by
    calc B = (X * P)ᴴ * sgM s * (X * P) := by
          have key : Xᴴ * sgM s * X * P = sgM s * P := by rw [hXH]
          rw [hBdef, conjTranspose_mul, Matrix.mul_assoc Pᴴ (sgM s), ← key]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMP, conjTranspose_mul]; simp only [hBdef, Matrix.mul_assoc]
  have hD : B = diagonal fun j => B j j := by
    ext j k
    by_cases h : j = k
    · subst h; simp
    · rw [diagonal_apply_ne _ h]
      refine offDiagonal_eq_zero_of_unit_conj hl h1 ?_ h
      conv_lhs => rw [hB]
      rw [mul_diagonal, diagonal_conjTranspose, diagonal_mul]; rfl
  have hBH : Bᴴ = B := by rw [hBdef, conjTranspose_mul, conjTranspose_mul, sgM_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  have hre : ∀ j, B j j = ((B j j).re : ℂ) := fun j => by
    have := congrFun (congrFun hBH j) j
    rw [conjTranspose_apply] at this
    exact (Complex.conj_eq_iff_re.mp this).symm
  have hBu : IsUnit B.det := by
    rw [hBdef, det_mul, det_mul, det_conjTranspose]
    refine (hP.star.mul ?_).mul hP
    rw [sgM, det_diagonal]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun a _ => by
      rcases Int.units_eq_one_or (s a) with h | h <;> simp [h])
  have hd : ∀ j, (B j j).re ≠ 0 := by
    intro j h0
    rw [hD, det_diagonal] at hBu
    exact (Finset.prod_ne_zero_iff.mp hBu.ne_zero) j (Finset.mem_univ _) (by rw [hre j, h0]; simp)
  let ε : Fin N → ℤˣ := fun j => if 0 < (B j j).re then 1 else -1
  let c : Fin N → ℂ := fun j => ((Real.sqrt |(B j j).re|)⁻¹ : ℝ)
  have hc : star c = c := by ext j; simp [c]
  set P' := P * diagonal c with hP'
  have hcu : IsUnit (diagonal c).det := by
    rw [det_diagonal]
    refine Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    simp only [c, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
    exact (Real.sqrt_pos.mpr (abs_pos.mpr (hd j))).ne'
  have hP'u : IsUnit P'.det := by rw [hP', det_mul]; exact hP.mul hcu
  have hP'S : P'ᴴ * sgM s * P' = sgM ε := by
    rw [hP', conjTranspose_mul, diagonal_conjTranspose, hc]
    calc diagonal c * Pᴴ * sgM s * (P * diagonal c) = diagonal c * B * diagonal c := by
          simp only [hBdef, Matrix.mul_assoc]
      _ = diagonal c * (diagonal fun j => B j j) * diagonal c := by rw [← hD]
      _ = _ := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal, sgM]; congr 1; ext j
        have hs0 : 0 < Real.sqrt |(B j j).re| := Real.sqrt_pos.mpr (abs_pos.mpr (hd j))
        have hsq := Real.sq_sqrt (abs_nonneg (B j j).re)
        rw [hre j]
        simp only [c, ε]
        have key : ∀ t x : ℝ, 0 < t → x ≠ 0 → t ^ 2 = |x| →
            ((t⁻¹ : ℝ) : ℂ) * (x : ℂ) * ((t⁻¹ : ℝ) : ℂ) = (((if 0 < x then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℂ) := by
          intro t x ht hx h2
          have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
          rcases lt_or_gt_of_ne hx with hn | hp
          · rw [if_neg (not_lt.mpr hn.le), abs_of_neg hn] at *
            push_cast; field_simp
            have : ((t ^ 2 : ℝ) : ℂ) = ((-x : ℝ) : ℂ) := by rw [h2]
            push_cast at this; linear_combination this
          · rw [if_pos hp, abs_of_pos hp] at *
            push_cast; field_simp
            have : ((t ^ 2 : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by rw [h2]
            push_cast at this; linear_combination -this
        exact key _ _ hs0 (hd j) hsq
  have hXP' : X * P' = P' * diagonal l := by
    rw [hP', ← Matrix.mul_assoc, hMP, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul_diagonal,
      diagonal_mul_diagonal]; congr 2; ext j; ring
  have le1 := sylvester_card_pos_le s ε P' hP'S
  have hinv : (P'⁻¹)ᴴ * sgM ε * P'⁻¹ = sgM s := by
    rw [← hP'S]
    have hi : P' * P'⁻¹ = 1 := mul_nonsing_inv _ hP'u
    have hi' : (P'⁻¹)ᴴ * P'ᴴ = 1 := by rw [← conjTranspose_mul, hi, conjTranspose_one]
    calc (P'⁻¹)ᴴ * (P'ᴴ * sgM s * P') * P'⁻¹ = ((P'⁻¹)ᴴ * P'ᴴ) * sgM s * (P' * P'⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = sgM s := by rw [hi, hi', Matrix.one_mul, Matrix.mul_one]
  have le2 := sylvester_card_pos_le ε s _ hinv
  obtain ⟨σ, hσ⟩ := perm_of_card s ε (le_antisymm le1 le2)
  refine ⟨P'.submatrix id σ, ?_, ?_, l ∘ σ, fun j => h1 _, fun j k h e => h (σ.injective (hl e)), ?_⟩
  · rw [det_permute']
    refine IsUnit.mul ?_ hP'u
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · apply mul_sgM_mul_conjTranspose_of_unitary
    have : (P'.submatrix id σ)ᴴ * sgM s * P'.submatrix id σ = (P'ᴴ * sgM s * P').submatrix σ σ := by
      ext a b; simp [Matrix.mul_apply, conjTranspose_apply]
    rw [this, hP'S, sgM, sgM, submatrix_diagonal_equiv]; congr 1; ext j; simp [hσ]
  · have e2 : X * P'.submatrix id σ = (X * P').submatrix id σ := by ext; simp [Matrix.mul_apply]
    rw [e2, hXP']; ext a b; simp [mul_diagonal]
end UnitaryBaseChange.UnitaryGeometricSide
end
end
