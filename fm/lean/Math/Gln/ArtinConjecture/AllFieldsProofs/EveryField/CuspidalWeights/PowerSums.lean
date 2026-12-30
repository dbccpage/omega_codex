import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassicalPointWeights.Pow
open Polynomial

variable {N : ℕ}

def ofRoots {K : Type} [CommRing K] (r : Fin N → K) : K[X] := ∏ i, (X - C (r i))

theorem ofRoots_eq {K : Type} [CommRing K] (r : Fin N → K) :
    ofRoots r = ((Finset.univ.val.map r).map fun t => X - C t).prod := by
  rw [Multiset.map_map]; rfl

theorem esymm_coeff {K : Type} [CommRing K] (r : Fin N → K) {k : ℕ} (hk : k ≤ N) :
    MvPolynomial.aeval r (MvPolynomial.esymm (Fin N) ℤ k) = (-1) ^ k * (ofRoots r).coeff (N - k) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, ofRoots_eq, Multiset.prod_X_sub_C_coeff _ (by simp), Multiset.card_map,
    Finset.card_val, Finset.card_univ, Fintype.card_fin, Nat.sub_sub_self hk, ← mul_assoc, ← mul_pow]
  simp

theorem psum_aeval {K : Type} [CommRing K] (r : Fin N → K) (k : ℕ) :
    MvPolynomial.aeval r (MvPolynomial.psum (Fin N) ℤ k) = ∑ i, r i ^ k := by
  simp [MvPolynomial.psum]

theorem esymm_zero_of_lt {K : Type} [CommRing K] (r : Fin N → K) {k : ℕ} (hk : N < k) :
    MvPolynomial.aeval r (MvPolynomial.esymm (Fin N) ℤ k) = 0 := by
  rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.2 (by simpa using hk), Finset.sum_empty, map_zero]

theorem exists_psum {R K L : Type} [CommRing R] [CommRing K] [CommRing L] (f : R →+* K) (g : R →+* L) (q : R[X])
    (r : Fin N → K) (s : Fin N → L) (hr : q.map f = ofRoots r) (hs : q.map g = ofRoots s) (k : ℕ) :
    ∃ a, f a = ∑ i, r i ^ k ∧ g a = ∑ i, s i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨N, by simp, by simp⟩
    let E : ℕ → R := fun k => if k ≤ N then (-1) ^ k * q.coeff (N - k) else 0
    have he : ∀ {M : Type} [CommRing M] (h : R →+* M) (t : Fin N → M), q.map h = ofRoots t → ∀ a,
        MvPolynomial.aeval t (MvPolynomial.esymm (Fin N) ℤ a) = h (E a) := by
      intro M _ h t ht a
      by_cases ha : a ≤ N
      · rw [esymm_coeff t ha, ← ht, coeff_map]; simp [E, ha]
      · rw [esymm_zero_of_lt t (by omega)]; simp [E, ha]
    choose P hPf hPg using ih
    refine ⟨(-1) ^ (k + 1) * k * E k - ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 ∈ Set.Ioo 0 k),
      (-1) ^ a.1 * E a.1 * (if h : a.2 < k then P a.2 h else 0), ?_, ?_⟩
    all_goals
      rw [← psum_aeval, MvPolynomial.psum_eq_mul_esymm_sub_sum _ _ k hk, map_sub, map_sub, map_sum, map_sum]
      congr 1
      · simp [he f r hr, he g s hs]
      · refine Finset.sum_congr rfl fun a ha => ?_
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at ha
        simp [he f r hr, he g s hs, psum_aeval, hPf, hPg, show a.2 < k by omega]

theorem eval_charpoly' {K : Type} [CommRing K] (M : Matrix (Fin N) (Fin N) K) (c : K) :
    (M.charpoly).eval c = (Matrix.scalar (Fin N) c - M).det := by
  rw [Matrix.eval_charpoly]

theorem trace_pow {K : Type} [Field K] [IsAlgClosed K] (M : Matrix (Fin N) (Fin N) K) (r : Fin N → K)
    (hr : M.charpoly = ofRoots r) (i : ℕ) : (M ^ i).trace = ∑ l, r l ^ i := by
  classical
  have hlin : ∀ b, (M - Matrix.scalar (Fin N) b).det = ∏ l, (r l - b) := fun b => by
    rw [← neg_sub, Matrix.det_neg, ← eval_charpoly', hr, ofRoots, eval_prod, Fintype.card_fin]
    simp only [eval_sub, eval_X, eval_C]
    rw [show (∏ l, (r l - b)) = ∏ l, (-1) * (b - r l) from Finset.prod_congr rfl fun l _ => by ring, Finset.prod_mul_distrib]
    simp
  have hdet : ∀ q : K[X], (aeval M q).det = ∏ l, q.eval (r l) := fun q => by
    conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
    conv_rhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
    generalize q.roots = R
    rw [map_mul, Matrix.det_mul, aeval_C, Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal]
    simp only [eval_mul, eval_C, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    · simp
    induction R using Multiset.induction with
    | empty => simp
    | cons b R ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, Matrix.det_mul, eval_mul, Finset.prod_mul_distrib, ih]
      congr 1
      simpa [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def] using hlin b
  have hpoly : (M ^ i).charpoly = ofRoots fun l => r l ^ i := by
    refine Polynomial.funext fun c => ?_
    rw [eval_charpoly', ofRoots, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    have := hdet (C c - X ^ i)
    simp only [eval_sub, eval_C, eval_pow, eval_X] at this
    rw [← this]
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal]
  rw [Matrix.trace_eq_sum_roots_charpoly, hpoly, ofRoots_eq, roots_multiset_prod_X_sub_C]
  rfl

theorem esymm_continuous {X K : Type} [TopologicalSpace X] [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    (r : X → Fin N → K) (h : ∀ k, Continuous fun x => ∑ i, r x i ^ k) (k : ℕ) :
    Continuous fun x => MvPolynomial.aeval (r x) (MvPolynomial.esymm (Fin N) ℤ k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [MvPolynomial.esymm_zero, continuous_const]
    have e : ∀ x, MvPolynomial.aeval (r x) (MvPolynomial.esymm (Fin N) ℤ k) = (k : K)⁻¹ * ((-1) ^ (k + 1) *
        ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k),
          (-1) ^ a.1 * MvPolynomial.aeval (r x) (MvPolynomial.esymm (Fin N) ℤ a.1) * ∑ i, r x i ^ a.2) := fun x => by
      have h1 := congrArg (MvPolynomial.aeval (r x)) (MvPolynomial.mul_esymm_eq_sum (Fin N) ℤ k)
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, psum_aeval] at h1
      rw [← h1, inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')]
    simp only [e]
    refine continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun a ha => ?_))
    exact (continuous_const.mul (ih _ (Finset.mem_filter.1 ha).2)).mul (h _)

theorem coeff_continuous {X K : Type} [TopologicalSpace X] [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    (r : X → Fin N → K) (h : ∀ k, Continuous fun x => ∑ i, r x i ^ k) {j : ℕ} (hj : j ≤ N) :
    Continuous fun x => (ofRoots (r x)).coeff j := by
  have e : ∀ x, (ofRoots (r x)).coeff j = (-1) ^ (N - j) * MvPolynomial.aeval (r x) (MvPolynomial.esymm (Fin N) ℤ (N - j)) := fun x => by
    rw [esymm_coeff _ (by omega), ← mul_assoc, ← mul_pow, Nat.sub_sub_self hj]
    simp
  simp only [e]
  exact continuous_const.mul (esymm_continuous r h _)

def comp {K : Type} [CommRing K] (N : ℕ) (q : K[X]) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i k => if k.1 + 1 = N then -q.coeff i else if i.1 = k.1 + 1 then 1 else 0

theorem comp_charpoly {K : Type} [Field K] (q : K[X]) (hq : q.Monic) (hd : q.natDegree = N) :
    (comp N q).charpoly = q := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [hq.natDegree_eq_zero.1 hd]; simp [Matrix.charpoly]
  set Cm := comp N q with hC
  let e0 : Fin N → K := Pi.single ⟨0, hN⟩ 1
  have hpow : ∀ i : Fin N, Matrix.mulVec (Cm ^ (i : ℕ)) e0 = Pi.single i 1 := by
    rintro ⟨i, hi⟩
    induction i with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ i ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), Matrix.mulVec_single_one]
      ext l
      simp [Cm, comp, Pi.single_apply, Fin.ext_iff, show i + 1 ≠ N by omega]
  have htop : Matrix.mulVec (Cm ^ N) e0 = fun l : Fin N => -q.coeff l := by
    refine (congrArg (fun j => Matrix.mulVec (Cm ^ j) e0) (show N = (N - 1) + 1 by omega)).trans ?_
    rw [pow_succ', ← Matrix.mulVec_mulVec, hpow ⟨N - 1, by omega⟩, Matrix.mulVec_single_one]
    ext l
    simp [Cm, comp, show N - 1 + 1 = N by omega]
  have hev : ∀ s : K[X], s.natDegree ≤ N →
      Matrix.mulVec (aeval Cm s) e0 = (fun l : Fin N => s.coeff l) + s.coeff N • fun l : Fin N => -q.coeff l := by
    intro s hs
    rw [aeval_eq_sum_range' (n := N + 1) (by omega), Matrix.sum_mulVec, Finset.sum_range_succ, Finset.sum_range, Matrix.smul_mulVec, htop]
    congr 1
    simp only [Matrix.smul_mulVec, hpow]
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  have hq0 : aeval Cm q = 0 := by
    have h0 : Matrix.mulVec (aeval Cm q) e0 = 0 := by
      rw [hev q hd.le, show q.coeff N = 1 by rw [← hd]; exact hq, one_smul]
      ext l; simp
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← hpow i, Matrix.mulVec_mulVec, show aeval Cm q * Cm ^ (i : ℕ) = Cm ^ (i : ℕ) * aeval Cm q from by
      have hX : Cm ^ (i : ℕ) = aeval Cm ((X : K[X]) ^ (i : ℕ)) := by simp
      rw [hX, ← map_mul, ← map_mul, mul_comm]]
    rw [← Matrix.mulVec_mulVec, h0]
    simp
  by_contra hne
  have hdeg : (Cm.charpoly - q).natDegree ≤ N := by
    refine (natDegree_sub_le _ _).trans ?_
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hd, max_self]
  have hN0 : (Cm.charpoly - q).coeff N = 0 := by
    have h1 : Cm.charpoly.coeff N = 1 := by
      have := Matrix.charpoly_natDegree_eq_dim Cm
      rw [Fintype.card_fin] at this
      exact (congrArg Cm.charpoly.coeff this.symm).trans Cm.charpoly_monic
    have h2 : q.coeff N = 1 := by rw [← hd]; exact hq
    rw [coeff_sub, h1, h2, sub_self]
  have h := hev _ hdeg
  rw [hN0, zero_smul, add_zero, map_sub, Matrix.aeval_self_charpoly, hq0, sub_zero, Matrix.zero_mulVec] at h
  apply hne
  rw [← sub_eq_zero]
  ext l
  rcases lt_trichotomy l N with hl | rfl | hl
  · simpa using (congrFun h ⟨l, hl⟩).symm
  · simpa using hN0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem comp_continuous {X K : Type} [TopologicalSpace X] [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] (q : X → K[X])
    (h : ∀ j < N, Continuous fun x => (q x).coeff j) : Continuous fun x => comp N (q x) := by
  refine continuous_matrix fun i k => ?_
  simp only [comp, Matrix.of_apply]
  split
  · exact (h i i.2).neg
  · exact continuous_const

end ArtinAllFieldsProofs.ClassicalPointWeights.Pow
