import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.Herbrand
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.Statement
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
section
variable {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]
lemma charpoly_dvd_pow_of_aeval_eq_zero {M : Matrix n n F} {R : F[X]} (h : aeval M R = 0) : M.charpoly ∣ R ^ Fintype.card n := by
  set a : Matrix n n F[X] := Matrix.scalar n X with ha
  set b : Matrix n n F[X] := C.mapMatrix M with hb
  have hcm : Commute a b := (Matrix.scalar_commute _ (fun r => Commute.all _ r) _)
  have hsum : R • (1 : Matrix n n F[X]) = ∑ i ∈ Finset.range (R.natDegree + 1), (C (R.coeff i)) • (a ^ i - b ^ i) := by
    have e1 : ∑ i ∈ Finset.range (R.natDegree + 1), (C (R.coeff i)) • b ^ i = 0 := by
      have : ∑ i ∈ Finset.range (R.natDegree + 1), (C (R.coeff i)) • b ^ i = C.mapMatrix (aeval M R) := by
        rw [aeval_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb, ← map_pow]
        ext p q
        simp [Matrix.smul_apply]
      rw [this, h, map_zero]
    have e2 : ∑ i ∈ Finset.range (R.natDegree + 1), (C (R.coeff i)) • a ^ i = R • (1 : Matrix n n F[X]) := by
      have : ∀ i, a ^ i = (X ^ i : F[X]) • (1 : Matrix n n F[X]) := by
        intro i
        rw [ha, ← map_pow, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
      simp only [this, smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      conv_rhs => rw [R.as_sum_range_C_mul_X_pow]
    simp only [smul_sub, Finset.sum_sub_distrib, e1, e2, sub_zero]
  have hd : (a - b) ∣ R • (1 : Matrix n n F[X]) := by
    rw [hsum]
    refine Finset.dvd_sum fun i _ => ?_
    obtain ⟨c, hc⟩ := hcm.sub_dvd_pow_sub_pow i
    exact ⟨(C (R.coeff i)) • c, by rw [hc, Matrix.mul_smul]⟩
  obtain ⟨Q, hQ⟩ := hd
  have := congrArg Matrix.det hQ
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_mul] at this
  exact ⟨Q.det, this⟩
lemma ev_ne {M : Matrix n n F} (hs : M.charpoly.Separable) {e f : F[X]} (he : M.charpoly = f * e) (hf : Irreducible f) :
    aeval M e ≠ 0 := by
  intro h0
  have hsq : Squarefree M.charpoly := hs.squarefree
  have h1 := charpoly_dvd_pow_of_aeval_eq_zero h0
  have hne : Fintype.card n ≠ 0 := by
    intro e0
    have := M.charpoly_natDegree_eq_dim
    rw [e0, he, natDegree_mul hf.ne_zero (by rintro rfl; simp at he; exact M.charpoly_monic.ne_zero he)] at this
    exact hf.natDegree_pos.ne' (by omega)
  have h2 : M.charpoly ∣ e := (hsq.dvd_pow_iff_dvd hne).1 h1
  have hm := M.charpoly_monic
  have he0 : e ≠ 0 := by rintro rfl; simp at he; exact hm.ne_zero he
  have := natDegree_le_of_dvd h2 he0
  rw [he, natDegree_mul hf.ne_zero he0] at this
  have := hf.natDegree_pos
  omega
variable {N : ℕ}
def KrylovMatrix₃ (M : Matrix (Fin N) (Fin N) F) (v : Fin N → F) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun i j => ((M ^ (j : ℕ)).mulVec v) i
lemma Wm_mulVec_eq_sum_smul_pow_mulVec (M : Matrix (Fin N) (Fin N) F) (v c : Fin N → F) :
    (KrylovMatrix₃ M v).mulVec c = (∑ j, c j • M ^ (j : ℕ)).mulVec v := by
  rw [Matrix.sum_mulVec]
  ext i
  rw [Finset.sum_apply]
  show ∑ j : Fin N, ((M ^ (j : ℕ)).mulVec v) i * c j = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
lemma exists_f {P g : F[X]} (hs : Squarefree P) (hP : P ≠ 0) (h : ¬ P ∣ g) : ∃ f e, Irreducible f ∧ P = f * e ∧ ¬ f ∣ g := by
  by_cases hg : g = 0
  · simp [hg] at h
  set d := EuclideanDomain.gcd P g with hd
  have h1 : d ∣ P := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨r, hr⟩ := h1
  have hru : ¬ IsUnit r := by
    intro hu
    have h2 : P ∣ d := by rw [hr]; exact (IsUnit.mul_right_dvd hu).2 dvd_rfl
    exact h (h2.trans (EuclideanDomain.gcd_dvd_right _ _))
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hP hr
  obtain ⟨f, hf, hfr⟩ := WfDvdMonoid.exists_irreducible_factor hru hr0
  obtain ⟨r', hr'⟩ := hfr
  refine ⟨f, d * r', hf, by rw [hr, hr']; ring, fun hfg => ?_⟩
  have : f ∣ d := EuclideanDomain.dvd_gcd ⟨d * r', by rw [hr, hr']; ring⟩ hfg
  obtain ⟨d', hd'⟩ := this
  have := hs f ⟨d' * r', by rw [hr, hr', hd']; ring⟩
  exact hf.not_isUnit this
theorem exists_cyclic {M : Matrix (Fin N) (Fin N) F} (hs : M.charpoly.Separable) : ∃ v, (KrylovMatrix₃ M v).det ≠ 0 := by
  set P := M.charpoly with hP
  have hm : P.Monic := M.charpoly_monic
  have hsq : Squarefree P := hs.squarefree
  have hN : P.natDegree = N := by
    have := M.charpoly_natDegree_eq_dim
    rwa [Fintype.card_fin] at this
  have hPz : aeval M P = 0 := Matrix.aeval_self_charpoly M
  have hex : ∀ f : F[X], ∃ e w, (Irreducible f ∧ f ∣ P) → (P = f * e ∧ (aeval M e).mulVec w ≠ 0) := by
    intro f
    by_cases hf : Irreducible f ∧ f ∣ P
    · obtain ⟨e, he⟩ := hf.2
      have h0 := ev_ne hs he hf.1
      have : ∃ w, (aeval M e).mulVec w ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h0 (Matrix.ext fun i j => by simpa using congrFun (hc (Pi.single j 1)) i)
      obtain ⟨w, hw⟩ := this
      exact ⟨e, w, fun _ => ⟨he, hw⟩⟩
    · exact ⟨0, 0, fun h => absurd h hf⟩
  choose e w hew using hex
  set s : Finset F[X] := (UniqueFactorizationMonoid.normalizedFactors P).toFinset with hsd
  have hsm : ∀ f ∈ s, Irreducible f ∧ f ∣ P := by
    intro f hf
    have := Multiset.mem_toFinset.1 hf
    exact ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor f this,
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors this⟩
  set v : Fin N → F := ∑ f ∈ s, (aeval M (e f)).mulVec (w f) with hv
  have key : ∀ g : F[X], (aeval M g).mulVec v = 0 → P ∣ g := by
    intro g hg
    by_contra hnd
    obtain ⟨f₀, e₀, hf₀, hPe, hfg⟩ := exists_f hsq hm.ne_zero hnd
    set f := normalize f₀ with hfd
    have hassoc : Associated f f₀ := normalize_associated f₀
    have hfi : Irreducible f := hassoc.irreducible_iff.2 hf₀
    have hfP : f ∣ P := hassoc.dvd.trans ⟨e₀, hPe⟩
    have hfs : f ∈ s := by
      refine Multiset.mem_toFinset.2 ?_
      obtain ⟨q, hq, hq'⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hm.ne_zero hfi hfP
      have : q = f := by
        have h1 : normalize q = q := UniqueFactorizationMonoid.normalize_normalized_factor q hq
        have h2 : normalize f = f := by rw [hfd, normalize_idem]
        rw [← h1, ← h2]; exact normalize_eq_normalize_iff.2 ⟨hq'.symm.dvd, hq'.dvd⟩
      rwa [← this]
    have hfg' : ¬ f ∣ g := fun h => hfg (hassoc.symm.dvd.trans h)
    obtain ⟨he, hw⟩ := hew f ⟨hfi, hfP⟩
    have hprod : ∀ f' ∈ s, f' ≠ f → P ∣ e f * e f' := by
      intro f' hf' hne
      obtain ⟨he', -⟩ := hew f' (hsm f' hf')
      have hp' : Prime f' := (hsm f' hf').1.prime
      have hdv : f' ∣ f * e f := he ▸ (hsm f' hf').2
      rcases hp'.dvd_or_dvd hdv with h | h
      · exfalso
        have h1 : Associated f' f := (hsm f' hf').1.associated_of_dvd hfi h
        have n1 : normalize f' = f' := UniqueFactorizationMonoid.normalize_normalized_factor f' (Multiset.mem_toFinset.1 hf')
        have n2 : normalize f = f := by rw [hfd, normalize_idem]
        exact hne (by rw [← n1, ← n2]; exact normalize_eq_normalize_iff.2 ⟨h1.dvd, h1.symm.dvd⟩)
      · obtain ⟨r, hr⟩ := h
        refine ⟨r, ?_⟩
        calc e f * e f' = f' * e f' * r := by rw [hr]; ring
          _ = P * r := by rw [← he']
    have hkill : (aeval M (g * e f * e f)).mulVec (w f) = 0 := by
      have h1 : (aeval M (e f)).mulVec ((aeval M g).mulVec v) = 0 := by rw [hg]; simp
      rw [hv, Matrix.mulVec_sum, Matrix.mulVec_sum] at h1
      rw [Finset.sum_eq_single f] at h1
      · simp only [Matrix.mulVec_mulVec] at h1
        have : aeval M (g * e f * e f) = aeval M (e f) * aeval M g * aeval M (e f) := by
          rw [← map_mul, ← map_mul]; congr 1; ring
        rw [this, Matrix.mul_assoc]; exact h1
      · intro f' hf' hne
        obtain ⟨r, hr⟩ := hprod f' hf' hne
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
        have : e f * g * e f' = P * (g * r) := by
          calc e f * g * e f' = (e f * e f') * g := by ring
            _ = _ := by rw [hr]; ring
        rw [this, map_mul, hPz, zero_mul, Matrix.zero_mulVec]
      · intro h; exact absurd hfs h
    have hcop : IsCoprime f (g * e f) := by
      refine (hfi.coprime_iff_not_dvd).2 fun h => ?_
      rcases hfi.prime.dvd_or_dvd h with h | h
      · exact hfg' h
      · obtain ⟨r, hr⟩ := h
        exact hfi.not_isUnit (hsq f ⟨r, by rw [he, hr]; ring⟩)
    obtain ⟨a, b, hab⟩ := hcop
    have : e f = a * P + b * (g * e f * e f) := by
      calc e f = (a * f + b * (g * e f)) * e f := by rw [hab, one_mul]
        _ = a * (f * e f) + b * (g * e f * e f) := by ring
        _ = _ := by rw [← he]
    apply hw
    have hz : aeval M (a * P) = 0 := by rw [map_mul, hPz, mul_zero]
    rw [this, map_add, Matrix.add_mulVec, hz, Matrix.zero_mulVec, zero_add, map_mul, ← Matrix.mulVec_mulVec, hkill,
      Matrix.mulVec_zero]
  refine ⟨v, fun h0 => ?_⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set g : F[X] := ∑ j : Fin N, C (c j) * X ^ (j : ℕ) with hgd
  have hgv : (aeval M g).mulVec v = 0 := by
    rw [← hc, Wm_mulVec_eq_sum_smul_pow_mulVec]
    congr 1
    simp only [hgd, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  have hdvd := key g hgv
  have hg0 : g ≠ 0 := by
    intro e0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc0
    apply hj
    have := congrArg (fun p => p.coeff (j : ℕ)) e0
    simp only [hgd, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro b _ hb
      rw [if_neg]
      exact fun h => hb (Fin.ext h.symm)
    · simp
  have h1 := degree_le_of_dvd hdvd hg0
  have h2 : g.degree < N := degree_sum_fin_lt c
  rw [degree_eq_natDegree hm.ne_zero, hN] at h1
  exact absurd (h1.trans_lt h2) (lt_irrefl _)
end
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
section
variable {F : Type} [Field F] {N : ℕ}
def comp (N : ℕ) (P : F[X]) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun l j => if (j : ℕ) + 1 < N then (if (l : ℕ) = j + 1 then 1 else 0) else -P.coeff l
lemma pow_succ_eq_sum_companion {A : Type} [Ring A] [Algebra F A] {P : F[X]} (hm : P.Monic) (hn : P.natDegree = N) {x : A}
    (hx : aeval x P = 0) (j : Fin N) : x ^ ((j : ℕ) + 1) = ∑ l : Fin N, (comp N P l j) • x ^ (l : ℕ) := by
  by_cases hj : (j : ℕ) + 1 < N
  · rw [Finset.sum_eq_single (⟨(j : ℕ) + 1, hj⟩ : Fin N)]
    · simp [comp, hj]
    · intro b _ hb
      have : (b : ℕ) ≠ (j : ℕ) + 1 := fun h => hb (Fin.ext h)
      simp [comp, hj, this]
    · simp
  · have hjN : (j : ℕ) + 1 = N := by have := j.2; omega
    have h1 := hm.as_sum
    rw [hn] at h1
    rw [h1, map_add, map_sum] at hx
    simp only [map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hx
    have h2 : ∑ l : Fin N, (comp N P l j) • x ^ (l : ℕ) = -∑ i ∈ Finset.range N, P.coeff i • x ^ i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • x ^ i) N, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [comp, hj]
    rw [h2, hjN]
    exact eq_neg_of_add_eq_zero_left hx
lemma mul_Wm_eq_Wm_mul_comp_charpoly (M : Matrix (Fin N) (Fin N) F) (v : Fin N → F) : M * KrylovMatrix₃ M v = KrylovMatrix₃ M v * comp N M.charpoly := by
  have hm := M.charpoly_monic
  have hn : M.charpoly.natDegree = N := by
    have := M.charpoly_natDegree_eq_dim
    rwa [Fintype.card_fin] at this
  ext i j
  show _ = ((KrylovMatrix₃ M v).mulVec (fun l => comp N M.charpoly l j)) i
  rw [Wm_mulVec_eq_sum_smul_pow_mulVec, ← pow_succ_eq_sum_companion hm hn (Matrix.aeval_self_charpoly M) j, pow_succ']
  show (M.mulVec ((M ^ (j : ℕ)).mulVec v)) i = _
  rw [Matrix.mulVec_mulVec]
lemma cancelR' {A B W : Matrix (Fin N) (Fin N) F} (hD : W.det ≠ 0) (h : A * W = B * W) : A = B := by
  calc A = A * (W * W⁻¹) := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hD), Matrix.mul_one]
    _ = B * (W * W⁻¹) := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
    _ = B := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hD), Matrix.mul_one]
lemma sim {M M' : Matrix (Fin N) (Fin N) F} (hc : M.charpoly = M'.charpoly) {v v' : Fin N → F} (hW : (KrylovMatrix₃ M v).det ≠ 0) :
    M' * (KrylovMatrix₃ M' v' * (KrylovMatrix₃ M v)⁻¹) = (KrylovMatrix₃ M' v' * (KrylovMatrix₃ M v)⁻¹) * M := by
  have e1 := mul_Wm_eq_Wm_mul_comp_charpoly M v
  have e2 := mul_Wm_eq_Wm_mul_comp_charpoly M' v'
  rw [← hc] at e2
  refine cancelR' hW ?_
  calc _ = (M' * KrylovMatrix₃ M' v') * ((KrylovMatrix₃ M v)⁻¹ * KrylovMatrix₃ M v) := by simp only [Matrix.mul_assoc]
    _ = KrylovMatrix₃ M' v' * comp N M.charpoly := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hW), Matrix.mul_one, e2]
    _ = KrylovMatrix₃ M' v' * ((KrylovMatrix₃ M v)⁻¹ * KrylovMatrix₃ M v) * comp N M.charpoly := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hW), Matrix.mul_one]
    _ = KrylovMatrix₃ M' v' * (KrylovMatrix₃ M v)⁻¹ * (KrylovMatrix₃ M v * comp N M.charpoly) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← e1]; simp only [Matrix.mul_assoc]
lemma eq_of_vec {A B M : Matrix (Fin N) (Fin N) F} {v : Fin N → F} (hW : (KrylovMatrix₃ M v).det ≠ 0) (hA : A * M = M * A) (hB : B * M = M * B)
    (h : A.mulVec v = B.mulVec v) : A = B := by
  refine cancelR' hW ?_
  have hp : ∀ {T : Matrix (Fin N) (Fin N) F}, T * M = M * T → ∀ k : ℕ, T * M ^ k = M ^ k * T := by
    intro T hT k
    exact (show Commute T M from hT).pow_right k
  ext i j
  show (A.mulVec (fun l => KrylovMatrix₃ M v l j)) i = (B.mulVec (fun l => KrylovMatrix₃ M v l j)) i
  have hcol : (fun l => KrylovMatrix₃ M v l j) = (M ^ (j : ℕ)).mulVec v := rfl
  rw [hcol, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hp hA, hp hB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
lemma comm_poly {t M : Matrix (Fin N) (Fin N) F} {v : Fin N → F} (hW : (KrylovMatrix₃ M v).det ≠ 0) (h : t * M = M * t) :
    t = ∑ j : Fin N, ((KrylovMatrix₃ M v)⁻¹.mulVec (t.mulVec v)) j • M ^ (j : ℕ) := by
  set c := (KrylovMatrix₃ M v)⁻¹.mulVec (t.mulVec v) with hc
  refine eq_of_vec hW h ?_ ?_
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_succ']
  · rw [← Wm_mulVec_eq_sum_smul_pow_mulVec, hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hW), Matrix.one_mulVec]
lemma comm_comm {t t' M : Matrix (Fin N) (Fin N) F} {v : Fin N → F} (hW : (KrylovMatrix₃ M v).det ≠ 0) (h : t * M = M * t)
    (h' : t' * M = M * t') : t * t' = t' * t := by
  have e1 := comm_poly hW h
  have e2 := comm_poly hW h'
  rw [e1, e2]
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact ((Commute.refl M).pow_pow _ _).smul_left _ |>.smul_right _
end
section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : Type} [Fintype n] [DecidableEq n]
def IsIntegralMatrixRoot (M : Matrix n n K) : Prop := ∃ R : K[X], R.Monic ∧ IsIntegralPolynomial R ∧ aeval M R = 0
lemma IsIntegralPolynomial.pow {R : K[X]} (h : IsIntegralPolynomial R) (k : ℕ) : IsIntegralPolynomial (R ^ k) := by
  induction k with
  | zero => intro n; rw [pow_zero, coeff_one]; split_ifs <;> simp
  | succ k ih => rw [pow_succ]; exact ih.mul h
lemma IsIntegralMatrixRoot.cp {M : Matrix n n K} (h : IsIntegralMatrixRoot M) : IsIntegralPolynomial M.charpoly := by
  obtain ⟨R, r1, r2, r3⟩ := h
  obtain ⟨Q, hQ⟩ := charpoly_dvd_pow_of_aeval_eq_zero r3
  have hm := M.charpoly_monic
  have hp : (M.charpoly * Q).Monic := by rw [← hQ]; exact r1.pow _
  have hq : Q.Monic := hm.of_mul_monic_left hp
  exact (IsIntegralPolynomial.of_mul hm hq (by rw [← hQ]; exact r2.pow _)).1
lemma IsIntegralMatrixRoot.isIntegralMatrixRoot_of_charpoly {M : Matrix n n K} (h : IsIntegralPolynomial M.charpoly) : IsIntegralMatrixRoot M :=
  ⟨_, M.charpoly_monic, h, Matrix.aeval_self_charpoly M⟩
lemma IsIntegralMatrixRoot.of_IM {M : Matrix n n K} (h : IsIntegralMatrix₁₁ M) : IsIntegralMatrixRoot M := IsIntegralMatrixRoot.isIntegralMatrixRoot_of_charpoly h.charpoly
lemma exists_monic_lift_of_integral {P : K[X]} (hm : P.Monic) (hi : IsIntegralPolynomial P) : ∃ Q : (oK K)[X], Q.map (oK K).subtype = P ∧ Q.Monic := by
  have hl : P ∈ lifts (oK K).subtype := by
    rw [lifts_iff_coeff_lifts]
    intro k
    exact ⟨⟨P.coeff k, hi k⟩, rfl⟩
  obtain ⟨Q, q1, q2, q3⟩ := lifts_and_natDegree_eq_and_monic hl hm
  exact ⟨Q, q1, q3⟩
lemma IsIntegralMatrixRoot.int {M : Matrix n n K} : IsIntegralMatrixRoot M ↔ IsIntegral (oK K) M := by
  constructor
  · rintro ⟨R, r1, r2, r3⟩
    obtain ⟨Q, q1, q2⟩ := exists_monic_lift_of_integral r1 r2
    refine ⟨Q, q2, ?_⟩
    have : aeval M (Q.map (algebraMap (oK K) K)) = aeval M Q := aeval_map_algebraMap K M Q
    have e : Q.map (algebraMap (oK K) K) = R := q1
    rw [e, r3] at this
    exact this.symm
  · rintro ⟨Q, q1, q2⟩
    refine ⟨Q.map (oK K).subtype, q1.map _, fun k => by rw [coeff_map]; exact (Q.coeff k).2, ?_⟩
    have : aeval M (Q.map (algebraMap (oK K) K)) = aeval M Q := aeval_map_algebraMap K M Q
    exact this.trans q2
lemma IsIntegralMatrixRoot.mul {a b : Matrix n n K} (hc : a * b = b * a) (ha : IsIntegralMatrixRoot a) (hb : IsIntegralMatrixRoot b) : IsIntegralMatrixRoot (a * b) := by
  rw [IsIntegralMatrixRoot.int] at *
  have hcomm : ∀ x ∈ ({a, b} : Set (Matrix n n K)), ∀ y ∈ ({a, b} : Set (Matrix n n K)), x * y = y * x := by
    rintro x (rfl | rfl) y (rfl | rfl)
    · rfl
    · exact hc
    · exact hc.symm
    · rfl
  letI := Algebra.adjoinCommRingOfComm (oK K) (fun a_ ha_ b_ hb_ _ => (hcomm) a_ ha_ b_ hb_)
  let S := Algebra.adjoin (oK K) ({a, b} : Set (Matrix n n K))
  have ma : a ∈ S := Algebra.subset_adjoin (by simp)
  have mb : b ∈ S := Algebra.subset_adjoin (by simp)
  have inj : Function.Injective S.val := Subtype.val_injective
  have ia : IsIntegral (oK K) (⟨a, ma⟩ : S) := (isIntegral_algHom_iff S.val inj).1 ha
  have ib : IsIntegral (oK K) (⟨b, mb⟩ : S) := (isIntegral_algHom_iff S.val inj).1 hb
  exact (ia.mul ib).map S.val
lemma IsIntegralMatrixRoot.trace {M : Matrix n n K} (h : IsIntegralMatrixRoot M) : ‖M.trace‖ ≤ 1 := by
  by_cases hn : Nonempty n
  · rw [Matrix.trace_eq_neg_charpoly_coeff, norm_neg]; exact h.cp _
  · have : IsEmpty n := not_nonempty_iff.1 hn
    simp [Matrix.trace]
end
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [Field K] {N : ℕ}
theorem tr_data {M M' : Matrix (Fin N) (Fin N) K} (h : M * M' = 1) (hs : M.charpoly.Separable) :
    ∃ z : Fin N → AlgebraicClosure K, Function.Injective z ∧ (∀ k, z k ≠ 0) ∧
      M.charpoly.map (algebraMap K (AlgebraicClosure K)) = ∏ k, (X - C (z k)) ∧
      algebraMap K (AlgebraicClosure K) M.det = ∏ k, z k ∧
      ∀ i j : ℕ, algebraMap K (AlgebraicClosure K) (M' ^ i * M ^ j).trace = ∑ k, ((z k)⁻¹) ^ i * (z k) ^ j := by
  set L := AlgebraicClosure K
  set φ : K →+* L := algebraMap K L with hφ
  set P := M.charpoly with hP
  have hm : P.Monic := M.charpoly_monic
  have hN : P.natDegree = N := by
    have := M.charpoly_natDegree_eq_dim
    rwa [Fintype.card_fin] at this
  set fP := P.map φ with hfP
  have hsep : fP.Separable := hs.map
  have hsp : fP.Splits := IsAlgClosed.splits _
  have hnd : fP.roots.Nodup := nodup_roots hsep
  set s := fP.roots.toFinset with hsd
  have hc : s.card = N := by
    rw [hsd, Multiset.toFinset_card_of_nodup hnd, ← hsp.natDegree_eq_card_roots, hfP, natDegree_map, hN]
  let e := s.equivFinOfCardEq hc
  let z : Fin N → L := fun i => (e.symm i).1
  have zinj : Function.Injective z := Subtype.val_injective.comp e.symm.injective
  have hprod : fP = ∏ k, (X - C (z k)) := by
    have h1 : fP = (fP.roots.map (fun a => X - C a)).prod := hsp.eq_prod_roots_of_monic (hm.map φ)
    have h2 : (fP.roots.map (fun a => X - C a)).prod = ∏ x ∈ s, (X - C x) := by
      rw [Finset.prod, hsd, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
    rw [h1, h2, ← Finset.prod_coe_sort]
    exact (Equiv.prod_comp e.symm (fun x : s => (X - C (x : L)))).symm
  set Mφ := M.map φ with hMφ
  set Mφ' := M'.map φ with hMφ'
  have hinv : Mφ * Mφ' = 1 := by
    have := congrArg (fun A => A.map φ) h
    simpa [Matrix.map_mul, hMφ, hMφ'] using this
  set D : Matrix (Fin N) (Fin N) L := Matrix.diagonal z with hD
  have cM : Mφ.charpoly = fP := by rw [hMφ, Matrix.charpoly_map]
  have cD : D.charpoly = fP := by rw [hD, Matrix.charpoly_diagonal, hprod]
  obtain ⟨v, hv⟩ := exists_cyclic (M := Mφ) (by rw [cM]; exact hsep)
  obtain ⟨v', hv'⟩ := exists_cyclic (M := D) (by rw [cD]; exact hsep)
  set T := KrylovMatrix₃ D v' * (KrylovMatrix₃ Mφ v)⁻¹ with hT
  have hTs : D * T = T * Mφ := sim (cM.trans cD.symm) hv
  have hTd : T.det ≠ 0 := by
    rw [hT, Matrix.det_mul, Matrix.det_nonsing_inv]
    refine mul_ne_zero hv' ?_
    rw [Ring.inverse_eq_inv']; exact inv_ne_zero hv
  have dM : Mφ.det ≠ 0 := by
    intro e0
    have := congrArg Matrix.det hinv
    rw [Matrix.det_mul, e0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have dD : D.det = Mφ.det := by
    have := congrArg Matrix.det hTs
    rw [Matrix.det_mul D T, Matrix.det_mul T Mφ, mul_comm D.det] at this
    exact mul_left_cancel₀ hTd this
  have dφ : φ M.det = ∏ k, z k := by
    rw [← Matrix.det_diagonal, ← hD, dD, hMφ]
    exact (RingHom.map_det φ M).trans rfl
  have zn : ∀ k, z k ≠ 0 := by
    have h0 : ∏ k, z k ≠ 0 := by rw [← Matrix.det_diagonal, ← hD, dD]; exact dM
    exact fun k => (Finset.prod_ne_zero_iff.1 h0) k (Finset.mem_univ _)
  set Y : Matrix (Fin N) (Fin N) L := Matrix.diagonal (fun k => (z k)⁻¹) with hY
  have YD : Y * D = 1 := by
    rw [hY, hD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; exact inv_mul_cancel₀ (zn k)
  have s1 : SemiconjBy T Mφ D := hTs.symm
  have s2 : SemiconjBy T Mφ' Y := by
    show T * Mφ' = Y * T
    calc T * Mφ' = (Y * D) * T * Mφ' := by rw [YD, Matrix.one_mul]
      _ = Y * (D * T) * Mφ' := by simp only [Matrix.mul_assoc]
      _ = Y * T * (Mφ * Mφ') := by rw [hTs]; simp only [Matrix.mul_assoc]
      _ = Y * T := by rw [hinv, Matrix.mul_one]
  refine ⟨z, zinj, zn, hprod, dφ, fun i j => ?_⟩
  have s3 : SemiconjBy T (Mφ' ^ i * Mφ ^ j) (Y ^ i * D ^ j) := (s2.pow_right i).mul_right (s1.pow_right j)
  have hTi : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hTd)
  have htr : (Mφ' ^ i * Mφ ^ j).trace = (Y ^ i * D ^ j).trace := by
    have e1 : T * (Mφ' ^ i * Mφ ^ j) * T⁻¹ = Y ^ i * D ^ j := by
      rw [s3.eq, Matrix.mul_assoc, hTi, Matrix.mul_one]
    have e2 : (T * (Mφ' ^ i * Mφ ^ j) * T⁻¹).trace = (Mφ' ^ i * Mφ ^ j).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hTd), Matrix.one_mul]
    rw [← e1, e2]
  have hmap : φ (M' ^ i * M ^ j).trace = (Mφ' ^ i * Mφ ^ j).trace := by
    rw [Matrix.trace, map_sum, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (M' ^ i * M ^ j).map φ = Mφ' ^ i * Mφ ^ j := by
      rw [Matrix.map_mul, hMφ, hMφ']
      congr 1
      · exact (map_pow φ.mapMatrix M' i)
      · exact (map_pow φ.mapMatrix M j)
    rw [Matrix.diag_apply, Matrix.diag_apply, ← this]; rfl
  rw [hmap, htr, hY, hD, Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  rfl
def TraceHankelMatrix (M : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => (M ^ ((i : ℕ) + j)).trace
def MixedTraceGramMatrix (M M' : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => (M' ^ (i : ℕ) * M ^ (j : ℕ)).trace
lemma prod_off {L : Type} [CommRing L] (f : Fin N → Fin N → L) (k : Fin N) :
    ∏ l ∈ Finset.univ.erase k, f k l = (∏ l ∈ Finset.Ioi k, f k l) * ∏ l ∈ Finset.Iio k, f k l := by
  rw [← Finset.prod_union]
  · congr 1
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio]
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim (fun h => h.ne') (fun h => h.ne)⟩
  · refine Finset.disjoint_left.2 fun l h1 h2 => ?_
    exact absurd (Finset.mem_Ioi.1 h1) (not_lt.2 (Finset.mem_Iio.1 h2).le)
lemma prod_swap {L : Type} [CommRing L] (f : Fin N → Fin N → L) :
    ∏ k, ∏ l ∈ Finset.Iio k, f k l = ∏ l, ∏ k ∈ Finset.Ioi l, f k l := by
  refine Finset.prod_comm' ?_
  intro k l
  simp
lemma eval_deriv {L : Type} [Field L] (z : Fin N → L) (k : Fin N) :
    (derivative (∏ l, (X - C (z l)))).eval (z k) = ∏ l ∈ Finset.univ.erase k, (z k - z l) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), derivative_mul]
  simp [eval_prod]
lemma prod_pairs {L : Type} [Field L] (z : Fin N → L) :
    (∏ k, ∏ l ∈ Finset.univ.erase k, (z k - z l)) ^ 2 = (Matrix.vandermonde z).det ^ 4 := by
  have e1 : ∏ k, ∏ l ∈ Finset.univ.erase k, (z k - z l) =
      (∏ k, ∏ l ∈ Finset.Ioi k, (z k - z l)) * (Matrix.vandermonde z).det := by
    simp only [prod_off (fun k l => z k - z l)]
    rw [Finset.prod_mul_distrib, prod_swap (fun k l => z k - z l), Matrix.det_vandermonde]
  have e2 : (∏ k, ∏ l ∈ Finset.Ioi k, (z k - z l)) ^ 2 = (Matrix.vandermonde z).det ^ 2 := by
    rw [Matrix.det_vandermonde, ← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun l _ => ?_
    ring
  rw [e1, mul_pow, e2]; ring
theorem gram_data {M M' : Matrix (Fin N) (Fin N) K} (h : M * M' = 1) (hs : M.charpoly.Separable) :
    (TraceHankelMatrix M).det ≠ 0 ∧ (M.charpoly.resultant (derivative M.charpoly) N (N - 1)) ^ 2 = (TraceHankelMatrix M).det ^ 2 ∧
      (MixedTraceGramMatrix M M').det ^ 2 * M.det ^ (2 * (N - 1)) = (TraceHankelMatrix M).det ^ 2 := by
  obtain ⟨z, zi, zn, zp, zd, zt⟩ := tr_data h hs
  set φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K) with hφ
  have hinj : Function.Injective φ := φ.injective
  set B := Matrix.vandermonde z with hB
  have hBd : B.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 zi
  have hM' : M' * M = 1 := mul_eq_one_comm.1 h
  have hH : φ (TraceHankelMatrix M).det = B.det ^ 2 := by
    have e : (TraceHankelMatrix M).map φ = Bᵀ * B := by
      ext i j
      simp only [Matrix.map_apply, TraceHankelMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hB, Matrix.vandermonde_apply]
      have := zt 0 ((i : ℕ) + j)
      simp only [pow_zero, one_mul] at this
      rw [this]
      exact Finset.sum_congr rfl fun k _ => pow_add _ _ _
    have e2 : φ (TraceHankelMatrix M).det = ((TraceHankelMatrix M).map φ).det := RingHom.map_det φ (TraceHankelMatrix M)
    rw [e2, e, Matrix.det_mul, Matrix.det_transpose]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro e0
    rw [e0, map_zero] at hH
    exact pow_ne_zero 2 hBd hH.symm
  · apply hinj
    have hm := M.charpoly_monic
    have hN : M.charpoly.natDegree = N := by
      have := M.charpoly_natDegree_eq_dim
      rwa [Fintype.card_fin] at this
    set f := M.charpoly.map φ with hf
    have hfm : f.Monic := hm.map φ
    have hfN : f.natDegree = N := by rw [hf, natDegree_map, hN]
    have hf2 : f = ((Finset.univ.val.map z).map (fun a => X - C a)).prod := by
      rw [zp, Multiset.map_map]; rfl
    have hroots : f.roots = Finset.univ.val.map z := by
      rw [hf2, roots_multiset_prod_X_sub_C]
    have hdeg : (derivative f).natDegree ≤ N - 1 := by
      have := natDegree_derivative_le f
      rwa [hfN] at this
    have e1 := resultant_eq_prod_eval f (derivative f) (N - 1) hdeg (IsAlgClosed.splits f)
    rw [hfN, hfm.leadingCoeff, one_pow, one_mul, hroots, Multiset.map_map] at e1
    have e2 : (Finset.univ.val.map ((fun p => eval p (derivative f)) ∘ z)).prod = ∏ k, ∏ l ∈ Finset.univ.erase k, (z k - z l) := by
      show ∏ k, eval (z k) (derivative f) = _
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [zp]; exact eval_deriv z k
    have e3 : φ (M.charpoly.resultant (derivative M.charpoly) N (N - 1)) = f.resultant (derivative f) N (N - 1) := by
      rw [← resultant_map_map, ← derivative_map]
    rw [map_pow, e3, e1, e2, prod_pairs, map_pow, hH]; ring
  · set m := N - 1 with hm
    set Hs : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => (M' ^ m * M ^ ((i : ℕ) + j)).trace with hHs
    have cm : Commute M' M := (show M' * M = M * M' by rw [hM', h])
    have hG : MixedTraceGramMatrix M M' = Hs.submatrix Fin.revPerm id := by
      ext i j
      simp only [MixedTraceGramMatrix, hHs, Matrix.of_apply, Matrix.submatrix_apply, Fin.revPerm_apply, Fin.val_rev, id]
      have hi : (i : ℕ) + 1 ≤ N := i.2
      obtain ⟨a, ha⟩ : ∃ a, m = i + a := ⟨m - i, by omega⟩
      have e1 : N - ((i : ℕ) + 1) = a := by omega
      rw [e1, ha, pow_add, pow_add]
      have e2 : M' ^ (a : ℕ) * M ^ (a : ℕ) = 1 := by rw [← cm.mul_pow, hM', one_pow]
      rw [show M' ^ (i : ℕ) * M' ^ a * (M ^ a * M ^ (j : ℕ)) = M' ^ (i : ℕ) * (M' ^ a * M ^ a) * M ^ (j : ℕ) by
        simp only [Matrix.mul_assoc], e2, Matrix.mul_one]
    have hdet : (MixedTraceGramMatrix M M').det ^ 2 = Hs.det ^ 2 := by
      have e0 : (((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤˣ) : ℤ) : K) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := N))) with e | e <;> simp [e]
      rw [hG, Matrix.det_permute, mul_pow, e0, one_mul]
    have e3 : φ Hs.det = (∏ k, (z k)⁻¹ ^ m) * B.det ^ 2 := by
      have e : Hs.map φ = Bᵀ * (Matrix.diagonal (fun k => (z k)⁻¹ ^ m) * B) := by
        ext i j
        rw [Matrix.mul_apply]
        simp only [Matrix.diagonal_mul, Matrix.map_apply, hHs, Matrix.of_apply, Matrix.transpose_apply, hB, Matrix.vandermonde_apply]
        rw [zt m ((i : ℕ) + j)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_add]; ring
      have e2 : φ Hs.det = (Hs.map φ).det := RingHom.map_det φ Hs
      rw [e2, e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]; ring
    apply hinj
    have e4 : (∏ k, (z k)⁻¹ ^ m) * (∏ k, z k) ^ m = 1 := by
      rw [Finset.prod_pow, ← mul_pow, ← Finset.prod_mul_distrib]
      simp [fun k => inv_mul_cancel₀ (zn k)]
    rw [map_pow, hH, map_mul, map_pow, map_pow, zd]
    have e5 : φ (MixedTraceGramMatrix M M').det ^ 2 = φ Hs.det ^ 2 := by rw [← map_pow, hdet, map_pow]
    rw [e5, e3, two_mul, pow_add]
    calc _ = ((∏ k, (z k)⁻¹ ^ m) * (∏ k, z k) ^ m) ^ 2 * B.det ^ 4 := by ring
      _ = _ := by rw [e4]; ring
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
namespace OrthonormalBasisLattice
variable {K : Type} [NormedField K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V] {q : ℕ} {ϖ : K}

structure Hy (H : V → V → K) (M : AddSubgroup V) : Prop where
  add : ∀ x y z, H x (y + z) = H x y + H x z
  sm : ∀ (c : K) x y, H x (c • y) = c * H x y
  st : ∀ x y, star (H x y) = H y x
  ok : ∀ c : K, ‖c‖ ≤ 1 → ∀ x ∈ M, c • x ∈ M
  dual : ∀ y, y ∈ M ↔ ∀ x ∈ M, ‖H x y‖ ≤ 1
  line : ∀ x, x ≠ 0 → ∃ c : K, c • x ∉ M

namespace Hy
variable {H : V → V → K} {M : AddSubgroup V}

theorem r0 (h : Hy H M) (x : V) : H x 0 = 0 := by simpa using h.sm 0 x 0
theorem l0 (h : Hy H M) (y : V) : H 0 y = 0 := by rw [← h.st y 0, h.r0, star_zero]
theorem addl (h : Hy H M) (x y z : V) : H (x + y) z = H x z + H y z := by
  rw [← h.st z, h.add, star_add, h.st, h.st]
theorem sml (h : Hy H M) (c : K) (x y : V) : H (c • x) y = star c * H x y := by
  rw [← h.st y, h.sm, star_mul', h.st]

theorem ex_ne (h : Hy H M) {x₀ : V} (hx : x₀ ≠ 0) : ∃ x ∈ M, x ≠ 0 := by
  by_contra hc
  push Not at hc
  refine hx (hc _ ((h.dual x₀).2 fun x hx' => ?_))
  rw [hc x hx', h.l0, norm_zero]
  exact zero_le_one

theorem ex_prim (hU : IsUnramifiedQuadratic₂ K q ϖ) (h : Hy H M) {x₀ : V} (hx : x₀ ≠ 0) : ∃ v ∈ M, (ϖ⁻¹ • v) ∉ M := by
  obtain ⟨x, hxM, hx0⟩ := h.ex_ne hx
  obtain ⟨c, hc⟩ := h.line x hx0
  have hϖ : ϖ ≠ 0 := hU.ne
  have ex : ∃ k : ℕ, (ϖ⁻¹) ^ k • x ∉ M := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (1 + ‖c‖)⁻¹ by positivity) hU.lt
    refine ⟨k, fun hm => hc ?_⟩
    have e : c • x = (c * ϖ ^ k) • ((ϖ⁻¹) ^ k • x) := by
      rw [smul_smul, mul_assoc, ← mul_pow, mul_inv_cancel₀ hϖ, one_pow, mul_one]
    rw [e]
    refine h.ok _ ?_ _ hm
    rw [norm_mul, norm_pow]
    calc ‖c‖ * ‖ϖ‖ ^ k ≤ (1 + ‖c‖) * (1 + ‖c‖)⁻¹ :=
          mul_le_mul (by linarith) hk.le (by positivity) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hk := Nat.find_spec ex
  have hk0 : Nat.find ex ≠ 0 := by
    intro e
    rw [e] at hk
    simp only [pow_zero, one_smul] at hk
    exact hk hxM
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hmin := Nat.find_min ex (m := k) (by omega)
  rw [hk'] at hk
  refine ⟨_, not_not.1 hmin, ?_⟩
  rwa [smul_smul, ← pow_succ']

theorem ex_pair (hU : IsUnramifiedQuadratic₂ K q ϖ) (h : Hy H M) {v : V} (hv : v ∈ M) (hn : ϖ⁻¹ • v ∉ M) : ∃ w ∈ M, ‖H w v‖ = 1 := by
  have h3 := (h.dual _).not.1 hn
  push Not at h3
  obtain ⟨w, hw, e⟩ := h3
  refine ⟨w, hw, le_antisymm ((h.dual v).1 hv w hw) ?_⟩
  by_contra hlt
  push Not at hlt
  have h4 := hU.disc _ hlt
  rw [h.sm, norm_mul, norm_inv] at e
  have p : 0 < ‖ϖ‖ := norm_pos_iff.2 hU.ne
  have h5 : ‖ϖ‖⁻¹ * ‖H w v‖ ≤ ‖ϖ‖⁻¹ * ‖ϖ‖ := mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [inv_mul_cancel₀ p.ne'] at h5
  linarith

theorem ex_unit (hU : IsUnramifiedQuadratic₂ K q ϖ) (h : Hy H M) {τ : K} (h1 : ‖τ‖ ≤ 1) (h2 : τ + star τ = 1) {w v : V} (hw : w ∈ M) (hv : v ∈ M)
    (hn : ‖H w v‖ = 1) : ∃ x ∈ M, ‖H x x‖ = 1 := by
  have := hU.ultra
  by_cases a1 : ‖H w w‖ = 1
  · exact ⟨w, hw, a1⟩
  by_cases a2 : ‖H v v‖ = 1
  · exact ⟨v, hv, a2⟩
  have b1 : ‖H w w‖ < 1 := lt_of_le_of_ne ((h.dual w).1 hw w hw) a1
  have b2 : ‖H v v‖ < 1 := lt_of_le_of_ne ((h.dual v).1 hv v hv) a2
  have ht : H w v ≠ 0 := by
    intro e
    rw [e, norm_zero] at hn
    exact zero_ne_one hn
  have hc : ‖star (H w v)⁻¹‖ = 1 := by rw [hU.iso, norm_inv, hn, inv_one]
  have hw' : star (H w v)⁻¹ • w ∈ M := h.ok _ hc.le _ hw
  have e1 : H (star (H w v)⁻¹ • w) v = 1 := by
    rw [h.sml, star_star, inv_mul_cancel₀ ht]
  have e2 : H v (star (H w v)⁻¹ • w) = 1 := by rw [← h.st, e1, star_one]
  have e3 : ‖H (star (H w v)⁻¹ • w) (star (H w v)⁻¹ • w)‖ < 1 := by
    rw [h.sml, h.sm, norm_mul, norm_mul, hU.iso, hc]
    simpa using b1
  generalize star (H w v)⁻¹ • w = w' at *
  refine ⟨w' + τ • v, M.add_mem hw' (h.ok _ h1 _ hv), ?_⟩
  have e4 : H (w' + τ • v) (w' + τ • v) = 1 + (H w' w' + τ * star τ * H v v) := by
    simp only [h.addl, h.add, h.sml, h.sm, e1, e2]
    linear_combination h2
  have e5 : ‖H w' w' + τ * star τ * H v v‖ < 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt e3 ?_)
    rw [norm_mul, norm_mul, hU.iso]
    calc ‖τ‖ * ‖τ‖ * ‖H v v‖ ≤ 1 * 1 * ‖H v v‖ := by gcongr
      _ < 1 := by simpa using b2
  rw [e4, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact e5.ne'), norm_one]
  exact max_eq_left e5.le

theorem ex_e (hU : IsUnramifiedQuadratic₂ K q ϖ) (h : Hy H M) (NS : ∀ u : K, star u = u → ‖u‖ = 1 → ∃ s, star s * s = u) {x : V} (hx : x ∈ M)
    (hn : ‖H x x‖ = 1) : ∃ e ∈ M, H e e = 1 := by
  obtain ⟨s, hs⟩ := NS _ (h.st x x) hn
  have n1 : ‖s‖ = 1 := by
    have h3 := congrArg norm hs
    rw [norm_mul, hU.iso, hn] at h3
    nlinarith [norm_nonneg s]
  have hs0 : s ≠ 0 := by
    intro e
    rw [e, norm_zero] at n1
    exact zero_ne_one n1
  have hs1 : star s ≠ 0 := fun e => hs0 (by simpa using e)
  refine ⟨s⁻¹ • x, h.ok _ (by simp [n1]) _ hx, ?_⟩
  rw [h.sml, h.sm, ← hs, star_inv₀]
  field_simp

def fe (h : Hy H M) (e : V) : V →ₗ[K] K where
  toFun := H e
  map_add' := h.add e
  map_smul' c y := by simpa using h.sm c e y

theorem fe_apply_eq_form (h : Hy H M) (e y : V) : fe h e y = H e y := rfl

theorem sub (h : Hy H M) {e : V} (he : e ∈ M) (h1 : H e e = 1) :
    Hy (V := LinearMap.ker (fe h e)) (fun x y => H x y) (M.comap (LinearMap.ker (fe h e)).subtype.toAddMonoidHom) where
  add x y z := h.add _ _ _
  sm c x y := h.sm _ _ _
  st x y := h.st _ _
  ok c hc x hx := h.ok c hc _ hx
  dual y := by
    constructor
    · intro hy x hx
      exact (h.dual _).1 hy _ hx
    · intro hy
      refine (h.dual _).2 fun x hx => ?_
      have hy0 : H e y = 0 := y.2
      have hc : ‖H e x‖ ≤ 1 := (h.dual _).1 hx e he
      have hm : x - H e x • e ∈ M := M.sub_mem hx (h.ok _ hc _ he)
      have hk : H e (x - H e x • e) = 0 := by
        rw [sub_eq_add_neg, ← neg_one_smul K (H e x • e), h.add, h.sm, h.sm, h1]
        ring
      have h3 := hy ⟨x - H e x • e, hk⟩ hm
      have e1 : H x y = H (x - H e x • e) y := by
        rw [sub_eq_add_neg, ← neg_one_smul K (H e x • e), h.addl, h.sml, h.sml, hy0]
        ring
      show ‖H x (y : V)‖ ≤ 1
      rw [e1]
      exact h3
  line x hx := by
    obtain ⟨c, hc⟩ := h.line x (by simpa using hx)
    exact ⟨c, hc⟩
end Hy

theorem core (hU : IsUnramifiedQuadratic₂ K q ϖ) {τ : K} (h1 : ‖τ‖ ≤ 1) (h2 : τ + star τ = 1)
    (NS : ∀ u : K, star u = u → ‖u‖ = 1 → ∃ s, star s * s = u) (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (H : V → V → K) (M : AddSubgroup V), Hy H M →
      Module.finrank K V = n → ∃ e : Fin n → V, (∀ i j, H (e i) (e j) = if i = j then 1 else 0) ∧ (∀ i, e i ∈ M) ∧
        ∀ x, x = ∑ i, H (e i) x • e i := by
  induction n with
  | zero =>
    intro V _ _ _ H M h hn
    have : Subsingleton V := Module.finrank_zero_iff.1 hn
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x => Subsingleton.elim _ _⟩
  | succ n ih =>
    intro V _ _ _ H M h hn
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
    obtain ⟨v, hv, hvn⟩ := h.ex_prim hU hx₀
    obtain ⟨w, hw, hwv⟩ := h.ex_pair hU hv hvn
    obtain ⟨x, hx, hxx⟩ := h.ex_unit hU h1 h2 hw hv hwv
    obtain ⟨e, he, he1⟩ := h.ex_e hU NS hx hxx
    have hs : LinearMap.range (Hy.fe h e) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      refine ⟨c • e, ?_⟩
      rw [Hy.fe_apply_eq_form, h.sm, he1, mul_one]
    have hr := LinearMap.finrank_range_add_finrank_ker (Hy.fe h e)
    rw [hs, finrank_top, Module.finrank_self, hn] at hr
    obtain ⟨e', o1, o2, o3⟩ := ih _ _ _ (h.sub he he1) (by omega)
    have hk : ∀ i, H e (e' i) = 0 := fun i => (e' i).2
    have hk' : ∀ i, H (e' i) e = 0 := fun i => by rw [← h.st, hk, star_zero]
    refine ⟨Fin.cons e fun i => (e' i : V), ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa using he1
      · simpa [(Fin.succ_ne_zero j).symm] using hk j
      · simpa [Fin.succ_ne_zero i] using hk' i
      · simpa [Fin.succ_inj] using o1 i j
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using he
      · simpa using o2 i
    · intro y
      have hm : H e (y - H e y • e) = 0 := by
        rw [sub_eq_add_neg, ← neg_one_smul K (H e y • e), h.add, h.sm, h.sm, he1]
        ring
      have h3 := congrArg Subtype.val (o3 ⟨y - H e y • e, hm⟩)
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have h4 : ∀ i, H (e' i) (y - H e y • e) = H (e' i) y := fun i => by
        rw [sub_eq_add_neg, ← neg_one_smul K (H e y • e), h.add, h.sm, h.sm, hk']
        ring
      simp only [h4, Submodule.coe_sum, Submodule.coe_smul] at h3
      rw [← h3]
      abel

theorem exists_isometry_of_selfDual (hU : IsUnramifiedQuadratic₂ K q ϖ) {τ : K} (h1 : ‖τ‖ ≤ 1) (h2 : τ + star τ = 1)
    (NS : ∀ u : K, star u = u → ‖u‖ = 1 → ∃ s, star s * s = u) [FiniteDimensional K V]
    {H : V → V → K} {M : AddSubgroup V} (h : Hy H M) :
    ∃ φ : V ≃ₗ[K] (Fin (Module.finrank K V) → K), (∀ x y, star (φ x) ⬝ᵥ φ y = H x y) ∧ ∀ x, x ∈ M ↔ ∀ i, ‖φ x i‖ ≤ 1 := by
  have := hU.ultra
  obtain ⟨e, o1, o2, o3⟩ := core hU h1 h2 NS _ V H M h rfl
  let φ : V ≃ₗ[K] (Fin (Module.finrank K V) → K) :=
    { toFun := fun x i => H (e i) x
      map_add' := fun x y => by ext i; exact h.add _ _ _
      map_smul' := fun c x => by ext i; exact h.sm _ _ _
      invFun := fun c => ∑ i, c i • e i
      left_inv := fun x => (o3 x).symm
      right_inv := fun c => by
        ext i
        have h3 : H (e i) (∑ j, c j • e j) = ∑ j, c j * H (e i) (e j) := by
          have := map_sum (Hy.fe h (e i)) (fun j => c j • e j) Finset.univ
          simpa only [Hy.fe_apply_eq_form, h.sm] using this
        simp only [h3, o1]
        simp }
  have hφ : ∀ x i, φ x i = H (e i) x := fun x i => rfl
  refine ⟨φ, fun x y => ?_, fun x => ⟨fun hx i => (h.dual _).1 hx _ (o2 i), fun hx => ?_⟩⟩
  · have h3 : H x (∑ j, H (e j) y • e j) = ∑ j, H (e j) y * H x (e j) := by
      have := map_sum (Hy.fe h x) (fun j => H (e j) y • e j) Finset.univ
      simpa only [Hy.fe_apply_eq_form, h.sm] using this
    rw [← o3 y] at h3
    rw [h3]
    simp only [dotProduct, Pi.star_apply, hφ, h.st]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [o3 x]
    exact M.sum_mem fun i _ => h.ok _ (hx i) _ (o2 i)

end OrthonormalBasisLattice
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
