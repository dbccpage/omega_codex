import QuantGapHeight
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# MUB.QuantGapHeightProof (`Q6-HEIGHT`)

Formalizes the complete §3 proof of `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/research/quantitative-gap/proof.md`,
constructing `Q6AlgebraicHeightTerms F` unconditionally for every `F : Poly156` with
`F.totalDegree ≤ 8`, `l1Norm F < 10^9`, and strict positivity on `Cube156`:
1. Perturbation `G_t(x) = 10 F(x) + t ∑_i x_i^{10}` along `t_n = 1/(n+1)` and extraction of a
   constant relatively open face `(S, face)` via `Finite.exists_infinite_fiber`.
2. Restriction `F_S`, interior Fermat critical equations `t x_i^9 = -∂_i F_S(x)` (`i ∈ S`),
   and derivative `l1Norm` bound `l1Norm (pderiv i F_S) ≤ 8 * l1Norm F`.
3. Degree-dropping linear reduction `reduceStep` over `(ℤ[t])[X]`, exact `T = 1258` termination
   onto the face monomial basis `B_S` of size `9^|S| ≤ 9^156`, and entry L1-norm bound.
4. Determinant `D(t, z) = det(t^T (zI - M(t))) ≠ 0`, minimal `t`-factor extraction `d(z)`,
   `polyL1Norm d ≤ q! * (1 + (10^10 + 156)(8*10^9)^1258)^q`, and continuity limit `d(10μ) = 0`.
-/

namespace MUB

open scoped BigOperators
open Filter Topology

noncomputable section

private abbrev TPoly := Polynomial ℤ
private abbrev TPoly156 := MvPolynomial (Fin 156) TPoly
private abbrev TZPoly := Polynomial TPoly

-- ============================================================================
-- Section 1: Face Decomposition, Face Restriction, and L1-Norm Utilities
-- ============================================================================

private lemma qhp_l1Norm_zero : l1Norm (0 : Poly156) = 0 := by
  simp [l1Norm]

private lemma qhp_l1Norm_add_le (P Q : Poly156) : l1Norm (P + Q) ≤ l1Norm P + l1Norm Q := by
  classical
  have hsub : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  calc
    l1Norm (P + Q)
        = ∑ m ∈ (P + Q).support, (P.coeff m + Q.coeff m).natAbs := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    _ ≤ ∑ m ∈ P.support ∪ Q.support, (P.coeff m + Q.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ ≤ ∑ m ∈ P.support ∪ Q.support, ((P.coeff m).natAbs + (Q.coeff m).natAbs) :=
          Finset.sum_le_sum fun m _ => Int.natAbs_add_le _ _
    _ = (∑ m ∈ P.support ∪ Q.support, (P.coeff m).natAbs) +
          ∑ m ∈ P.support ∪ Q.support, (Q.coeff m).natAbs := Finset.sum_add_distrib
    _ = l1Norm P + l1Norm Q := by
          congr 1
          · exact (Finset.sum_subset Finset.subset_union_left fun m _ hm => by
              simp [MvPolynomial.notMem_support_iff.mp hm]).symm
          · exact (Finset.sum_subset Finset.subset_union_right fun m _ hm => by
              simp [MvPolynomial.notMem_support_iff.mp hm]).symm

private lemma qhp_l1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Poly156) :
    l1Norm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, l1Norm (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (qhp_l1Norm_add_le _ _) (Nat.add_le_add_left ih _)

private lemma qhp_l1Norm_monomial_le (m : Fin 156 →₀ ℕ) (c : ℤ) :
    l1Norm (MvPolynomial.monomial m c) ≤ c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · simp [l1Norm, MvPolynomial.support_monomial, hc]

private lemma mv_coeff_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 156) R) (m : Fin 156 →₀ ℕ) :
    (∑ x ∈ s, f x).coeff m = ∑ x ∈ s, (f x).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

private lemma mv_eval₂_add {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : σ → S) (P Q : MvPolynomial σ R) :
    MvPolynomial.eval₂ f x (P + Q) = MvPolynomial.eval₂ f x P + MvPolynomial.eval₂ f x Q :=
  (MvPolynomial.eval₂Hom f x).map_add P Q

private lemma mv_eval₂_mul {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : σ → S) (P Q : MvPolynomial σ R) :
    MvPolynomial.eval₂ f x (P * Q) = MvPolynomial.eval₂ f x P * MvPolynomial.eval₂ f x Q :=
  (MvPolynomial.eval₂Hom f x).map_mul P Q

private lemma mv_eval₂_sum {R S σ ι : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : σ → S) (s : Finset ι) (g : ι → MvPolynomial σ R) :
    MvPolynomial.eval₂ f x (∑ y ∈ s, g y) = ∑ y ∈ s, MvPolynomial.eval₂ f x (g y) :=
  map_sum (MvPolynomial.eval₂Hom f x) g s

private lemma mv_eval₂_pow {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : σ → S) (P : MvPolynomial σ R) (n : ℕ) :
    MvPolynomial.eval₂ f x (P ^ n) = (MvPolynomial.eval₂ f x P) ^ n :=
  map_pow (MvPolynomial.eval₂Hom f x) P n

private lemma poly_eval₂_sum {R S ι : Type*} [Semiring R] [CommSemiring S]
    (f : R →+* S) (z : S) (s : Finset ι) (g : ι → Polynomial R) :
    (∑ y ∈ s, g y).eval₂ f z = ∑ y ∈ s, (g y).eval₂ f z :=
  map_sum (Polynomial.eval₂RingHom f z) g s

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_prod {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).mul
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Face encoding on `Fin 156`: `0` means fixed at `-1`, `1` means fixed at `1`,
`2` means active coordinate strictly in `(-1, 1)`. -/
private def faceOf (x : Cube156) (i : Fin 156) : Fin 3 :=
  if (x i).val = -1 then 0 else if (x i).val = 1 then 1 else 2

private lemma faceOf_eq_zero {x : Cube156} {i : Fin 156} (h : faceOf x i = 0) :
    (x i).val = -1 := by
  unfold faceOf at h
  split_ifs at h with h0 h1
  · exact h0
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private lemma faceOf_eq_one {x : Cube156} {i : Fin 156} (h : faceOf x i = 1) :
    (x i).val = 1 := by
  unfold faceOf at h
  split_ifs at h with h0 h1
  · exact absurd h (by decide)
  · exact h1
  · exact absurd h (by decide)

private lemma faceOf_eq_two {x : Cube156} {i : Fin 156} (h : faceOf x i = 2) :
    -1 < (x i).val ∧ (x i).val < 1 := by
  unfold faceOf at h
  split_ifs at h with h0 h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · have hlo : -1 ≤ (x i).val := (x i).property.1
    have hhi : (x i).val ≤ 1 := (x i).property.2
    exact ⟨lt_of_le_of_ne hlo (Ne.symm h0), lt_of_le_of_ne hhi h1⟩

private def activeCoords (face : Fin 156 → Fin 3) : Finset (Fin 156) :=
  Finset.univ.filter fun i => face i = 2

private lemma activeCoords_card_le (face : Fin 156 → Fin 3) :
    (activeCoords face).card ≤ 156 := by
  calc
    (activeCoords face).card ≤ (Finset.univ : Finset (Fin 156)).card := Finset.card_le_univ _
    _ = 156 := by simp

private def faceSign (face : Fin 156 → Fin 3) (m : Fin 156 →₀ ℕ) : ℤ :=
  ∏ i ∈ m.support.filter (fun j => face j = 0), (-1 : ℤ) ^ (m i)

private lemma faceSign_natAbs (face : Fin 156 → Fin 3) (m : Fin 156 →₀ ℕ) :
    (faceSign face m).natAbs = 1 := by
  unfold faceSign
  rw [Int.natAbs_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Int.natAbs_pow]
  simp

private lemma faceSign_real (face : Fin 156 → Fin 3) (m : Fin 156 →₀ ℕ) (x : Fin 156 → ℝ)
    (hx : ∀ i : Fin 156, (face i = 0 → x i = -1) ∧ (face i = 1 → x i = 1)) :
    ((faceSign face m : ℤ) : ℝ) * ∏ i ∈ m.support.filter (fun j => face j = 2), x i ^ m i =
      ∏ i ∈ m.support, x i ^ m i := by
  classical
  have hsplit :
      (∏ i ∈ m.support, x i ^ m i) =
        (∏ i ∈ m.support.filter (fun j => face j = 2), x i ^ m i) *
          (∏ i ∈ m.support.filter (fun j => face j ≠ 2), x i ^ m i) := by
    simpa only [not_not] using (Finset.prod_filter_mul_prod_filter_not m.support (fun j => face j = 2)
      (fun i => x i ^ m i)).symm
  have hnon :
      (∏ i ∈ m.support.filter (fun j => face j ≠ 2), x i ^ m i) =
        ((faceSign face m : ℤ) : ℝ) := by
    have hsplit01 :
        (∏ i ∈ m.support.filter (fun j => face j ≠ 2), x i ^ m i) =
          (∏ i ∈ (m.support.filter (fun j => face j ≠ 2)).filter (fun j => face j = 0), x i ^ m i) *
          (∏ i ∈ (m.support.filter (fun j => face j ≠ 2)).filter (fun j => face j ≠ 0), x i ^ m i) :=
      (Finset.prod_filter_mul_prod_filter_not _ (fun j => face j = 0) _).symm
    have h0set :
        (m.support.filter (fun j => face j ≠ 2)).filter (fun j => face j = 0) =
          m.support.filter (fun j => face j = 0) := by
      ext j; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hm, _⟩, h0⟩; exact ⟨hm, h0⟩
      · rintro ⟨hm, h0⟩; exact ⟨⟨hm, by rw [h0]; decide⟩, h0⟩
    have h1set :
        (m.support.filter (fun j => face j ≠ 2)).filter (fun j => face j ≠ 0) =
          m.support.filter (fun j => face j = 1) := by
      ext j; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hm, h2⟩, h0⟩
        refine ⟨hm, ?_⟩
        generalize hf : face j = f at h0 h2 ⊢
        fin_cases f <;> simp_all
      · rintro ⟨hm, h1⟩; exact ⟨⟨hm, by rw [h1]; decide⟩, by rw [h1]; decide⟩
    rw [hsplit01, h0set, h1set]
    have hp0 : (∏ i ∈ m.support.filter (fun j => face j = 0), x i ^ m i) =
        ((faceSign face m : ℤ) : ℝ) := by
      unfold faceSign
      push_cast
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [(hx i).1 (Finset.mem_filter.mp hi).2]
    have hp1 : (∏ i ∈ m.support.filter (fun j => face j = 1), x i ^ m i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      rw [(hx i).2 (Finset.mem_filter.mp hi).2, one_pow]
    rw [hp0, hp1, mul_one]
  rw [hsplit, hnon, mul_comm]

private def restrictMonomial (face : Fin 156 → Fin 3) (m : Fin 156 →₀ ℕ) : Fin 156 →₀ ℕ :=
  m.filter (fun i => face i = 2)

private lemma restrictMonomial_apply (face : Fin 156 → Fin 3) (m : Fin 156 →₀ ℕ) (i : Fin 156) :
    restrictMonomial face m i = if face i = 2 then m i else 0 := by
  rw [restrictMonomial, Finsupp.filter_apply]

private lemma restrictMonomial_le_degree (face : Fin 156 → Fin 3) (m : Fin 156 →₀ ℕ) :
    (restrictMonomial face m).sum (fun _ e => e) ≤ m.sum (fun _ e => e) := by
  classical
  have hsub : (restrictMonomial face m).support ⊆ m.support := by
    intro i hi
    rw [Finsupp.mem_support_iff, restrictMonomial_apply] at hi
    split_ifs at hi
    · exact Finsupp.mem_support_iff.mpr hi
    · exact absurd rfl hi
  simp only [Finsupp.sum]
  calc
    ∑ i ∈ (restrictMonomial face m).support, restrictMonomial face m i
        ≤ ∑ i ∈ m.support, restrictMonomial face m i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ ≤ ∑ i ∈ m.support, m i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [restrictMonomial_apply]
          split_ifs <;> simp

private def restrictFace (face : Fin 156 → Fin 3) (F : Poly156) : Poly156 :=
  ∑ m ∈ F.support, MvPolynomial.monomial (restrictMonomial face m) (F.coeff m * faceSign face m)

private lemma evalReal_restrictFace (face : Fin 156 → Fin 3) (F : Poly156) (x : Fin 156 → ℝ)
    (hx : ∀ i : Fin 156, (face i = 0 → x i = -1) ∧ (face i = 1 → x i = 1)) :
    evalReal (restrictFace face F) x = evalReal F x := by
  classical
  unfold evalReal restrictFace
  rw [mv_eval₂_sum]
  conv_rhs => rw [MvPolynomial.as_sum F, mv_eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
  dsimp
  rw [Int.cast_mul]
  have hprod : (restrictMonomial face m).prod (fun i e => x i ^ e) =
      ∏ i ∈ m.support.filter (fun j => face j = 2), x i ^ m i := by
    have hsub : (restrictMonomial face m).support ⊆ m.support.filter (fun j => face j = 2) := by
      intro i hi
      simp only [Finsupp.mem_support_iff, restrictMonomial_apply, ne_eq] at hi
      split_ifs at hi with hf
      · exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hi, hf⟩
      · exact absurd rfl hi
    rw [Finsupp.prod_of_support_subset _ hsub (fun i e => x i ^ e)
      (fun i _ => by simp)]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [restrictMonomial_apply, ite_eq_left (Finset.mem_filter.mp hi).2]
  rw [hprod, mul_assoc, faceSign_real face m x hx]
  rfl

private lemma restrictFace_l1Norm_le (face : Fin 156 → Fin 3) (F : Poly156) :
    l1Norm (restrictFace face F) ≤ l1Norm F := by
  calc
    l1Norm (restrictFace face F)
        ≤ ∑ m ∈ F.support, l1Norm (MvPolynomial.monomial (restrictMonomial face m) (F.coeff m * faceSign face m)) :=
          qhp_l1Norm_sum_le _ _
    _ ≤ ∑ m ∈ F.support, (F.coeff m * faceSign face m).natAbs :=
          Finset.sum_le_sum fun m _ => qhp_l1Norm_monomial_le _ _
    _ = l1Norm F := by
          unfold l1Norm
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Int.natAbs_mul, faceSign_natAbs, mul_one]

private lemma restrictFace_totalDegree_le (face : Fin 156 → Fin 3) (F : Poly156) :
    (restrictFace face F).totalDegree ≤ F.totalDegree := by
  classical
  refine Finset.sup_le fun m' hm' => ?_
  unfold restrictFace at hm'
  have hm_mem : ∃ m ∈ F.support,
      m' ∈ (MvPolynomial.monomial (restrictMonomial face m) (F.coeff m * faceSign face m)).support := by
    by_contra hnone
    push Not at hnone
    have hcoeff : (∑ m ∈ F.support, MvPolynomial.monomial (restrictMonomial face m)
        (F.coeff m * faceSign face m)).coeff m' = 0 := by
      rw [mv_coeff_sum]
      exact Finset.sum_eq_zero fun m hm => MvPolynomial.notMem_support_iff.mp (hnone m hm)
    exact (MvPolynomial.notMem_support_iff.mpr hcoeff) hm'
  rcases hm_mem with ⟨m, hm, hm'_supp⟩
  have hm'_eq : m' = restrictMonomial face m := Finset.mem_singleton.mp
    (MvPolynomial.support_monomial_subset hm'_supp)
  subst hm'_eq
  refine le_trans (restrictMonomial_le_degree face m) ?_
  exact Finset.le_sup (f := fun s : Fin 156 →₀ ℕ => s.sum fun _ e => e) hm

private lemma restrictFace_mem_support_active (face : Fin 156 → Fin 3) (F : Poly156)
    {m' : Fin 156 →₀ ℕ} (hm' : m' ∈ (restrictFace face F).support) {i : Fin 156} (hi : face i ≠ 2) :
    m' i = 0 := by
  classical
  have hm_mem : ∃ m ∈ F.support,
      m' ∈ (MvPolynomial.monomial (restrictMonomial face m) (F.coeff m * faceSign face m)).support := by
    by_contra hnone
    push Not at hnone
    have hcoeff : (restrictFace face F).coeff m' = 0 := by
      unfold restrictFace
      rw [mv_coeff_sum]
      exact Finset.sum_eq_zero fun m hm => MvPolynomial.notMem_support_iff.mp (hnone m hm)
    exact (MvPolynomial.notMem_support_iff.mpr hcoeff) hm'
  rcases hm_mem with ⟨m, _, hm'_supp⟩
  have hm'_eq : m' = restrictMonomial face m := Finset.mem_singleton.mp
    (MvPolynomial.support_monomial_subset hm'_supp)
  rw [hm'_eq, restrictMonomial_apply, ite_eq_right]
  intro h2
  exact absurd h2 hi

private lemma pderiv_mem_support_active (face : Fin 156 → Fin 3) (P : Poly156)
    (hsupp : ∀ m ∈ P.support, ∀ j : Fin 156, face j ≠ 2 → m j = 0)
    (i : Fin 156) {m : Fin 156 →₀ ℕ} (hm : m ∈ (MvPolynomial.pderiv i P).support)
    (j : Fin 156) (hj : face j ≠ 2) :
    m j = 0 := by
  classical
  have hcoeff : (MvPolynomial.pderiv i P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hmem : m + Finsupp.single i 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
  have h0 := hsupp (m + Finsupp.single i 1) hmem j hj
  simp only [Finsupp.coe_add, Pi.add_apply] at h0
  omega

private lemma pderiv_totalDegree_le (P : Poly156) {d : ℕ} (hd : P.totalDegree ≤ d) (i : Fin 156) :
    (MvPolynomial.pderiv i P).totalDegree ≤ d - 1 := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hcoeff : (MvPolynomial.pderiv i P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hmem : m + Finsupp.single i 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
  have hdeg : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ d :=
    le_trans (Finset.le_sup (f := fun s : Fin 156 →₀ ℕ => s.sum fun _ e => e) hmem) hd
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

private lemma pderiv_l1Norm_le (P : Poly156) (i : Fin 156) :
    l1Norm (MvPolynomial.pderiv i P) ≤ P.totalDegree * l1Norm P := by
  classical
  let s := (MvPolynomial.pderiv i P).support
  have hinj : Function.Injective (fun m : Fin 156 →₀ ℕ => m + Finsupp.single i 1) :=
    add_left_injective _
  have hmap_sub : s.image (fun m => m + Finsupp.single i 1) ⊆ P.support := by
    intro m' hm'
    rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
    have hcoeff : (MvPolynomial.pderiv i P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hcoeff
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
  have hterm : ∀ m : Fin 156 →₀ ℕ, m ∈ s →
      ((MvPolynomial.pderiv i P).coeff m).natAbs ≤
        P.totalDegree * (P.coeff (m + Finsupp.single i 1)).natAbs := by
    intro m hm
    have hcoeff : (MvPolynomial.pderiv i P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hmem : m + Finsupp.single i 1 ∈ P.support := by
      rw [MvPolynomial.coeff_pderiv] at hcoeff
      exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
    have hmi : m i + 1 ≤ P.totalDegree := by
      let m' : Fin 156 →₀ ℕ := m + Finsupp.single i 1
      have hnz : m' i ≠ 0 := by simp [m']
      have h1 : m' i ≤ m'.sum (fun _ e => e) :=
        Finset.single_le_sum (f := fun j => m' j)
          (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hnz)
      have h2 : m'.sum (fun _ e => e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun t : Fin 156 →₀ ℕ => t.sum fun _ e => e) hmem
      have h3 : m' i = m i + 1 := by simp [m']
      omega
    rw [MvPolynomial.coeff_pderiv, Int.natAbs_mul]
    have hnat : ((m i : ℤ) + 1).natAbs = m i + 1 := by omega
    rw [hnat, mul_comm]
    exact Nat.mul_le_mul_right _ hmi
  calc
    l1Norm (MvPolynomial.pderiv i P)
        = ∑ m ∈ s, ((MvPolynomial.pderiv i P).coeff m).natAbs := rfl
    _ ≤ ∑ m ∈ s, P.totalDegree * (P.coeff (m + Finsupp.single i 1)).natAbs :=
          Finset.sum_le_sum hterm
    _ = ∑ m' ∈ s.image (fun m => m + Finsupp.single i 1), P.totalDegree * (P.coeff m').natAbs := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ ∑ m' ∈ P.support, P.totalDegree * (P.coeff m').natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ => Nat.zero_le _
    _ = P.totalDegree * l1Norm P := by
          rw [← Finset.mul_sum]; rfl

-- ============================================================================
-- Section 2: Constant-Face Minimizer Sequence and Interior Critical Equations
-- ============================================================================

private lemma hasDerivAt_evalReal_update (P : Poly156) (x : Fin 156 → ℝ) (i : Fin 156) (u : ℝ) :
    HasDerivAt (fun s => evalReal P (Function.update x i s))
      (evalReal (MvPolynomial.pderiv i P) (Function.update x i u)) u := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      have hconst : (fun s => evalReal (MvPolynomial.C a) (Function.update x i s)) =
          fun _ => (a : ℝ) := by
        funext s
        unfold evalReal
        rw [MvPolynomial.eval₂_C]
        rfl
      have hzero : evalReal (MvPolynomial.pderiv i (MvPolynomial.C a)) (Function.update x i u) = 0 := by
        unfold evalReal
        rw [MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero]
      rw [hconst, hzero]
      exact hasDerivAt_const u (a : ℝ)
  | add p q hp hq =>
      have hfun : (fun s => evalReal (p + q) (Function.update x i s)) =
          fun s => evalReal p (Function.update x i s) + evalReal q (Function.update x i s) := by
        funext s; exact mv_eval₂_add (Int.castRingHom ℝ) (Function.update x i s) p q
      have hder : evalReal (MvPolynomial.pderiv i (p + q)) (Function.update x i u) =
          evalReal (MvPolynomial.pderiv i p) (Function.update x i u) +
            evalReal (MvPolynomial.pderiv i q) (Function.update x i u) := by
        rw [map_add]
        exact mv_eval₂_add (Int.castRingHom ℝ) (Function.update x i u) _ _
      rw [hfun, hder]
      exact hp.add hq
  | mul_X p j hp =>
      have hfun : (fun s => evalReal (p * MvPolynomial.X j) (Function.update x i s)) =
          fun s => evalReal p (Function.update x i s) * Function.update x i s j := by
        funext s
        unfold evalReal
        rw [mv_eval₂_mul, MvPolynomial.eval₂_X]
      rw [hfun]
      by_cases hji : j = i
      · subst hji
        have hupd : (fun s => evalReal p (Function.update x j s) * Function.update x j s j) =
            fun s => evalReal p (Function.update x j s) * s := by
          funext s; simp
        have hder : evalReal (MvPolynomial.pderiv j (p * MvPolynomial.X j)) (Function.update x j u) =
            evalReal (MvPolynomial.pderiv j p) (Function.update x j u) * u +
              evalReal p (Function.update x j u) * 1 := by
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one]
          unfold evalReal
          rw [mv_eval₂_add, mv_eval₂_mul, MvPolynomial.eval₂_X]
          simp [Function.update_self, mul_one]
        rw [hupd, hder]
        exact hp.mul (hasDerivAt_id u)
      · have hupd : (fun s => evalReal p (Function.update x i s) * Function.update x i s j) =
            fun s => evalReal p (Function.update x i s) * x j := by
          funext s; simp [Function.update_of_ne hji]
        have hder : evalReal (MvPolynomial.pderiv i (p * MvPolynomial.X j)) (Function.update x i u) =
            evalReal (MvPolynomial.pderiv i p) (Function.update x i u) * x j +
              evalReal p (Function.update x i u) * 0 := by
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hji, mul_zero, add_zero, mul_zero,
            add_zero]
          unfold evalReal
          rw [mv_eval₂_mul, MvPolynomial.eval₂_X, Function.update_of_ne hji]
        rw [hupd, hder]
        exact hp.mul (hasDerivAt_const u (x j))

private def pertG (F : Poly156) (t : ℝ) (x : Fin 156 → ℝ) : ℝ :=
  10 * evalReal F x + t * ∑ i : Fin 156, x i ^ 10

private lemma continuous_evalReal (P : Poly156) :
    Continuous (fun x : Cube156 => evalReal P (fun i => (x i).val)) := by
  have hcoord : ∀ i : Fin 156, Continuous (fun x : Cube156 => (x i).val) :=
    fun i => continuous_subtype_val.comp (continuous_apply i)
  have hprod : ∀ m : Fin 156 →₀ ℕ,
      Continuous (fun x : Cube156 => ∏ i : Fin 156, (x i).val ^ m i) := by
    intro m
    refine Finset.induction_on (Finset.univ : Finset (Fin 156)) ?_ ?_
    · simpa using continuous_const
    · intro i s hi ih
      have hsub : (fun x : Cube156 => ∏ j ∈ insert i s, (x j).val ^ m j) =
          (fun x : Cube156 => (x i).val ^ m i * ∏ j ∈ s, (x j).val ^ m j) := by
        funext x; exact Finset.prod_insert hi
      rw [hsub]
      exact ((hcoord i).pow (m i)).mul ih
  have hsum : ∀ s : Finset (Fin 156 →₀ ℕ),
      Continuous (fun x : Cube156 =>
        ∑ m ∈ s, ((P.coeff m : ℤ) : ℝ) * ∏ i : Fin 156, (x i).val ^ m i) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using continuous_const
    · intro m s hm ih
      have hsub : (fun x : Cube156 =>
            ∑ k ∈ insert m s, ((P.coeff k : ℤ) : ℝ) * ∏ i : Fin 156, (x i).val ^ k i) =
          (fun x : Cube156 => ((P.coeff m : ℤ) : ℝ) * ∏ i : Fin 156, (x i).val ^ m i +
            ∑ k ∈ s, ((P.coeff k : ℤ) : ℝ) * ∏ i : Fin 156, (x i).val ^ k i) := by
        funext x; exact Finset.sum_insert hm
      rw [hsub]
      exact (continuous_const.mul (hprod m)).add ih
  have heq : (fun x : Cube156 => evalReal P (fun i => (x i).val)) =
      fun x : Cube156 => ∑ m ∈ P.support, ((P.coeff m : ℤ) : ℝ) *
        ∏ i : Fin 156, (x i).val ^ m i := by
    funext x
    exact MvPolynomial.eval₂_eq' (Int.castRingHom ℝ) (fun i => (x i).val) P
  rw [heq]
  exact hsum P.support

private lemma continuous_pertG (F : Poly156) (t : ℝ) :
    Continuous (fun x : Cube156 => pertG F t (fun i => (x i).val)) := by
  have hsum10 : Continuous (fun x : Cube156 => ∑ i : Fin 156, (x i).val ^ 10) :=
    continuous_sum _ _ fun i _ => (continuous_subtype_val.comp (continuous_apply i)).pow 10
  exact (continuous_const.mul (continuous_evalReal F)).add (continuous_const.mul hsum10)

private lemma fermat_critical_of_min {F : Poly156} {t : ℝ} {x : Cube156}
    (hmin : ∀ y : Cube156, pertG F t (fun i => (x i).val) ≤ pertG F t (fun i => (y i).val))
    {face : Fin 156 → Fin 3} (hface : faceOf x = face)
    {i : Fin 156} (hi : face i = 2) :
    t * (x i).val ^ 9 =
      -evalReal (MvPolynomial.pderiv i (restrictFace face F)) (fun j => (x j).val) := by
  have hopen : -1 < (x i).val ∧ (x i).val < 1 :=
    faceOf_eq_two (hface.symm ▸ hi)
  have hnhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (x i).val := Ioo_mem_nhds hopen.1 hopen.2
  let g : ℝ → ℝ := fun u => pertG F t (Function.update (fun j => (x j).val) i u)
  have hlocal : IsLocalMin g (x i).val := by
    refine Filter.Eventually.mono hnhds fun u hu => ?_
    let y : Cube156 := fun j =>
      if hji : j = i then ⟨u, hu.1.le, hu.2.le⟩ else x j
    have hyval : (fun j => (y j).val) = Function.update (fun j => (x j).val) i u := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [y]
      · simp [y, hji]
    have hgx : g (x i).val = pertG F t (fun j => (x j).val) := by
      simp [g, Function.update_eq_self]
    have hgy : g u = pertG F t (fun j => (y j).val) := by simp [g, hyval]
    rw [hgx, hgy]
    exact hmin y
  have hF_eq : ∀ u : ℝ, evalReal F (Function.update (fun j => (x j).val) i u) =
      evalReal (restrictFace face F) (Function.update (fun j => (x j).val) i u) := by
    intro u
    refine (evalReal_restrictFace face F _ fun j => ?_).symm
    have hfj := congrFun hface j
    constructor
    · intro h0
      have hne : j ≠ i := fun h => by rw [h, hi] at h0; cases h0
      rw [Function.update_of_ne hne]
      exact faceOf_eq_zero (hfj.symm ▸ h0)
    · intro h1
      have hne : j ≠ i := fun h => by rw [h, hi] at h1; cases h1
      rw [Function.update_of_ne hne]
      exact faceOf_eq_one (hfj.symm ▸ h1)
  have hsum_eq : ∀ u : ℝ, (∑ j : Fin 156, Function.update (fun k => (x k).val) i u j ^ 10) =
      u ^ 10 + ∑ j ∈ Finset.univ.erase i, (x j).val ^ 10 := by
    intro u
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hderivF := hasDerivAt_evalReal_update (restrictFace face F) (fun j => (x j).val) i (x i).val
  have hderivPow : HasDerivAt (fun u : ℝ => u ^ 10 + ∑ j ∈ Finset.univ.erase i, (x j).val ^ 10)
      (10 * (x i).val ^ 9) (x i).val := by
    have hpow := (hasDerivAt_pow 10 (x i).val).add
      (hasDerivAt_const (x i).val (∑ j ∈ Finset.univ.erase i, (x j).val ^ 10))
    exact hpow.congr_deriv (by norm_num)
  have hderivG : HasDerivAt g
      (10 * evalReal (MvPolynomial.pderiv i (restrictFace face F))
          (Function.update (fun j => (x j).val) i (x i).val) +
        t * (10 * (x i).val ^ 9)) (x i).val := by
    have hg_eq : g = fun u => 10 * evalReal (restrictFace face F)
        (Function.update (fun j => (x j).val) i u) +
        t * (u ^ 10 + ∑ j ∈ Finset.univ.erase i, (x j).val ^ 10) := by
      funext u
      dsimp [g, pertG]
      rw [hF_eq u, hsum_eq u]
    rw [hg_eq]
    exact (hderivF.const_mul 10).add (hderivPow.const_mul t)
  have hval := hlocal.hasDerivAt_eq_zero hderivG
  rw [Function.update_eq_self] at hval
  linarith

private lemma exists_constFace_subseq (F : Poly156) :
    ∃ (face : Fin 156 → Fin 3) (φ : ℕ → ℕ) (x : ℕ → Cube156),
      StrictMono φ ∧
      (∀ k : ℕ, faceOf (x k) = face) ∧
      (∀ k : ℕ, ∀ y : Cube156,
        pertG F ((1 : ℝ) / ((φ k : ℝ) + 1)) (fun i => (x k i).val) ≤
          pertG F ((1 : ℝ) / ((φ k : ℝ) + 1)) (fun i => (y i).val)) := by
  classical
  have hex : ∀ n : ℕ, ∃ x : Cube156, ∀ y : Cube156,
      pertG F ((1 : ℝ) / ((n : ℝ) + 1)) (fun i => (x i).val) ≤
        pertG F ((1 : ℝ) / ((n : ℝ) + 1)) (fun i => (y i).val) := fun n =>
    MUB.ExtensionCurvatureObstruction.exists_min_on_compact _ (continuous_pertG F _)
  choose seq hseq using hex
  obtain ⟨face, hinf⟩ := Finite.exists_infinite_fiber (fun n : ℕ => faceOf (seq n))
  let p : ℕ → Prop := fun n => faceOf (seq n) = face
  have hp_inf : {n | p n}.Infinite := Set.infinite_coe_iff.mp hinf
  refine ⟨face, Nat.nth p, fun k => seq (Nat.nth p k),
    Nat.nth_strictMono hp_inf,
    fun k => Nat.nth_mem_of_infinite hp_inf k,
    fun k y => hseq (Nat.nth p k) y⟩

-- ============================================================================
-- Section 3: Degree-Dropping Monomial Reduction Over (ℤ[t])[X]
-- ============================================================================

private lemma polyL1Norm_zero : polyL1Norm 0 = 0 := by simp [polyL1Norm]

private lemma polyL1Norm_C (c : ℤ) : polyL1Norm (Polynomial.C c) ≤ c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [polyL1Norm_zero]
  · simp only [polyL1Norm]
    rw [Polynomial.support_C hc]
    simp

private lemma polyL1Norm_neg (p : TPoly) : polyL1Norm (-p) = polyL1Norm p := by
  unfold polyL1Norm
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_neg, Int.natAbs_neg]

private lemma polyL1Norm_add_le (p q : TPoly) :
    polyL1Norm (p + q) ≤ polyL1Norm p + polyL1Norm q := by
  classical
  have hsub : (p + q).support ⊆ p.support ∪ q.support := Polynomial.support_add
  calc
    polyL1Norm (p + q)
        = ∑ k ∈ (p + q).support, (p.coeff k + q.coeff k).natAbs := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.coeff_add]
    _ ≤ ∑ k ∈ p.support ∪ q.support, (p.coeff k + q.coeff k).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ ≤ ∑ k ∈ p.support ∪ q.support, ((p.coeff k).natAbs + (q.coeff k).natAbs) :=
          Finset.sum_le_sum fun k _ => Int.natAbs_add_le _ _
    _ = (∑ k ∈ p.support ∪ q.support, (p.coeff k).natAbs) +
          ∑ k ∈ p.support ∪ q.support, (q.coeff k).natAbs := Finset.sum_add_distrib
    _ = polyL1Norm p + polyL1Norm q := by
          congr 1
          · exact (Finset.sum_subset Finset.subset_union_left fun k _ hk => by
              simp [Polynomial.notMem_support_iff.mp hk]).symm
          · exact (Finset.sum_subset Finset.subset_union_right fun k _ hk => by
              simp [Polynomial.notMem_support_iff.mp hk]).symm

private lemma polyL1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → TPoly) :
    polyL1Norm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, polyL1Norm (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (polyL1Norm_add_le _ _) (Nat.add_le_add_left ih _)

private lemma polyL1Norm_monomial_le (n : ℕ) (c : ℤ) :
    polyL1Norm (Polynomial.monomial n c) ≤ c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [polyL1Norm_zero]
  · simp [polyL1Norm, Polynomial.support_monomial n hc]

private lemma polyL1Norm_mul_le (p q : TPoly) :
    polyL1Norm (p * q) ≤ polyL1Norm p * polyL1Norm q := by
  classical
  have hp : p = ∑ i ∈ p.support, Polynomial.monomial i (p.coeff i) := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hq : q = ∑ j ∈ q.support, Polynomial.monomial j (q.coeff j) := by
    conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
    simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
  calc
    polyL1Norm (p * q)
        = polyL1Norm ((∑ i ∈ p.support, Polynomial.monomial i (p.coeff i)) *
            ∑ j ∈ q.support, Polynomial.monomial j (q.coeff j)) := by
          conv_lhs => rw [hp, hq]
    _ = polyL1Norm (∑ i ∈ p.support, ∑ j ∈ q.support,
            Polynomial.monomial (i + j) (p.coeff i * q.coeff j)) := by
          rw [Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.monomial_mul_monomial]
    _ ≤ ∑ i ∈ p.support, polyL1Norm (∑ j ∈ q.support,
            Polynomial.monomial (i + j) (p.coeff i * q.coeff j)) := polyL1Norm_sum_le _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, polyL1Norm (Polynomial.monomial (i + j) (p.coeff i * q.coeff j)) :=
          Finset.sum_le_sum fun i _ => polyL1Norm_sum_le _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i * q.coeff j).natAbs :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => polyL1Norm_monomial_le _ _
    _ = ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i).natAbs * (q.coeff j).natAbs := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Int.natAbs_mul]
    _ = polyL1Norm p * polyL1Norm q := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

private lemma polyL1Norm_X_mul (p : TPoly) : polyL1Norm (Polynomial.X * p) = polyL1Norm p := by
  have h1 : polyL1Norm (Polynomial.X * p) ≤ polyL1Norm p := by
    have hm : polyL1Norm Polynomial.X = 1 := by simp [polyL1Norm, Polynomial.support_X]
    simpa [hm] using polyL1Norm_mul_le Polynomial.X p
  have h2 : polyL1Norm p ≤ polyL1Norm (Polynomial.X * p) := by
    have hinj : Function.Injective (fun k : ℕ => k + 1) := fun a b h => Nat.succ.inj h
    have hmap : p.support.image (fun k => k + 1) ⊆ (Polynomial.X * p).support := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      rw [Polynomial.mem_support_iff, mul_comm, Polynomial.coeff_mul_X]
      exact Polynomial.mem_support_iff.mp hk
    let g : ℕ → ℕ := fun n => ((Polynomial.X * p).coeff n).natAbs
    calc
      polyL1Norm p
          = ∑ k ∈ p.support, g (k + 1) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [g, mul_comm, Polynomial.coeff_mul_X]
      _ = ∑ n ∈ p.support.image (fun k => k + 1), g n :=
            (Finset.sum_image (fun a _ b _ h => hinj h)).symm
      _ ≤ ∑ n ∈ (Polynomial.X * p).support, g n :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => Nat.zero_le _
      _ = polyL1Norm (Polynomial.X * p) := rfl
  exact le_antisymm h1 h2

private lemma polyL1Norm_X_pow (k : ℕ) : polyL1Norm ((Polynomial.X : TPoly) ^ k) = 1 := by
  simp [polyL1Norm, Polynomial.support_X_pow]

private def mvPolyL1 (P : TPoly156) : ℕ :=
  ∑ m ∈ P.support, polyL1Norm (P.coeff m)

private lemma mvPolyL1_zero : mvPolyL1 0 = 0 := by simp [mvPolyL1]

private lemma mvPolyL1_add_le (P Q : TPoly156) : mvPolyL1 (P + Q) ≤ mvPolyL1 P + mvPolyL1 Q := by
  classical
  have hsub : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  calc
    mvPolyL1 (P + Q)
        = ∑ m ∈ (P + Q).support, polyL1Norm (P.coeff m + Q.coeff m) := by
          refine Finset.sum_congr rfl fun m _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    _ ≤ ∑ m ∈ P.support ∪ Q.support, polyL1Norm (P.coeff m + Q.coeff m) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ ≤ ∑ m ∈ P.support ∪ Q.support, (polyL1Norm (P.coeff m) + polyL1Norm (Q.coeff m)) :=
          Finset.sum_le_sum fun m _ => polyL1Norm_add_le _ _
    _ = (∑ m ∈ P.support ∪ Q.support, polyL1Norm (P.coeff m)) +
          ∑ m ∈ P.support ∪ Q.support, polyL1Norm (Q.coeff m) := Finset.sum_add_distrib
    _ = mvPolyL1 P + mvPolyL1 Q := by
          congr 1
          · exact (Finset.sum_subset Finset.subset_union_left fun m _ hm => by
              simp [MvPolynomial.notMem_support_iff.mp hm, polyL1Norm_zero]).symm
          · exact (Finset.sum_subset Finset.subset_union_right fun m _ hm => by
              simp [MvPolynomial.notMem_support_iff.mp hm, polyL1Norm_zero]).symm

private lemma mvPolyL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → TPoly156) :
    mvPolyL1 (∑ x ∈ s, f x) ≤ ∑ x ∈ s, mvPolyL1 (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvPolyL1_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (mvPolyL1_add_le _ _) (Nat.add_le_add_left ih _)

private lemma mvPolyL1_monomial_le (m : Fin 156 →₀ ℕ) (c : TPoly) :
    mvPolyL1 (MvPolynomial.monomial m c) ≤ polyL1Norm c := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [mvPolyL1_zero]
  · simp [mvPolyL1, MvPolynomial.support_monomial, hc]

private lemma mvPolyL1_mul_le (P Q : TPoly156) :
    mvPolyL1 (P * Q) ≤ mvPolyL1 P * mvPolyL1 Q := by
  classical
  have hP : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := MvPolynomial.as_sum P
  have hQ : Q = ∑ n ∈ Q.support, MvPolynomial.monomial n (Q.coeff n) := MvPolynomial.as_sum Q
  calc
    mvPolyL1 (P * Q)
        = mvPolyL1 ((∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m)) *
            ∑ n ∈ Q.support, MvPolynomial.monomial n (Q.coeff n)) := by
          conv_lhs => rw [hP, hQ]
    _ = mvPolyL1 (∑ m ∈ P.support, ∑ n ∈ Q.support,
            MvPolynomial.monomial (m + n) (P.coeff m * Q.coeff n)) := by
          rw [Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [MvPolynomial.monomial_mul_monomial]
    _ ≤ ∑ m ∈ P.support, mvPolyL1 (∑ n ∈ Q.support,
            MvPolynomial.monomial (m + n) (P.coeff m * Q.coeff n)) := mvPolyL1_sum_le _ _
    _ ≤ ∑ m ∈ P.support, ∑ n ∈ Q.support,
            mvPolyL1 (MvPolynomial.monomial (m + n) (P.coeff m * Q.coeff n)) :=
          Finset.sum_le_sum fun m _ => mvPolyL1_sum_le _ _
    _ ≤ ∑ m ∈ P.support, ∑ n ∈ Q.support, polyL1Norm (P.coeff m * Q.coeff n) :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => mvPolyL1_monomial_le _ _
    _ ≤ ∑ m ∈ P.support, ∑ n ∈ Q.support, polyL1Norm (P.coeff m) * polyL1Norm (Q.coeff n) :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => polyL1Norm_mul_le _ _
    _ = mvPolyL1 P * mvPolyL1 Q := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

private lemma mvPolyL1_map_C (P : Poly156) :
    mvPolyL1 (MvPolynomial.map Polynomial.C P) = l1Norm P := by
  classical
  have hsupp : (MvPolynomial.map Polynomial.C P).support = P.support := by
    ext m
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq, Polynomial.C_eq_zero]
  unfold mvPolyL1 l1Norm
  rw [hsupp]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_map]
  simp only [polyL1Norm]
  rw [Polynomial.support_C hne]
  simp

private def stepTerm (face : Fin 156 → Fin 3) (F : Poly156)
    (m : Fin 156 →₀ ℕ) (c : TPoly) : TPoly156 :=
  match (List.finRange 156).find? (fun i => decide (9 ≤ m i)) with
  | none => MvPolynomial.monomial m (Polynomial.X * c)
  | some i => MvPolynomial.monomial (m - Finsupp.single i 9) (-c) *
      MvPolynomial.map Polynomial.C (MvPolynomial.pderiv i (restrictFace face F))

private def reduceStep (face : Fin 156 → Fin 3) (F : Poly156) (P : TPoly156) : TPoly156 :=
  ∑ m ∈ P.support, stepTerm face F m (P.coeff m)

private noncomputable def evalT (t : ℝ) : TPoly →+* ℝ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℝ) t

private def evalTPoly (t : ℝ) (x : Fin 156 → ℝ) (P : TPoly156) : ℝ :=
  MvPolynomial.eval₂ (evalT t) x P

private lemma evalT_C (t : ℝ) (a : ℤ) : evalT t (Polynomial.C a) = (a : ℝ) := by
  unfold evalT
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

private lemma evalT_X (t : ℝ) : evalT t Polynomial.X = t := by
  unfold evalT
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private lemma evalT_zero (p : TPoly) : evalT 0 p = ((p.coeff 0 : ℤ) : ℝ) := by
  classical
  have h : evalT 0 p = ∑ m ∈ p.support, ((p.coeff m : ℤ) : ℝ) * (0 : ℝ) ^ m := by
    unfold evalT
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    rw [Polynomial.coe_eval₂RingHom, poly_eval₂_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rfl
  rw [h]
  by_cases h0 : 0 ∈ p.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm; rw [zero_pow hm, mul_zero]
    · intro hn; exact absurd h0 hn
  · have hzero : (∑ m ∈ p.support, ((p.coeff m : ℤ) : ℝ) * (0 : ℝ) ^ m) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        have hm0 : m ≠ 0 := fun heq => h0 (heq ▸ hm)
        rw [zero_pow hm0, mul_zero]
    rw [hzero, Polynomial.notMem_support_iff.mp h0, Int.cast_zero]

private lemma evalTPoly_reduceStep (face : Fin 156 → Fin 3) (F : Poly156)
    {t : ℝ} {x : Fin 156 → ℝ}
    (hcrit : ∀ i : Fin 156, face i = 2 →
      t * x i ^ 9 = -evalReal (MvPolynomial.pderiv i (restrictFace face F)) x)
    (P : TPoly156) (hsupp : ∀ m ∈ P.support, ∀ j : Fin 156, face j ≠ 2 → m j = 0) :
    evalTPoly t x (reduceStep face F P) = t * evalTPoly t x P := by
  classical
  unfold reduceStep evalTPoly
  rw [mv_eval₂_sum]
  conv_rhs => rw [MvPolynomial.as_sum P, mv_eval₂_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  unfold stepTerm
  cases hfind : (List.finRange 156).find? (fun i => decide (9 ≤ m i)) with
  | none =>
      rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial,
        map_mul (evalT t), evalT_X]
      ring
  | some i =>
      have h9 : 9 ≤ m i := of_decide_eq_true (List.find?_some (p := fun j => decide (9 ≤ m j)) hfind)
      have hi_act : face i = 2 := by
        by_contra hne
        have h0 := hsupp m hm i hne
        omega
      rw [mv_eval₂_mul, MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial,
        map_neg (evalT t)]
      let d : Fin 156 →₀ ℕ := Finsupp.single i 9
      let m' : Fin 156 →₀ ℕ := m - d
      have hsub_add : m' + d = m := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [m', d, Nat.sub_add_cancel h9]
        · simp [m', d, hji]
      have hd_prod : d.prod (fun j e => x j ^ e) = x i ^ 9 := by
        simp [d, Finsupp.prod_single_index]
      have hxpow : m'.prod (fun j e => x j ^ e) * x i ^ 9 = m.prod (fun j e => x j ^ e) := by
        rw [← hd_prod, ← Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          hsub_add]
      have hderiv_eq : MvPolynomial.eval₂ (evalT t) x
          (MvPolynomial.map Polynomial.C (MvPolynomial.pderiv i (restrictFace face F))) =
          evalReal (MvPolynomial.pderiv i (restrictFace face F)) x := by
        rw [MvPolynomial.eval₂_map]
        have hcomp : RingHom.comp (evalT t) Polynomial.C = Int.castRingHom ℝ := by
          ext k; simp [evalT]
        rw [hcomp]; rfl
      rw [hderiv_eq]
      change -(evalT t (P.coeff m)) * m'.prod (fun j e => x j ^ e) *
          evalReal (MvPolynomial.pderiv i (restrictFace face F)) x =
        t * (evalT t (P.coeff m) * m.prod (fun j e => x j ^ e))
      have hcrit_i := hcrit i hi_act
      calc
        -(evalT t (P.coeff m)) * m'.prod (fun j e => x j ^ e) *
            evalReal (MvPolynomial.pderiv i (restrictFace face F)) x
            = evalT t (P.coeff m) * (m'.prod (fun j e => x j ^ e) *
                (-evalReal (MvPolynomial.pderiv i (restrictFace face F)) x)) := by ring
        _ = evalT t (P.coeff m) * (m'.prod (fun j e => x j ^ e) * (t * x i ^ 9)) := by
              rw [hcrit_i]
        _ = t * (evalT t (P.coeff m) * (m'.prod (fun j e => x j ^ e) * x i ^ 9)) := by ring
        _ = t * (evalT t (P.coeff m) * m.prod (fun j e => x j ^ e)) := by rw [hxpow]

private lemma support_monomial_mul_poly_subset (a : Fin 156 →₀ ℕ) (c : TPoly) (Q : Poly156) :
    ∀ n ∈ (MvPolynomial.monomial a c * MvPolynomial.map Polynomial.C Q).support,
      ∃ r ∈ Q.support, n = a + r := by
  classical
  intro n hn
  have hQ : MvPolynomial.map Polynomial.C Q =
      ∑ r ∈ Q.support, MvPolynomial.monomial r (Polynomial.C (Q.coeff r)) := by
    conv_lhs => rw [MvPolynomial.as_sum Q, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MvPolynomial.map_monomial]
  have hmul : MvPolynomial.monomial a c * MvPolynomial.map Polynomial.C Q =
      ∑ r ∈ Q.support, MvPolynomial.monomial (a + r) (c * Polynomial.C (Q.coeff r)) := by
    rw [hQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MvPolynomial.monomial_mul_monomial]
  rw [hmul] at hn
  by_contra hnone
  push Not at hnone
  have hcoeff : (∑ r ∈ Q.support, MvPolynomial.monomial (a + r) (c * Polynomial.C (Q.coeff r))).coeff n = 0 := by
    rw [mv_coeff_sum]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro h
    exact absurd h.symm (hnone r hr)
  exact (MvPolynomial.notMem_support_iff.mpr hcoeff) hn

private lemma reduceStep_mem_support_active (face : Fin 156 → Fin 3) (F : Poly156)
    (P : TPoly156) (hsupp : ∀ m ∈ P.support, ∀ j : Fin 156, face j ≠ 2 → m j = 0) :
    ∀ n ∈ (reduceStep face F P).support, ∀ j : Fin 156, face j ≠ 2 → n j = 0 := by
  classical
  intro n hn j hj
  unfold reduceStep at hn
  have hm_mem : ∃ m ∈ P.support, n ∈ (stepTerm face F m (P.coeff m)).support := by
    by_contra hnone
    push Not at hnone
    have hcoeff : (∑ m ∈ P.support, stepTerm face F m (P.coeff m)).coeff n = 0 := by
      rw [mv_coeff_sum]
      exact Finset.sum_eq_zero fun m hm => MvPolynomial.notMem_support_iff.mp (hnone m hm)
    exact (MvPolynomial.notMem_support_iff.mpr hcoeff) hn
  rcases hm_mem with ⟨m, hm, hn_term⟩
  unfold stepTerm at hn_term
  cases hfind : (List.finRange 156).find? (fun i => decide (9 ≤ m i)) with
  | none =>
      rw [hfind] at hn_term
      have hnm : n = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hn_term)
      rw [hnm]
      exact hsupp m hm j hj
  | some i =>
      rw [hfind] at hn_term
      rcases support_monomial_mul_poly_subset _ _ _ n hn_term with ⟨r, hr, rfl⟩
      have hm0 := hsupp m hm j hj
      have hr0 := pderiv_mem_support_active face (restrictFace face F)
        (fun m' hm' k hk => restrictFace_mem_support_active face F hm' hk) i hr j hj
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      omega

private def UnfinishedMaxDeg (P : TPoly156) (d : ℕ) : Prop :=
  ∀ m ∈ P.support, (∀ i : Fin 156, m i ≤ 8) ∨ m.sum (fun _ e => e) ≤ d

private lemma reduceStep_degree_drop (face : Fin 156 → Fin 3) {F : Poly156}
    (hDeg : F.totalDegree ≤ 8) {P : TPoly156} {d : ℕ} (hP : UnfinishedMaxDeg P d) :
    UnfinishedMaxDeg (reduceStep face F P) (d - 2) := by
  classical
  intro n hn
  unfold reduceStep at hn
  have hm_mem : ∃ m ∈ P.support, n ∈ (stepTerm face F m (P.coeff m)).support := by
    by_contra hnone
    push Not at hnone
    have hcoeff : (∑ m ∈ P.support, stepTerm face F m (P.coeff m)).coeff n = 0 := by
      rw [mv_coeff_sum]
      exact Finset.sum_eq_zero fun m hm => MvPolynomial.notMem_support_iff.mp (hnone m hm)
    exact (MvPolynomial.notMem_support_iff.mpr hcoeff) hn
  rcases hm_mem with ⟨m, hm, hn_term⟩
  unfold stepTerm at hn_term
  cases hfind : (List.finRange 156).find? (fun i => decide (9 ≤ m i)) with
  | none =>
      rw [hfind] at hn_term
      have hnm : n = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hn_term)
      left
      intro i
      rw [hnm]
      by_contra hlt
      have h9 : decide (9 ≤ m i) = true := decide_eq_true (by omega)
      have hmem : i ∈ List.finRange 156 := List.mem_finRange i
      exact absurd (List.find?_eq_none.mp hfind i hmem) (by simp [h9])
  | some i =>
      rw [hfind] at hn_term
      have h9 : 9 ≤ m i := of_decide_eq_true (List.find?_some (p := fun j => decide (9 ≤ m j)) hfind)
      have hm_deg : m.sum (fun _ e => e) ≤ d := by
        rcases hP m hm with hsmall | hle
        · exact absurd h9 (by have := hsmall i; omega)
        · exact hle
      rcases support_monomial_mul_poly_subset _ _ _ n hn_term with ⟨r, hr, rfl⟩
      right
      have hr_deg : r.sum (fun _ e => e) ≤ 7 := by
        have hF_S : (restrictFace face F).totalDegree ≤ 8 :=
          le_trans (restrictFace_totalDegree_le face F) hDeg
        have hpd := pderiv_totalDegree_le (restrictFace face F) hF_S i
        exact le_trans (Finset.le_sup (f := fun t : Fin 156 →₀ ℕ => t.sum fun _ e => e) hr) hpd
      have hsub_add : (m - Finsupp.single i 9).sum (fun _ e => e) + 9 = m.sum (fun _ e => e) := by
        have hadd : (m - Finsupp.single i 9) + Finsupp.single i 9 = m := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [Nat.sub_add_cancel h9]
          · simp [hji]
        conv_rhs => rw [← hadd]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      have htot : ((m - Finsupp.single i 9) + r).sum (fun _ e => e) =
          (m - Finsupp.single i 9).sum (fun _ e => e) + r.sum (fun _ e => e) :=
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      omega

private lemma mvPolyL1_reduceStep_le (face : Fin 156 → Fin 3) {F : Poly156}
    (hDeg : F.totalDegree ≤ 8) (hL1 : l1Norm F < 10 ^ 9) (P : TPoly156) :
    mvPolyL1 (reduceStep face F P) ≤ 8 * 10 ^ 9 * mvPolyL1 P := by
  classical
  unfold reduceStep
  refine le_trans (mvPolyL1_sum_le _ _) ?_
  calc
    ∑ m ∈ P.support, mvPolyL1 (stepTerm face F m (P.coeff m))
        ≤ ∑ m ∈ P.support, 8 * 10 ^ 9 * polyL1Norm (P.coeff m) := by
          refine Finset.sum_le_sum fun m _ => ?_
          unfold stepTerm
          cases (List.finRange 156).find? (fun i => decide (9 ≤ m i)) with
          | none =>
              refine le_trans (mvPolyL1_monomial_le _ _) ?_
              rw [polyL1Norm_X_mul]
              exact Nat.le_mul_of_pos_left _ (by decide)
          | some i =>
              refine le_trans (mvPolyL1_mul_le _ _) ?_
              have h1 : mvPolyL1 (MvPolynomial.monomial (m - Finsupp.single i 9) (-P.coeff m)) ≤
                  polyL1Norm (P.coeff m) := by
                refine le_trans (mvPolyL1_monomial_le _ _) ?_
                rw [polyL1Norm_neg]
              have h2 : mvPolyL1 (MvPolynomial.map Polynomial.C (MvPolynomial.pderiv i (restrictFace face F))) ≤
                  8 * 10 ^ 9 := by
                rw [mvPolyL1_map_C]
                have hF_S_deg : (restrictFace face F).totalDegree ≤ 8 :=
                  le_trans (restrictFace_totalDegree_le face F) hDeg
                have hF_S_l1 : l1Norm (restrictFace face F) ≤ 10 ^ 9 :=
                  le_trans (restrictFace_l1Norm_le face F) hL1.le
                exact le_trans (pderiv_l1Norm_le _ i) (Nat.mul_le_mul hF_S_deg hF_S_l1)
              rw [mul_comm (8 * 10 ^ 9)]
              exact Nat.mul_le_mul h1 h2
    _ = 8 * 10 ^ 9 * mvPolyL1 P := by
          rw [← Finset.mul_sum]; rfl

private lemma mvPolyL1_reduceStep_iter_le (face : Fin 156 → Fin 3) {F : Poly156}
    (hDeg : F.totalDegree ≤ 8) (hL1 : l1Norm F < 10 ^ 9) (k : ℕ) (P : TPoly156) :
    mvPolyL1 ((reduceStep face F)^[k] P) ≤ (8 * 10 ^ 9) ^ k * mvPolyL1 P := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact le_trans (mvPolyL1_reduceStep_le face hDeg hL1 _) (Nat.mul_le_mul_left _ ih)

private def pertTPoly (face : Fin 156 → Fin 3) (F : Poly156) : TPoly156 :=
  MvPolynomial.map Polynomial.C (10 * restrictFace face F) +
    MvPolynomial.C Polynomial.X *
      ((∑ i ∈ activeCoords face, (MvPolynomial.X i : TPoly156) ^ 10) +
        MvPolynomial.C (Polynomial.C (((156 - (activeCoords face).card : ℕ) : ℤ))))

private lemma evalTPoly_pertTPoly (face : Fin 156 → Fin 3) (F : Poly156) (t : ℝ) (x : Cube156)
    (hface : faceOf x = face) :
    evalTPoly t (fun i => (x i).val) (pertTPoly face F) = pertG F t (fun i => (x i).val) := by
  classical
  unfold evalTPoly pertTPoly pertG
  have hx : ∀ i : Fin 156, (face i = 0 → (x i).val = -1) ∧ (face i = 1 → (x i).val = 1) := fun i =>
    ⟨fun h0 => faceOf_eq_zero ((congrFun hface i).symm ▸ h0),
     fun h1 => faceOf_eq_one ((congrFun hface i).symm ▸ h1)⟩
  rw [mv_eval₂_add, mv_eval₂_mul, MvPolynomial.eval₂_map, MvPolynomial.eval₂_C]
  have hcomp : RingHom.comp (evalT t) Polynomial.C = Int.castRingHom ℝ := by
    ext k; simp [evalT]
  have hF_S : MvPolynomial.eval₂ (RingHom.comp (evalT t) Polynomial.C)
      (fun i => (x i).val) (10 * restrictFace face F) = 10 * evalReal F (fun i => (x i).val) := by
    rw [hcomp, mv_eval₂_mul]
    have h10 : MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (x i).val) (10 : Poly156) = 10 := by
      simp
    rw [h10, show MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (x i).val) (restrictFace face F) =
      evalReal (restrictFace face F) (fun i => (x i).val) from rfl,
      evalReal_restrictFace face F _ hx]
  have hsum10 :
      MvPolynomial.eval₂ (evalT t) (fun i => (x i).val)
          ((∑ i ∈ activeCoords face, (MvPolynomial.X i : TPoly156) ^ 10) +
            MvPolynomial.C (Polynomial.C (((156 - (activeCoords face).card : ℕ) : ℤ)))) =
        ∑ i : Fin 156, (x i).val ^ 10 := by
    rw [mv_eval₂_add, mv_eval₂_sum, MvPolynomial.eval₂_C]
    have hpowX : ∀ i : Fin 156, MvPolynomial.eval₂ (evalT t) (fun j => (x j).val)
        ((MvPolynomial.X i : TPoly156) ^ 10) = (x i).val ^ 10 := fun i => by
      rw [mv_eval₂_pow, MvPolynomial.eval₂_X]
    simp_rw [hpowX]
    have hc_eval : evalT t (Polynomial.C (((156 - (activeCoords face).card : ℕ) : ℤ))) =
        ((156 - (activeCoords face).card : ℕ) : ℝ) := by
      rw [evalT_C]
      norm_cast
    rw [hc_eval]
    have hsplit : (∑ i : Fin 156, (x i).val ^ 10) =
        (∑ i ∈ activeCoords face, (x i).val ^ 10) +
          ∑ i ∈ Finset.univ.filter (fun i => face i ≠ 2), (x i).val ^ 10 := by
      unfold activeCoords
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => face i = 2)
        (fun i => (x i).val ^ 10)).symm
    have hnon : (∑ i ∈ Finset.univ.filter (fun i => face i ≠ 2), (x i).val ^ 10) =
        ((156 - (activeCoords face).card : ℕ) : ℝ) := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i => face i ≠ 2), (x i).val ^ 10 = 1 := by
        intro i hi
        have hne2 : face i ≠ 2 := (Finset.mem_filter.mp hi).2
        generalize hf : face i = f at hne2
        fin_cases f
        · rw [(hx i).1 hf]; norm_num
        · rw [(hx i).2 hf]; norm_num
        · exact absurd rfl hne2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun i => face i ≠ 2)).card = 156 - (activeCoords face).card := by
        have hsum_card :
            (Finset.univ.filter (fun i => face i = 2)).card +
              (Finset.univ.filter (fun i => face i ≠ 2)).card =
                (Finset.univ : Finset (Fin 156)).card :=
          Finset.card_filter_add_card_filter_not _
        have h156 : (Finset.univ : Finset (Fin 156)).card = 156 := by simp
        unfold activeCoords
        omega
      rw [hcard]
    rw [hsplit, hnon]
  rw [hF_S, hsum10, evalT_X]

private lemma pertTPoly_mem_support_active (face : Fin 156 → Fin 3) (F : Poly156) :
    ∀ m ∈ (pertTPoly face F).support, ∀ j : Fin 156, face j ≠ 2 → m j = 0 := by
  classical
  intro m hm j hj
  unfold pertTPoly at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hL | hR
  · have hm' : m ∈ (10 * restrictFace face F).support := by
      rw [MvPolynomial.mem_support_iff] at hL ⊢
      intro h0
      apply hL
      rw [MvPolynomial.coeff_map, h0, map_zero]
    have hm_sub : m ∈ (restrictFace face F).support := by
      by_contra hnot
      have h0 : (restrictFace face F).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnot
      have h10 : (10 * restrictFace face F).coeff m = 0 := by
        rw [show (10 : Poly156) = MvPolynomial.C 10 from rfl, MvPolynomial.coeff_C_mul, h0, mul_zero]
      exact (MvPolynomial.notMem_support_iff.mpr h10) hm'
    exact restrictFace_mem_support_active face F hm_sub hj
  · rw [MvPolynomial.C_mul', MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul] at hR
    have hR' : m ∈ ((∑ i ∈ activeCoords face, (MvPolynomial.X i : TPoly156) ^ 10) +
        MvPolynomial.C (Polynomial.C (((156 - (activeCoords face).card : ℕ) : ℤ)))).support := by
      rw [MvPolynomial.mem_support_iff]
      exact right_ne_zero_of_smul hR
    rcases Finset.mem_union.mp (MvPolynomial.support_add hR') with hSum | hConst
    · have hex : ∃ i ∈ activeCoords face, m ∈ (MvPolynomial.X i ^ 10 : TPoly156).support := by
        by_contra hnone
        push Not at hnone
        have h0 : (∑ i ∈ activeCoords face, (MvPolynomial.X i ^ 10 : TPoly156)).coeff m = 0 := by
          rw [mv_coeff_sum]
          exact Finset.sum_eq_zero fun i hi => MvPolynomial.notMem_support_iff.mp (hnone i hi)
        exact (MvPolynomial.notMem_support_iff.mpr h0) hSum
      rcases hex with ⟨i, hi, hm_i⟩
      have hact : face i = 2 := (Finset.mem_filter.mp hi).2
      have hm_eq : m = Finsupp.single i 10 := by
        rw [MvPolynomial.X_pow_eq_monomial] at hm_i
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm_i)
      rw [hm_eq, Finsupp.single_apply]
      split_ifs with hij
      · exact absurd (hij ▸ hact) hj
      · rfl
    · have hm0 : m = 0 := by
        by_contra hne
        have hc0 : (MvPolynomial.C (Polynomial.C (((156 - (activeCoords face).card : ℕ) : ℤ))) :
            TPoly156).coeff m = 0 := by
          rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)]
        exact (MvPolynomial.notMem_support_iff.mpr hc0) hConst
      rw [hm0]; rfl

private lemma pertTPoly_totalDegree_le (face : Fin 156 → Fin 3) {F : Poly156}
    (hDeg : F.totalDegree ≤ 8) :
    (pertTPoly face F).totalDegree ≤ 10 := by
  classical
  unfold pertTPoly
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine Finset.sup_le fun m hm => ?_
    have hm' : m ∈ (10 * restrictFace face F).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0
      apply hm
      rw [MvPolynomial.coeff_map, h0, map_zero]
    have hm_sub : m ∈ (restrictFace face F).support := by
      by_contra hnot
      have h0 : (restrictFace face F).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnot
      have h10 : (10 * restrictFace face F).coeff m = 0 := by
        rw [show (10 : Poly156) = MvPolynomial.C 10 from rfl, MvPolynomial.coeff_C_mul, h0, mul_zero]
      exact (MvPolynomial.notMem_support_iff.mpr h10) hm'
    refine le_trans (Finset.le_sup (f := fun t : Fin 156 →₀ ℕ => t.sum fun _ e => e) hm_sub) ?_
    exact le_trans (restrictFace_totalDegree_le face F) (le_trans hDeg (by decide))
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine Finset.sup_le fun m hm => ?_
      have hex : ∃ i ∈ activeCoords face, m ∈ (MvPolynomial.X i ^ 10 : TPoly156).support := by
        by_contra hnone
        push Not at hnone
        have h0 : (∑ i ∈ activeCoords face, (MvPolynomial.X i ^ 10 : TPoly156)).coeff m = 0 := by
          rw [mv_coeff_sum]
          exact Finset.sum_eq_zero fun i hi => MvPolynomial.notMem_support_iff.mp (hnone i hi)
        exact (MvPolynomial.notMem_support_iff.mpr h0) hm
      rcases hex with ⟨i, _, hm_i⟩
      rw [MvPolynomial.X_pow_eq_monomial] at hm_i
      have hm_eq : m = Finsupp.single i 10 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm_i)
      rw [hm_eq, Finsupp.sum_single_index rfl]
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _

private lemma pertTPoly_mvPolyL1_le (face : Fin 156 → Fin 3) {F : Poly156}
    (hL1 : l1Norm F < 10 ^ 9) :
    mvPolyL1 (pertTPoly face F) ≤ 10 ^ 10 + 156 := by
  classical
  unfold pertTPoly
  refine le_trans (mvPolyL1_add_le _ _) ?_
  have h1 : mvPolyL1 (MvPolynomial.map Polynomial.C (10 * restrictFace face F)) ≤ 10 ^ 10 := by
    rw [mvPolyL1_map_C]
    have h10mul : l1Norm (10 * restrictFace face F) ≤ 10 * l1Norm (restrictFace face F) := by
      have heq : (10 : Poly156) * restrictFace face F = MvPolynomial.C 10 * restrictFace face F := rfl
      have hsub : (MvPolynomial.C 10 * restrictFace face F).support ⊆ (restrictFace face F).support := by
        intro m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
        exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
      rw [heq]
      calc
        l1Norm (MvPolynomial.C 10 * restrictFace face F)
            = ∑ m ∈ (MvPolynomial.C 10 * restrictFace face F).support,
                (10 * (restrictFace face F).coeff m).natAbs := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [MvPolynomial.coeff_C_mul]
        _ ≤ ∑ m ∈ (restrictFace face F).support, (10 * (restrictFace face F).coeff m).natAbs :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
        _ = 10 * l1Norm (restrictFace face F) := by
              unfold l1Norm
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Int.natAbs_mul]; rfl
    exact le_trans h10mul (Nat.mul_le_mul_left 10 (le_trans (restrictFace_l1Norm_le face F) hL1.le))
  have h2 : mvPolyL1 (MvPolynomial.C Polynomial.X *
      ((∑ i ∈ activeCoords face, (MvPolynomial.X i : TPoly156) ^ 10) +
        MvPolynomial.C (Polynomial.C (((156 - (activeCoords face).card : ℕ) : ℤ))))) ≤ 156 := by
    rw [mul_add, Finset.mul_sum]
    refine le_trans (mvPolyL1_add_le _ _) ?_
    have ha : mvPolyL1 (∑ i ∈ activeCoords face, MvPolynomial.C Polynomial.X * (MvPolynomial.X i ^ 10 : TPoly156)) ≤
        (activeCoords face).card := by
      refine le_trans (mvPolyL1_sum_le _ _) ?_
      calc
        ∑ i ∈ activeCoords face, mvPolyL1 (MvPolynomial.C Polynomial.X * (MvPolynomial.X i ^ 10 : TPoly156))
            ≤ ∑ _i ∈ activeCoords face, 1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
              refine le_trans (mvPolyL1_monomial_le _ _) ?_
              rw [mul_one, ← pow_one (Polynomial.X : TPoly), polyL1Norm_X_pow 1]
        _ = (activeCoords face).card := by simp
    have hb : mvPolyL1 (MvPolynomial.C Polynomial.X *
        (MvPolynomial.C (Polynomial.C (((156 - (activeCoords face).card : ℕ) : ℤ))) : TPoly156)) ≤
        156 - (activeCoords face).card := by
      rw [← map_mul]
      change mvPolyL1 (MvPolynomial.monomial 0 _) ≤ _
      refine le_trans (mvPolyL1_monomial_le _ _) ?_
      rw [polyL1Norm_X_mul]
      refine le_trans (polyL1Norm_C _) ?_
      simp
    have hcard := activeCoords_card_le face
    omega
  exact Nat.add_le_add h1 h2

-- ============================================================================
-- Section 4: Determinant Height Polynomial, Factorization, and d(10μ) = 0
-- ============================================================================

private abbrev FaceIdx (face : Fin 156 → Fin 3) := { i : Fin 156 // face i = 2 } → Fin 9

private lemma card_faceIdx_eq (face : Fin 156 → Fin 3) :
    Fintype.card (FaceIdx face) = 9 ^ (activeCoords face).card := by
  rw [Fintype.card_fun, Fintype.card_fin]
  congr 1
  unfold activeCoords
  exact Fintype.card_subtype _

private lemma card_faceIdx_le_q6N (face : Fin 156 → Fin 3) :
    Fintype.card (FaceIdx face) ≤ q6N := by
  rw [card_faceIdx_eq]
  exact Nat.pow_le_pow_right (by decide) (activeCoords_card_le face)

private def toExp (face : Fin 156 → Fin 3) (u : FaceIdx face) : Fin 156 →₀ ℕ :=
  ∑ i : { i : Fin 156 // face i = 2 }, Finsupp.single i.1 (u i).val

private lemma finset_sum_finsupp_apply {α ι : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx]

private lemma finset_sum_finsupp_degree {α ι : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → α →₀ ℕ) :
    (∑ i ∈ s, f i).sum (fun _ e => e) = ∑ i ∈ s, (f i).sum (fun _ e => e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih]

private lemma toExp_apply (face : Fin 156 → Fin 3) (u : FaceIdx face) (j : Fin 156) :
    toExp face u j = if h : face j = 2 then (u ⟨j, h⟩).val else 0 := by
  unfold toExp
  rw [finset_sum_finsupp_apply]
  by_cases hj : face j = 2
  · rw [dite_eq_left_of_eq_true (eq_true hj), Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have hne : b.1 ≠ j := fun h => hb (Subtype.ext h)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right_of_eq_false (eq_false hj)]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : b.1 ≠ j := fun h => hj (h ▸ b.2)
    simp [hne]

private lemma toExp_injective (face : Fin 156 → Fin 3) : Function.Injective (toExp face) := by
  intro u v huv
  funext ⟨i, hi⟩
  apply Fin.ext
  have h := congrArg (fun f : Fin 156 →₀ ℕ => f i) huv
  simpa [toExp_apply, hi] using h

private lemma exists_toExp_of_bounded (face : Fin 156 → Fin 3) {m : Fin 156 →₀ ℕ}
    (hbnd : ∀ i : Fin 156, m i ≤ 8) (hsupp : ∀ i : Fin 156, face i ≠ 2 → m i = 0) :
    ∃ u : FaceIdx face, toExp face u = m := by
  refine ⟨fun ⟨i, _⟩ => ⟨m i, by have := hbnd i; omega⟩, ?_⟩
  ext j
  rw [toExp_apply]
  split_ifs with hj
  · rfl
  · exact (hsupp j hj).symm

private lemma toExp_degree_le (face : Fin 156 → Fin 3) (u : FaceIdx face) :
    (toExp face u).sum (fun _ e => e) ≤ 1248 := by
  unfold toExp
  rw [finset_sum_finsupp_degree]
  calc
    ∑ i : { i : Fin 156 // face i = 2 }, (Finsupp.single i.1 (u i).val).sum (fun _ e => e)
        = ∑ i : { i : Fin 156 // face i = 2 }, (u i).val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finsupp.sum_single_index rfl]
    _ ≤ ∑ _i : { i : Fin 156 // face i = 2 }, 8 :=
          Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (u i).isLt
    _ = (activeCoords face).card * 8 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          unfold activeCoords
          exact Fintype.card_subtype _
    _ ≤ 156 * 8 := Nat.mul_le_mul_right 8 (activeCoords_card_le face)
    _ = 1248 := by decide

private lemma toExp_zero_index (face : Fin 156 → Fin 3) :
    toExp face (fun _ => 0) = 0 := by
  ext j
  simp [toExp_apply]

private def tzPolyL1 (P : TZPoly) : ℕ :=
  ∑ j ∈ P.support, polyL1Norm (P.coeff j)

private lemma tzPolyL1_zero : tzPolyL1 0 = 0 := by simp [tzPolyL1]

private lemma tzPolyL1_neg (P : TZPoly) : tzPolyL1 (-P) = tzPolyL1 P := by
  unfold tzPolyL1
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_neg, polyL1Norm_neg]

private lemma tzPolyL1_add_le (P Q : TZPoly) : tzPolyL1 (P + Q) ≤ tzPolyL1 P + tzPolyL1 Q := by
  classical
  have hsub : (P + Q).support ⊆ P.support ∪ Q.support := Polynomial.support_add
  calc
    tzPolyL1 (P + Q)
        = ∑ j ∈ (P + Q).support, polyL1Norm (P.coeff j + Q.coeff j) := by
          refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_add]
    _ ≤ ∑ j ∈ P.support ∪ Q.support, polyL1Norm (P.coeff j + Q.coeff j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ ≤ ∑ j ∈ P.support ∪ Q.support, (polyL1Norm (P.coeff j) + polyL1Norm (Q.coeff j)) :=
          Finset.sum_le_sum fun j _ => polyL1Norm_add_le _ _
    _ = (∑ j ∈ P.support ∪ Q.support, polyL1Norm (P.coeff j)) +
          ∑ j ∈ P.support ∪ Q.support, polyL1Norm (Q.coeff j) := Finset.sum_add_distrib
    _ = tzPolyL1 P + tzPolyL1 Q := by
          congr 1
          · exact (Finset.sum_subset Finset.subset_union_left fun j _ hj => by
              simp [Polynomial.notMem_support_iff.mp hj, polyL1Norm_zero]).symm
          · exact (Finset.sum_subset Finset.subset_union_right fun j _ hj => by
              simp [Polynomial.notMem_support_iff.mp hj, polyL1Norm_zero]).symm

private lemma tzPolyL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → TZPoly) :
    tzPolyL1 (∑ x ∈ s, f x) ≤ ∑ x ∈ s, tzPolyL1 (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tzPolyL1_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (tzPolyL1_add_le _ _) (Nat.add_le_add_left ih _)

private lemma tzPolyL1_monomial_le (n : ℕ) (c : TPoly) :
    tzPolyL1 (Polynomial.monomial n c) ≤ polyL1Norm c := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [tzPolyL1_zero]
  · simp [tzPolyL1, Polynomial.support_monomial n hc]

private lemma tzPolyL1_mul_le (P Q : TZPoly) : tzPolyL1 (P * Q) ≤ tzPolyL1 P * tzPolyL1 Q := by
  classical
  have hP : P = ∑ i ∈ P.support, Polynomial.monomial i (P.coeff i) := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hQ : Q = ∑ j ∈ Q.support, Polynomial.monomial j (Q.coeff j) := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
  calc
    tzPolyL1 (P * Q)
        = tzPolyL1 ((∑ i ∈ P.support, Polynomial.monomial i (P.coeff i)) *
            ∑ j ∈ Q.support, Polynomial.monomial j (Q.coeff j)) := by
          conv_lhs => rw [hP, hQ]
    _ = tzPolyL1 (∑ i ∈ P.support, ∑ j ∈ Q.support,
            Polynomial.monomial (i + j) (P.coeff i * Q.coeff j)) := by
          rw [Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.monomial_mul_monomial]
    _ ≤ ∑ i ∈ P.support, tzPolyL1 (∑ j ∈ Q.support,
            Polynomial.monomial (i + j) (P.coeff i * Q.coeff j)) := tzPolyL1_sum_le _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support,
            tzPolyL1 (Polynomial.monomial (i + j) (P.coeff i * Q.coeff j)) :=
          Finset.sum_le_sum fun i _ => tzPolyL1_sum_le _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, polyL1Norm (P.coeff i * Q.coeff j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => tzPolyL1_monomial_le _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, polyL1Norm (P.coeff i) * polyL1Norm (Q.coeff j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => polyL1Norm_mul_le _ _
    _ = tzPolyL1 P * tzPolyL1 Q := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

private lemma tzPolyL1_prod_le {ι : Type*} (s : Finset ι) (f : ι → TZPoly) {B : ℕ}
    (hf : ∀ x ∈ s, tzPolyL1 (f x) ≤ B) :
    tzPolyL1 (∏ x ∈ s, f x) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
      exact le_trans (tzPolyL1_monomial_le 0 1) (le_trans (polyL1Norm_C 1) (by decide))
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
      exact le_trans (tzPolyL1_mul_le _ _) (Nat.mul_le_mul h1 h2)

private lemma prod_linear_coeff_card {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : TPoly) (b : ι → TPoly) :
    (∏ i ∈ s, (Polynomial.C a * Polynomial.X - Polynomial.C (b i))).coeff s.card = a ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hdeg_prod : (∏ j ∈ s, (Polynomial.C a * Polynomial.X - Polynomial.C (b j))).natDegree ≤ s.card := by
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        calc
          ∑ j ∈ s, (Polynomial.C a * Polynomial.X - Polynomial.C (b j)).natDegree
              ≤ ∑ _j ∈ s, 1 := by
                refine Finset.sum_le_sum fun j _ => ?_
                exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le
                  (le_trans (Polynomial.natDegree_mul_le) (by simp [Polynomial.natDegree_C]))
                  (by simp [Polynomial.natDegree_C]))
          _ = s.card := by simp
      have hdeg_lin : (Polynomial.C a * Polynomial.X - Polynomial.C (b i)).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le
          (le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_C]))
          (by simp [Polynomial.natDegree_C]))
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
      let P : TZPoly := ∏ j ∈ s, (Polynomial.C a * Polynomial.X - Polynomial.C (b j))
      rw [sub_mul]
      rw [Polynomial.coeff_sub]
      have h1 : (Polynomial.C a * Polynomial.X * P).coeff (s.card + 1) = a ^ s.card * a := by
        rw [mul_right_comm (Polynomial.C a) Polynomial.X P, Polynomial.coeff_mul_X,
          Polynomial.coeff_C_mul, ih, mul_comm]
      have h2 : (Polynomial.C (b i) * P).coeff (s.card + 1) = 0 := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt hdeg_prod (Nat.lt_succ_self _)), mul_zero]
      rw [h1, h2, sub_zero]

private lemma det_diag_linear_coeff_card {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n TZPoly) (a : TPoly) (b : n → TPoly)
    (hdiag : ∀ i : n, M i i = Polynomial.C a * Polynomial.X - Polynomial.C (b i))
    (hoff_gen : ∀ i j : n, i ≠ j → (M i j).natDegree = 0) :
    M.det.coeff (Fintype.card n) = a ^ Fintype.card n := by
  classical
  rw [Matrix.det_apply', poly_coeff_sum]
  have hperm : ∀ σ : Equiv.Perm n,
      (((Equiv.Perm.sign σ : ℤ) : TZPoly) * ∏ i : n, M (σ i) i).coeff (Fintype.card n) =
        if σ = 1 then a ^ Fintype.card n else 0 := by
    intro σ
    by_cases h1 : σ = 1
    · subst h1
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
        ↓reduceIte]
      have hcongr : (∏ i : n, M i i) = ∏ i : n, (Polynomial.C a * Polynomial.X - Polynomial.C (b i)) :=
        Finset.prod_congr rfl fun i _ => hdiag i
      rw [hcongr]
      exact prod_linear_coeff_card Finset.univ a b
    · rw [ite_eq_right h1]
      have hne : ∃ i₀ : n, σ i₀ ≠ i₀ := by
        by_contra hall
        push Not at hall
        exact h1 (Equiv.ext hall)
      rcases hne with ⟨i₀, hi₀⟩
      have hdeg_le : (∏ i : n, M (σ i) i).natDegree < Fintype.card n := by
        have hsplit : (∏ i : n, M (σ i) i) = M (σ i₀) i₀ * ∏ i ∈ Finset.univ.erase i₀, M (σ i) i :=
          (Finset.mul_prod_erase Finset.univ (fun i => M (σ i) i) (Finset.mem_univ i₀)).symm
        rw [hsplit]
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        rw [hoff_gen (σ i₀) i₀ hi₀, zero_add]
        refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
        calc
          ∑ i ∈ Finset.univ.erase i₀, (M (σ i) i).natDegree
              ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hσi : σ i = i
                · rw [hσi, hdiag i]
                  exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le
                    (le_trans Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_C]))
                    (by simp [Polynomial.natDegree_C]))
                · rw [hoff_gen (σ i) i hσi]; exact Nat.zero_le 1
          _ = (Finset.univ.erase i₀).card := by simp
          _ < Fintype.card n := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
                exact Nat.pred_lt (Fintype.card_pos_iff.mpr ⟨i₀⟩).ne'
      have hcoeff0 := Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_le
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · simp [hs, hcoeff0]
      · have hneg : ((((-1 : ℤ) : TZPoly) * ∏ i : n, M (σ i) i)) = -(∏ i : n, M (σ i) i) := by
          ring
        rw [hs, Units.val_neg, Units.val_one, hneg, Polynomial.coeff_neg, hcoeff0, neg_zero]
  rw [Finset.sum_congr rfl fun σ _ => hperm σ]
  simp

private def divT (p : TPoly) (k : ℕ) : TPoly :=
  ∑ m ∈ p.support.filter (fun m => k ≤ m), Polynomial.monomial (m - k) (p.coeff m)

private lemma divT_coeff_zero (p : TPoly) (k : ℕ) :
    (divT p k).coeff 0 = p.coeff k := by
  classical
  unfold divT
  rw [poly_coeff_sum]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m hm hmk
      have hle : k ≤ m := (Finset.mem_filter.mp hm).2
      rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hk, le_rfl⟩) hnot
  · have h0 : (∑ m ∈ p.support.filter (fun m => k ≤ m),
        (Polynomial.monomial (m - k) (p.coeff m)).coeff 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_supp : m ∈ p.support := (Finset.mem_filter.mp hm).1
      have hle : k ≤ m := (Finset.mem_filter.mp hm).2
      have hne : m ≠ k := fun h => hk (h ▸ hm_supp)
      rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
    rw [h0, Polynomial.notMem_support_iff.mp hk]

private lemma t_pow_mul_evalT_divT (p : TPoly) (k : ℕ)
    (hk : ∀ m ∈ p.support, k ≤ m) (t : ℝ) :
    t ^ k * evalT t (divT p k) = evalT t p := by
  classical
  unfold divT evalT
  have hfilt : p.support.filter (fun m => k ≤ m) = p.support :=
    Finset.filter_true_of_mem hk
  rw [hfilt, Polynomial.coe_eval₂RingHom, poly_eval₂_sum, Finset.mul_sum]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [poly_eval₂_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : k ≤ m := hk m hm
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp_rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  dsimp
  calc
    t ^ k * ((p.coeff m : ℝ) * t ^ (m - k))
        = (p.coeff m : ℝ) * (t ^ k * t ^ (m - k)) := by ring
    _ = (p.coeff m : ℝ) * t ^ m := by rw [← pow_add, Nat.add_sub_cancel' hle]

private lemma det_entry_l1_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n TZPoly) {B : ℕ} (hM : ∀ u v : n, tzPolyL1 (M u v) ≤ B) :
    tzPolyL1 M.det ≤ Nat.factorial (Fintype.card n) * B ^ Fintype.card n := by
  classical
  rw [Matrix.det_apply']
  refine le_trans (tzPolyL1_sum_le _ _) ?_
  calc
    ∑ σ : Equiv.Perm n, tzPolyL1 (((Equiv.Perm.sign σ : ℤ) : TZPoly) * ∏ u : n, M (σ u) u)
        ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : tzPolyL1 (((Equiv.Perm.sign σ : ℤ) : TZPoly) * ∏ u : n, M (σ u) u) =
              tzPolyL1 (∏ u : n, M (σ u) u) := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · simp [hs]
            · have hneg : ((((-1 : ℤ) : TZPoly) * ∏ u : n, M (σ u) u)) = -(∏ u : n, M (σ u) u) := by
                ring
              rw [hs, Units.val_neg, Units.val_one, hneg, tzPolyL1_neg]
          rw [hsign]
          simpa [Finset.card_univ] using tzPolyL1_prod_le Finset.univ
            (fun u => M (σ u) u) fun u _ => hM (σ u) u
    _ = Nat.factorial (Fintype.card n) * B ^ Fintype.card n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

private def nRedVec (face : Fin 156 → Fin 3) (F : Poly156) (K : ℕ) (u : FaceIdx face) :
    TPoly156 :=
  (reduceStep face F)^[K] (MvPolynomial.monomial (toExp face u) 1 * pertTPoly face F)

private def aMat (face : Fin 156 → Fin 3) (F : Poly156) (K : ℕ) (u v : FaceIdx face) : TPoly :=
  (nRedVec face F K u).coeff (toExp face v)

private def charMat (face : Fin 156 → Fin 3) (F : Poly156) (K : ℕ) :
    Matrix (FaceIdx face) (FaceIdx face) TZPoly := fun u v =>
  if u = v then Polynomial.C (Polynomial.X ^ K) * Polynomial.X - Polynomial.C (aMat face F K u v)
  else -Polynomial.C (aMat face F K u v)

private lemma qhp_entry_bound_calc {K a b : ℕ} (ha : a ≤ b)
    (hb : b ≤ (8 * 10 ^ 9) ^ K * (10 ^ 10 + 156)) :
    a ≤ (10 ^ 10 + 156) * (8 * 10 ^ 9) ^ K := by
  rw [Nat.mul_comm (10 ^ 10 + 156)]
  exact le_trans ha hb

private lemma q6AlgebraicHeightTerms_gen (F : Poly156) (hDeg : F.totalDegree ≤ 8)
    (hL1 : l1Norm F < 10 ^ 9) (hPos : ∀ x : Cube156, 0 < evalReal F (fun i => (x i).val))
    (K : ℕ) (hK : 1258 ≤ 2 * K) :
    ∃ (minVal : ℝ) (face : Fin 156 → Fin 3) (charPoly : TPoly),
      0 < minVal ∧
      ((∀ x : Cube156, minVal ≤ evalReal F (fun i => (x i).val)) ∧
       (∃ x₀ : Cube156, evalReal F (fun i => (x₀ i).val) = minVal)) ∧
      Fintype.card (FaceIdx face) ≤ q6N ∧
      charPoly ≠ 0 ∧
      polyL1Norm charPoly ≤ Nat.factorial (Fintype.card (FaceIdx face)) *
        (1 + (10 ^ 10 + 156) * (8 * 10 ^ 9) ^ K) ^ Fintype.card (FaceIdx face) ∧
      Polynomial.aeval (10 * minVal) charPoly = 0 := by
  classical
  -- Step 1: Global minimum μ > 0 of F on Cube156
  let fF : Cube156 → ℝ := fun x => evalReal F (fun i => (x i).val)
  have hcontF : Continuous fF := continuous_evalReal F
  obtain ⟨x₀, hx₀⟩ := MUB.ExtensionCurvatureObstruction.exists_min_on_compact fF hcontF
  let minVal : ℝ := fF x₀
  have hMinPos : 0 < minVal := hPos x₀
  -- Step 2: Perturbed minimizers on a constant face subsequence t_k = 1 / (φ k + 1) → 0
  obtain ⟨face, φ, xSeq, hStrict, hFaceSeq, hMinSeq⟩ := exists_constFace_subseq F
  -- Step 3: Reduced matrix M(t) and characteristic polynomial D(t, z)
  let N_red := nRedVec face F K
  let A_mat := aMat face F K
  let M_poly := charMat face F K
  let D : TZPoly := M_poly.det
  let q : ℕ := Fintype.card (FaceIdx face)
  -- Nonzeroness via coeff q D = X^(K * q) ≠ 0
  have hD_coeff_q : D.coeff q = Polynomial.X ^ (K * q) := by
    have h1 : D.coeff q = (Polynomial.X ^ K) ^ q :=
      det_diag_linear_coeff_card M_poly (Polynomial.X ^ K) (fun u => A_mat u u)
        (fun u => by simp [M_poly, charMat, A_mat])
        (fun u v huv => by simp [M_poly, charMat, huv, Polynomial.natDegree_C])
    rw [h1, ← pow_mul]
  have hD_ne : D ≠ 0 := by
    intro h0
    have hq0 : D.coeff q = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hD_coeff_q] at hq0
    exact (pow_ne_zero (K * q) Polynomial.X_ne_zero) hq0
  have hD_supp_ne : D.support.Nonempty := Polynomial.support_nonempty.mpr hD_ne
  -- Step 4: Entry L1 bound and determinant height bound
  let entryB : ℕ := (10 ^ 10 + 156) * (8 * 10 ^ 9) ^ K
  have hA_bound : ∀ u v : FaceIdx face, polyL1Norm (A_mat u v) ≤ entryB := by
    intro u v
    have hcoeff : polyL1Norm ((N_red u).coeff (toExp face v)) ≤ mvPolyL1 (N_red u) := by
      by_cases hv : toExp face v ∈ (N_red u).support
      · exact Finset.single_le_sum (f := fun m => polyL1Norm ((N_red u).coeff m))
          (fun _ _ => Nat.zero_le _) hv
      · simp [MvPolynomial.notMem_support_iff.mp hv, polyL1Norm_zero]
    have hN_l1 : mvPolyL1 (N_red u) ≤ (8 * 10 ^ 9) ^ K * mvPolyL1
        (MvPolynomial.monomial (toExp face u) 1 * pertTPoly face F) :=
      mvPolyL1_reduceStep_iter_le face hDeg hL1 K _
    have hinit : mvPolyL1 (MvPolynomial.monomial (toExp face u) 1 * pertTPoly face F) ≤ 10 ^ 10 + 156 := by
      refine le_trans (mvPolyL1_mul_le _ _) ?_
      have hm1 : mvPolyL1 (MvPolynomial.monomial (toExp face u) (1 : TPoly)) ≤ 1 := by
        refine le_trans (mvPolyL1_monomial_le _ _) ?_
        simpa using polyL1Norm_C 1
      calc
        mvPolyL1 (MvPolynomial.monomial (toExp face u) 1) * mvPolyL1 (pertTPoly face F)
            ≤ 1 * (10 ^ 10 + 156) := Nat.mul_le_mul hm1 (pertTPoly_mvPolyL1_le face hL1)
        _ = 10 ^ 10 + 156 := one_mul _
    exact qhp_entry_bound_calc hcoeff (le_trans hN_l1 (Nat.mul_le_mul_left _ hinit))
  have hM_bound : ∀ u v : FaceIdx face, tzPolyL1 (M_poly u v) ≤ 1 + entryB := by
    intro u v
    by_cases huv : u = v
    · dsimp only [M_poly, charMat]
      rw [ite_eq_left huv]
      have hsub : Polynomial.C (Polynomial.X ^ K) * Polynomial.X - Polynomial.C (A_mat u v) =
          Polynomial.C (Polynomial.X ^ K) * Polynomial.X + (-Polynomial.C (A_mat u v)) := by
        ring
      rw [hsub]
      refine le_trans (tzPolyL1_add_le _ _) ?_
      have h1 : tzPolyL1 (Polynomial.C (Polynomial.X ^ K) * Polynomial.X) ≤ 1 := by
        rw [← pow_one (Polynomial.X : TZPoly), Polynomial.C_mul_X_pow_eq_monomial]
        refine le_trans (tzPolyL1_monomial_le 1 _) ?_
        rw [polyL1Norm_X_pow]
      have h2 : tzPolyL1 (-Polynomial.C (A_mat u v)) ≤ entryB := by
        rw [tzPolyL1_neg, ← Polynomial.monomial_zero_left]
        exact le_trans (tzPolyL1_monomial_le 0 _) (hA_bound u v)
      exact Nat.add_le_add h1 h2
    · dsimp only [M_poly, charMat]
      rw [ite_eq_right huv, tzPolyL1_neg, ← Polynomial.monomial_zero_left]
      exact le_trans (tzPolyL1_monomial_le 0 _) (le_trans (hA_bound u v) (Nat.le_add_left _ 1))
  have hD_l1 : tzPolyL1 D ≤ Nat.factorial q * (1 + entryB) ^ q :=
    det_entry_l1_le M_poly hM_bound
  -- Step 5: Minimal t-power extraction -> charPoly : Polynomial ℤ
  let tDegs := D.support.image fun j => (D.coeff j).natTrailingDegree
  have htDegs_ne : tDegs.Nonempty := hD_supp_ne.image _
  let k : ℕ := tDegs.min' htDegs_ne
  have hk_mem : k ∈ tDegs := Finset.min'_mem tDegs htDegs_ne
  obtain ⟨j₀, hj₀_supp, hj₀_eq⟩ := Finset.mem_image.mp hk_mem
  have hk_le_all : ∀ j ∈ D.support, ∀ m ∈ (D.coeff j).support, k ≤ m := by
    intro j hj m hm
    have hm_ne : (D.coeff j).coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm
    have htr : (D.coeff j).natTrailingDegree ≤ m := Polynomial.natTrailingDegree_le_of_ne_zero hm_ne
    have hk_le_j : k ≤ (D.coeff j).natTrailingDegree :=
      Finset.min'_le tDegs _ (Finset.mem_image_of_mem _ hj)
    exact le_trans hk_le_j htr
  let charPoly : TPoly := ∑ j ∈ D.support, Polynomial.monomial j ((D.coeff j).coeff k)
  have hcharPoly_coeff : ∀ j : ℕ, charPoly.coeff j =
      if j ∈ D.support then (D.coeff j).coeff k else 0 := by
    intro j
    dsimp [charPoly]
    rw [poly_coeff_sum]
    by_cases hj : j ∈ D.support
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; rw [Polynomial.coeff_monomial_apply, ite_eq_right hij]
      · intro hnot; exact absurd hj hnot
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [Polynomial.coeff_monomial_apply, ite_eq_right hij]
  have hcharPoly_ne : charPoly ≠ 0 := by
    intro h0
    have hc0 : charPoly.coeff j₀ = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hcharPoly_coeff j₀, ite_eq_left hj₀_supp, ← hj₀_eq] at hc0
    have hj₀_ne : D.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀_supp
    exact (Polynomial.coeff_natTrailingDegree_eq_zero.not.mpr hj₀_ne) hc0
  have hcharPoly_l1 : polyL1Norm charPoly ≤
      Nat.factorial q * (1 + entryB) ^ q := by
    have hsupp : charPoly.support ⊆ D.support := by
      intro j hj
      rw [Polynomial.mem_support_iff, hcharPoly_coeff j] at hj
      by_contra hnot
      simp [hnot] at hj
    refine le_trans ?_ hD_l1
    calc
      polyL1Norm charPoly
          = ∑ j ∈ charPoly.support, (charPoly.coeff j).natAbs := rfl
      _ ≤ ∑ j ∈ D.support, (charPoly.coeff j).natAbs :=
            Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => Nat.zero_le _
      _ = ∑ j ∈ D.support, ((D.coeff j).coeff k).natAbs := by
            refine Finset.sum_congr rfl fun j hj => by rw [hcharPoly_coeff j, ite_eq_left hj]
      _ ≤ ∑ j ∈ D.support, polyL1Norm (D.coeff j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hk_in : k ∈ (D.coeff j).support
            · exact Finset.single_le_sum (f := fun m => ((D.coeff j).coeff m).natAbs)
                (fun _ _ => Nat.zero_le _) hk_in
            · simp [Polynomial.notMem_support_iff.mp hk_in]
      _ = tzPolyL1 D := rfl
  -- Step 6: Eigenvalue equation along subsequence and limit t_s → 0
  have hQ₀_props : ∀ u : FaceIdx face,
      (∀ m ∈ (MvPolynomial.monomial (toExp face u) (1 : TPoly) * pertTPoly face F).support,
        ∀ j : Fin 156, face j ≠ 2 → m j = 0) ∧
      UnfinishedMaxDeg (MvPolynomial.monomial (toExp face u) (1 : TPoly) * pertTPoly face F) 1258 := by
    intro u
    let P := pertTPoly face F
    have hmul_sum : MvPolynomial.monomial (toExp face u) (1 : TPoly) * P =
        ∑ r ∈ P.support, MvPolynomial.monomial (toExp face u + r) (P.coeff r) := by
      conv_lhs => rw [MvPolynomial.as_sum P, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
    have hmem : ∀ m ∈ (MvPolynomial.monomial (toExp face u) (1 : TPoly) * P).support,
        ∃ r ∈ P.support, m = toExp face u + r := by
      intro m hm
      rw [hmul_sum] at hm
      by_contra hnone
      push Not at hnone
      have h0 : (∑ r ∈ P.support, MvPolynomial.monomial (toExp face u + r) (P.coeff r)).coeff m = 0 := by
        rw [mv_coeff_sum]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro h
        exact absurd h.symm (hnone r hr)
      exact (MvPolynomial.notMem_support_iff.mpr h0) hm
    refine ⟨fun m hm j hj => ?_, fun m hm => ?_⟩
    · rcases hmem m hm with ⟨r, hr, rfl⟩
      simp only [Finsupp.coe_add, Pi.add_apply]
      have hu0 : toExp face u j = 0 := by simp [toExp_apply, hj]
      have hr0 := pertTPoly_mem_support_active face F r hr j hj
      omega
    · rcases hmem m hm with ⟨r, hr, rfl⟩
      right
      have hdeg_r : r.sum (fun _ e => e) ≤ 10 :=
        le_trans (Finset.le_sup (f := fun t : Fin 156 →₀ ℕ => t.sum fun _ e => e) hr)
          (pertTPoly_totalDegree_le face hDeg)
      have hdeg_u : (toExp face u).sum (fun _ e => e) ≤ 1248 := toExp_degree_le face u
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      omega
  have hiter_props : ∀ (u : FaceIdx face) (n : ℕ),
      (∀ m ∈ ((reduceStep face F)^[n]
          (MvPolynomial.monomial (toExp face u) (1 : TPoly) * pertTPoly face F)).support,
        ∀ j : Fin 156, face j ≠ 2 → m j = 0) ∧
      UnfinishedMaxDeg ((reduceStep face F)^[n]
          (MvPolynomial.monomial (toExp face u) (1 : TPoly) * pertTPoly face F)) (1258 - 2 * n) := by
    intro u n
    induction n with
    | zero => simpa using hQ₀_props u
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨reduceStep_mem_support_active face F _ ih.1, ?_⟩
        have hdrop := reduceStep_degree_drop face hDeg ih.2
        simpa [Nat.mul_succ, Nat.sub_sub] using hdrop
  have hN_red_basis : ∀ u : FaceIdx face, ∀ n ∈ (N_red u).support,
      ∃ v : FaceIdx face, toExp face v = n := by
    intro u n hn
    have hprops := hiter_props u K
    have h1 : ∀ j : Fin 156, face j ≠ 2 → n j = 0 := hprops.1 n hn
    have h2 : ∀ i : Fin 156, n i ≤ 8 := by
      rcases hprops.2 n hn with hle | hsum
      · exact hle
      · have h0 : n.sum (fun _ e => e) = 0 := by omega
        intro i
        have hi_le : n i ≤ n.sum (fun _ e => e) := by
          by_cases hni : n i = 0
          · omega
          · exact Finset.single_le_sum (f := fun j => n j) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hni)
        omega
    exact exists_toExp_of_bounded face h2 h1
  have hN_red_sum : ∀ u : FaceIdx face,
      N_red u = ∑ v : FaceIdx face, MvPolynomial.monomial (toExp face v) (A_mat u v) := by
    intro u
    apply MvPolynomial.ext
    intro n
    rw [mv_coeff_sum]
    by_cases hn_mem : ∃ v : FaceIdx face, toExp face v = n
    · rcases hn_mem with ⟨v, rfl⟩
      rw [Finset.sum_eq_single v]
      · simp [A_mat, aMat, N_red, MvPolynomial.coeff_monomial]
      · intro w _ hwv
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => hwv (toExp_injective face h))]
      · intro hv_not; exact absurd (Finset.mem_univ v) hv_not
    · have hzero : (N_red u).coeff n = 0 := by
        by_contra hne
        exact hn_mem (hN_red_basis u n (MvPolynomial.mem_support_iff.mpr hne))
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => hn_mem ⟨v, h⟩)]
  let evalMonom : (Fin 156 → ℝ) → (Fin 156 →₀ ℕ) → ℝ := fun x m =>
    ∏ i ∈ m.support, x i ^ m i
  let evalTZ (t z : ℝ) : TZPoly →+* ℝ := Polynomial.eval₂RingHom (evalT t) z
  have hDet_zero : ∀ s : ℕ,
      let t_s : ℝ := (1 : ℝ) / ((φ s : ℝ) + 1)
      let x_s : Cube156 := xSeq s
      let lam_s : ℝ := pertG F t_s (fun i => (x_s i).val)
      evalTZ t_s lam_s D = 0 := by
    intro s t_s x_s lam_s
    have hcrit : ∀ i : Fin 156, face i = 2 →
        t_s * (x_s i).val ^ 9 = -evalReal (MvPolynomial.pderiv i (restrictFace face F))
          (fun j => (x_s j).val) := fun i hi =>
      fermat_critical_of_min (hMinSeq s) (hFaceSeq s) hi
    have hev_step : ∀ u : FaceIdx face,
        evalTPoly t_s (fun i => (x_s i).val) (N_red u) =
          t_s ^ K * evalMonom (fun i => (x_s i).val) (toExp face u) * lam_s := by
      intro u
      have hiter_eval : ∀ n : ℕ,
          evalTPoly t_s (fun i => (x_s i).val) ((reduceStep face F)^[n]
            (MvPolynomial.monomial (toExp face u) 1 * pertTPoly face F)) =
          t_s ^ n * evalTPoly t_s (fun i => (x_s i).val)
            (MvPolynomial.monomial (toExp face u) 1 * pertTPoly face F) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Function.iterate_succ_apply',
              evalTPoly_reduceStep face F hcrit _ (hiter_props u n).1, ih, pow_succ', mul_assoc]
      change evalTPoly t_s (fun i => (x_s i).val) ((reduceStep face F)^[K]
        (MvPolynomial.monomial (toExp face u) 1 * pertTPoly face F)) = _
      rw [hiter_eval K]
      unfold evalTPoly
      rw [mv_eval₂_mul, MvPolynomial.eval₂_monomial]
      have hpert := evalTPoly_pertTPoly face F t_s x_s (hFaceSeq s)
      unfold evalTPoly at hpert
      rw [hpert]
      simp only [evalT, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_one, one_mul, Finsupp.prod]
      ring
    have hev_sum : ∀ u : FaceIdx face,
        evalTPoly t_s (fun i => (x_s i).val) (N_red u) =
          ∑ v : FaceIdx face, evalT t_s (A_mat u v) *
            evalMonom (fun i => (x_s i).val) (toExp face v) := by
      intro u
      conv_lhs => rw [hN_red_sum u]
      unfold evalTPoly
      rw [mv_eval₂_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [MvPolynomial.eval₂_monomial]
      simp only [Finsupp.prod]; rfl
    let vec : FaceIdx face → ℝ := fun v => evalMonom (fun i => (x_s i).val) (toExp face v)
    have hmulVec0 : Matrix.mulVec (M_poly.map (evalTZ t_s lam_s)) vec = 0 := by
      ext u
      simp only [Pi.zero_apply]
      change dotProduct ((M_poly.map (evalTZ t_s lam_s)) u) vec = 0
      unfold dotProduct
      have heval_entry : ∀ v : FaceIdx face,
          (M_poly.map (evalTZ t_s lam_s)) u v =
            (if u = v then t_s ^ K * lam_s else 0) - evalT t_s (A_mat u v) := by
        intro v
        dsimp [M_poly, charMat, evalTZ, A_mat]
        by_cases huv : u = v
        · simp_rw [ite_eq_left huv]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
          rw [map_pow (evalT t_s), evalT_X]
        · simp_rw [ite_eq_right huv]
          simp only [Polynomial.eval₂_neg, Polynomial.eval₂_C]
          ring
      simp_rw [heval_entry, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      have hdiag : (∑ v : FaceIdx face, (if u = v then t_s ^ K * lam_s * vec v else 0)) =
          t_s ^ K * vec u * lam_s := by
        rw [Finset.sum_eq_single u]
        · simp [mul_assoc, mul_comm, mul_left_comm]
        · intro v _ huv; rw [ite_eq_right huv.symm]
        · intro hnot; exact absurd (Finset.mem_univ u) hnot
      rw [hdiag, ← hev_sum u, hev_step u, sub_self]
    have hvec_nz : vec (fun _ => 0) ∈ nonZeroDivisors ℝ := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      simp [vec, evalMonom, toExp_zero_index]
    have hdetM : (M_poly.map (evalTZ t_s lam_s)).det = 0 :=
      Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmulVec0 hvec_nz
    have hmap : evalTZ t_s lam_s D = (M_poly.map (evalTZ t_s lam_s)).det := by
      dsimp [D]
      exact (evalTZ t_s lam_s).map_det M_poly
    rw [hmap, hdetM]
  -- Step 7: Divide by t_s^k and pass to limit (t_s, lam_s) → (0, 10 * minVal)
  let Q_real : ℝ × ℝ → ℝ := fun p =>
    ∑ j ∈ D.support, evalT p.1 (divT (D.coeff j) k) * p.2 ^ j
  have hQ_cont : Continuous Q_real := by
    refine continuous_sum _ _ fun j _ => ?_
    have h1 : Continuous (fun p : ℝ × ℝ => evalT p.1 (divT (D.coeff j) k)) := by
      have hev : (fun t : ℝ => evalT t (divT (D.coeff j) k)) =
          fun t => ∑ m ∈ (divT (D.coeff j) k).support,
            (((divT (D.coeff j) k).coeff m : ℤ) : ℝ) * t ^ m := by
        funext t
        unfold evalT
        conv_lhs => rw [(divT (D.coeff j) k).as_sum_support_C_mul_X_pow]
        rw [Polynomial.coe_eval₂RingHom, poly_eval₂_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
        rfl
      have hc1 : Continuous (fun t : ℝ => evalT t (divT (D.coeff j) k)) := by
        rw [hev]
        exact continuous_sum _ _ fun m _ => continuous_const.mul (continuous_id.pow m)
      exact hc1.comp continuous_fst
    exact h1.mul (continuous_snd.pow j)
  have hQ_zero : ∀ s : ℕ,
      Q_real ((1 : ℝ) / ((φ s : ℝ) + 1), pertG F ((1 : ℝ) / ((φ s : ℝ) + 1)) (fun i => (xSeq s i).val)) = 0 := by
    intro s
    let t_s : ℝ := (1 : ℝ) / ((φ s : ℝ) + 1)
    let lam_s : ℝ := pertG F t_s (fun i => (xSeq s i).val)
    have ht_pos : 0 < t_s := by positivity
    have hmul : t_s ^ k * Q_real (t_s, lam_s) = evalTZ t_s lam_s D := by
      dsimp [Q_real, evalTZ]
      rw [Finset.mul_sum]
      conv_rhs => rw [D.as_sum_support_C_mul_X_pow]
      rw [poly_eval₂_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rw [← mul_assoc, t_pow_mul_evalT_divT (D.coeff j) k (hk_le_all j hj) t_s]
    rw [hDet_zero s] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k ht_pos.ne')
  have ht_lim : Tendsto (fun s : ℕ => (1 : ℝ) / ((φ s : ℝ) + 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun s : ℕ => ((s : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have htop : Tendsto (fun s : ℕ => (s : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp htop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv ?_ ?_
    · intro s; positivity
    · intro s
      dsimp only
      have hle : (s : ℝ) + 1 ≤ (φ s : ℝ) + 1 := by
        have := hStrict.id_le s
        exact_mod_cast Nat.add_le_add_right this 1
      rw [one_div]
      exact inv_anti₀ (by positivity) hle
  have hlam_lim : Tendsto (fun s : ℕ =>
      pertG F ((1 : ℝ) / ((φ s : ℝ) + 1)) (fun i => (xSeq s i).val)) atTop (𝓝 (10 * minVal)) := by
    have htop : Tendsto (fun s : ℕ => 10 * minVal + 156 * ((1 : ℝ) / ((φ s : ℝ) + 1)))
        atTop (𝓝 (10 * minVal)) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul ht_lim) :
        Tendsto (fun s : ℕ => 10 * minVal + 156 * ((1 : ℝ) / ((φ s : ℝ) + 1)))
          atTop (𝓝 (10 * minVal + 156 * 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop ?_ ?_
    · intro s
      have hF : minVal ≤ evalReal F (fun i => (xSeq s i).val) := hx₀ (xSeq s)
      have ht : 0 ≤ (1 : ℝ) / ((φ s : ℝ) + 1) := by positivity
      have hs10 : 0 ≤ ∑ i : Fin 156, (xSeq s i).val ^ 10 :=
        Finset.sum_nonneg fun i _ => by
          rw [show (xSeq s i).val ^ 10 = ((xSeq s i).val ^ 5) ^ 2 by ring]
          exact sq_nonneg _
      have hmul : 0 ≤ (1 / ((φ s : ℝ) + 1)) * ∑ i : Fin 156, (xSeq s i).val ^ 10 :=
        mul_nonneg ht hs10
      dsimp [pertG]
      linarith
    · intro s
      have hmin_s := hMinSeq s x₀
      have hx0_sum : ∑ i : Fin 156, (x₀ i).val ^ 10 ≤ (156 : ℝ) := by
        calc
          ∑ i : Fin 156, (x₀ i).val ^ 10
              ≤ ∑ _i : Fin 156, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hlo : -1 ≤ (x₀ i).val := (x₀ i).property.1
                have hhi : (x₀ i).val ≤ 1 := (x₀ i).property.2
                have hnonneg : 0 ≤ (1 - (x₀ i).val) * (1 + (x₀ i).val) :=
                  mul_nonneg (sub_nonneg.mpr hhi) (by linarith)
                have hsq : (x₀ i).val ^ 2 ≤ 1 := by linarith
                have h10 : ((x₀ i).val ^ 2) ^ 5 ≤ 1 ^ 5 := pow_le_pow_left₀ (sq_nonneg _) hsq 5
                linarith [show (x₀ i).val ^ 10 = ((x₀ i).val ^ 2) ^ 5 by ring]
          _ = 156 := by simp
      have ht : 0 ≤ (1 : ℝ) / ((φ s : ℝ) + 1) := by positivity
      have hx0_eq : evalReal F (fun i => (x₀ i).val) = minVal := rfl
      refine le_trans hmin_s ?_
      dsimp [pertG]
      rw [hx0_eq]
      have hmul_le : (1 / ((φ s : ℝ) + 1)) * ∑ i : Fin 156, (x₀ i).val ^ 10 ≤
          (1 / ((φ s : ℝ) + 1)) * 156 :=
        mul_le_mul_of_nonneg_left hx0_sum ht
      linarith
  have hlim_zero : Q_real (0, 10 * minVal) = 0 := by
    have hcomp : Tendsto (fun s : ℕ =>
        Q_real ((1 : ℝ) / ((φ s : ℝ) + 1), pertG F ((1 : ℝ) / ((φ s : ℝ) + 1)) (fun i => (xSeq s i).val)))
        atTop (𝓝 (Q_real (0, 10 * minVal))) :=
      (hQ_cont.tendsto (0, 10 * minVal)).comp (ht_lim.prodMk_nhds hlam_lim)
    exact tendsto_nhds_unique hcomp (tendsto_const_nhds.congr fun s => (hQ_zero s).symm)
  have hQ0_aeval : Q_real (0, 10 * minVal) = Polynomial.aeval (10 * minVal) charPoly := by
    dsimp [Q_real, charPoly]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hev0 : evalT (0 : ℝ) (divT (D.coeff j) k) = (((D.coeff j).coeff k : ℤ) : ℝ) := by
      rw [evalT_zero, divT_coeff_zero]
    rw [hev0, Polynomial.aeval_monomial, eq_intCast]
  exact ⟨minVal, face, charPoly, hMinPos, ⟨hx₀, x₀, rfl⟩, card_faceIdx_le_q6N face,
    hcharPoly_ne, hcharPoly_l1, by rw [← hQ0_aeval, hlim_zero]⟩

/-- **Proved in Lean (`Q6-HEIGHT`)**: constructs `Q6AlgebraicHeightTerms F`
for any `F : Poly156` with `F.totalDegree ≤ 8`, `l1Norm F < 10^9`, and strict positivity
on `Cube156`. Discharges the §3 multivariable perturbation, interior Fermat critical
equations, degree-dropping reduction, determinant height bound, and `d(10μ) = 0`. -/
theorem q6AlgebraicHeightTerms_of_pos (F : Poly156) (hDeg : F.totalDegree ≤ 8)
    (hL1 : l1Norm F < 10 ^ 9) (hPos : ∀ x : Cube156, 0 < evalReal F (fun i => (x i).val)) :
    Nonempty (Q6AlgebraicHeightTerms F) := by
  obtain ⟨minVal, face, charPoly, hMinPos, hMinIsInf, hFaceCount, hNe, hBound, hRoot⟩ :=
    q6AlgebraicHeightTerms_gen F hDeg hL1 hPos 1258 (by decide)
  exact ⟨{
    hDeg := hDeg
    hL1 := hL1
    minVal := minVal
    hMinPos := hMinPos
    hMinIsInf := hMinIsInf
    faceMonomialCount := Fintype.card (FaceIdx face)
    hFaceCount := hFaceCount
    charPoly := charPoly
    hCharPolyNe := hNe
    hCharPolyBound := hBound
    hCharPolyRoot := hRoot
  }⟩

/-- Given strict positivity on the cube, construct the §3 height witness for
`q6ResidualPoly`, discharging
`Q6WitnessTerms.heightOf` via `q6ResidualPoly_totalDegree_le` and
`q6ResidualPoly_l1Norm_lt`. -/
def q6ResidualPoly_heightTerms
    (hPos : ∀ x : Cube156, 0 < evalReal q6ResidualPoly (fun i => (x i).val)) :
    Q6AlgebraicHeightTerms q6ResidualPoly :=
  Classical.choice
    (q6AlgebraicHeightTerms_of_pos q6ResidualPoly
      q6ResidualPoly_totalDegree_le q6ResidualPoly_l1Norm_lt hPos)

end
end MUB


