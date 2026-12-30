import Gln.ArtinConjecture.GaloisFields.Families.EulerFactors.NonzeroLimit
set_option autoImplicit false
open Finset Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic
set_option maxHeartbeats 800000

section rv
variable {R F : Type} [CommRing R] [IsDomain R] [Field F]
set_option linter.unusedSectionVars false

def IsRegularWithValue (x : R →+* F) (u v : R) (val : F) : Prop := ∃ s t : R, x s ≠ 0 ∧ s * u = t * v ∧ x t = val * x s

variable {x : R →+* F}

lemma IsRegularWithValue.refl (a : R) : IsRegularWithValue x a a 1 := ⟨1, 1, by simp, by ring, by simp⟩

lemma IsRegularWithValue.zero (v : R) : IsRegularWithValue x 0 v 0 := ⟨1, 0, by simp, by ring, by simp⟩

lemma IsRegularWithValue.ratioValue_add {u1 u2 v : R} {a b : F} (h1 : IsRegularWithValue x u1 v a) (h2 : IsRegularWithValue x u2 v b) : IsRegularWithValue x (u1 + u2) v (a + b) := by
  obtain ⟨s1, t1, hs1, e1, f1⟩ := h1
  obtain ⟨s2, t2, hs2, e2, f2⟩ := h2
  refine ⟨s1 * s2, t1 * s2 + t2 * s1, by rw [map_mul]; exact mul_ne_zero hs1 hs2, ?_, ?_⟩
  · linear_combination s2 * e1 + s1 * e2
  · simp only [map_mul, map_add, f1, f2]; ring

lemma IsRegularWithValue.mul {u1 v1 u2 v2 : R} {a b : F} (h1 : IsRegularWithValue x u1 v1 a) (h2 : IsRegularWithValue x u2 v2 b) : IsRegularWithValue x (u1 * u2) (v1 * v2) (a * b) := by
  obtain ⟨s1, t1, hs1, e1, f1⟩ := h1
  obtain ⟨s2, t2, hs2, e2, f2⟩ := h2
  refine ⟨s1 * s2, t1 * t2, by rw [map_mul]; exact mul_ne_zero hs1 hs2, ?_, ?_⟩
  · linear_combination (s2 * u2) * e1 + (t1 * v1) * e2
  · simp only [map_mul, f1, f2]; ring

lemma IsRegularWithValue.div {u1 v1 u2 v2 : R} {a b : F} (h1 : IsRegularWithValue x u1 v1 a) (h2 : IsRegularWithValue x u2 v2 b) (hb : b ≠ 0) :
    IsRegularWithValue x (u1 * v2) (v1 * u2) (a / b) := by
  obtain ⟨s1, t1, hs1, e1, f1⟩ := h1
  obtain ⟨s2, t2, hs2, e2, f2⟩ := h2
  refine ⟨s1 * t2, t1 * s2, ?_, ?_, ?_⟩
  · rw [map_mul, f2]; exact mul_ne_zero hs1 (mul_ne_zero hb hs2)
  · linear_combination (t2 * v2) * e1 - (t1 * v1) * e2
  · simp only [map_mul, f1, f2]; field_simp

lemma IsRegularWithValue.transfer {u v u' v' : R} {val : F} (h : IsRegularWithValue x u' v' val) (he : u * v' = u' * v) (hv' : v' ≠ 0) :
    IsRegularWithValue x u v val := by
  obtain ⟨s, t, hs, e, f⟩ := h
  refine ⟨s, t, hs, ?_, f⟩
  apply mul_left_cancel₀ hv'
  linear_combination s * he + v * e

lemma IsRegularWithValue.eval {u v : R} {val : F} (h : IsRegularWithValue x u v val) (hv : x v ≠ 0) : x u = val * x v := by
  obtain ⟨s, t, hs, e, f⟩ := h
  have := congrArg x e
  simp only [map_mul, f] at this
  apply mul_left_cancel₀ hs
  linear_combination this

lemma IsRegularWithValue.ne_zero {u v : R} {val : F} (h : IsRegularWithValue x u v val) (hv : v ≠ 0) (hval : val ≠ 0) : u ≠ 0 := by
  rintro rfl
  obtain ⟨s, t, hs, e, f⟩ := h
  have ht : t = 0 := by
    have : t * v = 0 := by rw [← e, mul_zero]
    exact (mul_eq_zero.mp this).resolve_right hv
  rw [ht, map_zero] at f
  exact mul_ne_zero hval hs f.symm

lemma IsRegularWithValue.ratioValue_sum {ι : Type} (S : Finset ι) (U : ι → R) (v : R) (val : ι → F) (h : ∀ i ∈ S, IsRegularWithValue x (U i) v (val i)) :
    IsRegularWithValue x (∑ i ∈ S, U i) v (∑ i ∈ S, val i) := by
  induction S using Finset.induction_on with
  | empty => simpa using IsRegularWithValue.zero (x := x) v
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).ratioValue_add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def sumFracNumerator {ι : Type} (S : Finset ι) (U V : ι → R) : R := ∑ i ∈ S, U i * ∏ j ∈ S.erase i, V j

lemma IsRegularWithValue.sum {ι : Type} (S : Finset ι) (U V : ι → R) (val : ι → F) (h : ∀ i ∈ S, IsRegularWithValue x (U i) (V i) (val i)) :
    IsRegularWithValue x (sumFracNumerator S U V) (∏ i ∈ S, V i) (∑ i ∈ S, val i) := by
  refine IsRegularWithValue.ratioValue_sum S _ _ _ fun i hi => ?_
  have := (h i hi).mul (IsRegularWithValue.refl (x := x) (∏ j ∈ S.erase i, V j))
  rw [mul_one, Finset.mul_prod_erase S V hi] at this
  exact this

lemma prod_ne {ι : Type} (S : Finset ι) (V : ι → R) (h : ∀ i ∈ S, V i ≠ 0) : ∏ i ∈ S, V i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr h

lemma IsRegularWithValue.common (S : Finset ℕ) (c : ℕ → R) (v : R) (E : ℕ → F) (h : ∀ k ∈ S, IsRegularWithValue x (c k) v (E k)) :
    ∃ s : R, x s ≠ 0 ∧ ∀ k ∈ S, ∃ t, s * c k = t * v ∧ x t = E k * x s := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | insert i S hi ih =>
    obtain ⟨s, hs, hS⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    obtain ⟨si, ti, hsi, ei, fi⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨s * si, by rw [map_mul]; exact mul_ne_zero hs hsi, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨ti * s, by linear_combination s * ei, by simp only [map_mul, fi]; ring⟩
    · obtain ⟨t, e, f⟩ := hS k hk
      exact ⟨t * si, by linear_combination si * e, by simp only [map_mul, f]; ring⟩

theorem assemble (M : ℕ) (Nm D : ℕ → R) (hD : ∀ k, D k ≠ 0) :
    ∃ (H : R[X]) (v : R), v ≠ 0 ∧ H.coeff 0 = v ∧ ∀ (x : R →+* F) (E : ℕ → F),
      (∀ k ∈ Finset.Icc 1 M, IsRegularWithValue x (Nm k) (D k) (E k)) →
      ∃ (H' : R[X]) (s : R), x s ≠ 0 ∧ C s * H = C v * H' ∧ ∀ i,
        (C (x s)⁻¹ * H'.map x).coeff i = if i = 0 then 1 else if i ∈ Finset.Icc 1 M then E i else 0 := by
  let S := Finset.Icc 1 M
  let v : R := ∏ k ∈ S, D k
  let c : ℕ → R := fun k => Nm k * ∏ j ∈ S.erase k, D j
  have hv : v ≠ 0 := prod_ne S D fun k _ => hD k
  have h0 : (0 : ℕ) ∉ S := by simp [S]
  refine ⟨C v + ∑ k ∈ S, monomial k (c k), v, hv, ?_, ?_⟩
  · simp only [coeff_add, coeff_C_zero, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_zero (fun k hk => by rw [if_neg]; rintro rfl; exact h0 hk), add_zero]
  intro x E hE
  have hc : ∀ k ∈ S, IsRegularWithValue x (c k) v (E k) := by
    intro k hk
    have := (hE k hk).mul (IsRegularWithValue.refl (x := x) (∏ j ∈ S.erase k, D j))
    rwa [mul_one, Finset.mul_prod_erase S D hk] at this
  obtain ⟨s, hs, ht⟩ := IsRegularWithValue.common S c v E hc
  choose! t htc htx using ht
  refine ⟨C s + ∑ k ∈ S, monomial k (t k), s, hs, ?_, ?_⟩
  · ext i
    simp only [coeff_C_mul, coeff_add, coeff_C, finsetSum_coeff, coeff_monomial, mul_add, Finset.mul_sum]
    by_cases hi : i ∈ S
    · have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
      rw [if_neg hi0, if_neg hi0, Finset.sum_eq_single i (fun k _ hk => by rw [if_neg hk, mul_zero])
        (fun h => absurd hi h), Finset.sum_eq_single i (fun k _ hk => by rw [if_neg hk, mul_zero])
        (fun h => absurd hi h), if_pos rfl, if_pos rfl, htc i hi]
      ring
    · rw [Finset.sum_eq_zero (fun k hk => by rw [if_neg (fun h : k = i => hi (h ▸ hk)), mul_zero]),
        Finset.sum_eq_zero (fun k hk => by rw [if_neg (fun h : k = i => hi (h ▸ hk)), mul_zero])]
      split_ifs <;> ring
  · intro i
    simp only [coeff_C_mul, coeff_map, coeff_add, coeff_C, finsetSum_coeff, coeff_monomial, map_add, map_sum]
    by_cases hi : i ∈ S
    · have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
      rw [if_neg hi0, map_zero, zero_add, Finset.sum_eq_single i (fun k _ hk => by rw [if_neg hk, map_zero])
        (fun h => absurd hi h), if_pos rfl, htx i hi, if_neg hi0, if_pos hi]
      field_simp
    · rw [Finset.sum_eq_zero (fun k hk => by rw [if_neg (fun h : k = i => hi (h ▸ hk)), map_zero]), add_zero]
      by_cases hi0 : i = 0
      · subst hi0; simp [hs]
      · rw [if_neg hi0, map_zero, mul_zero, if_neg hi0, if_neg hi]
end rv

lemma coeff_prod_one_sub {K : Type} [Field K] {ι : Type} (J : Finset ι) (β : ι → K) (i : ℕ) :
    (∏ j ∈ J, (1 - C (β j) * X)).coeff i = (-1) ^ i * ∑ T ∈ J.powersetCard i, ∏ j ∈ T, β j := by
  have h1 : ∏ j ∈ J, (1 - C (β j) * X) = ∏ j ∈ J, (C (-β j) * X + 1) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [C_neg]; ring
  rw [h1, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, finsetSum_coeff,
    coeff_C_mul_X_pow]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs with h1 h2 h2
  · subst h2; rw [Finset.prod_neg]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring
end ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic
