import Mathlib

open MvPolynomial

namespace MumfordTateTateForms.LU

variable {R : Type*} [CommRing R]

theorem X_pow_mul_X_pow_mul_C_eq_monomial (k l : ℕ) (r : R) :
    (X false ^ k * X true ^ l * C r : MvPolynomial Bool R) =
      monomial (Finsupp.single false k + Finsupp.single true l) r := by
  simp only [X_pow_eq_monomial, C_apply, monomial_mul, add_zero, one_mul]

theorem single_false_add_single_true (m : Bool →₀ ℕ) :
    Finsupp.single false (m false) + Finsupp.single true (m true) = m := by
  ext b; cases b <;> simp [Finsupp.single_apply]

theorem single_false_add_single_true_apply (k l : ℕ) : (Finsupp.single false k + Finsupp.single true l) false = k ∧
    (Finsupp.single false k + Finsupp.single true l) true = l := by
  simp [Finsupp.single_apply]

theorem coeff_aeval_X_false_mul_X_true_pow_mul_C (p : Polynomial ℤ) (l : ℕ) (r : R) (m : Bool →₀ ℕ) :
    (Polynomial.aeval (X false : MvPolynomial Bool R) p * (X true ^ l * C r)).coeff m =
      if m true = l then (p.coeff (m false) : R) * r else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul, MvPolynomial.coeff_add, hp, hq]
    split_ifs <;> simp [Polynomial.coeff_add, add_mul]
  | monomial k a =>
    have h1 : Polynomial.aeval (X false : MvPolynomial Bool R) (Polynomial.monomial k a) *
        (X true ^ l * C r) =
          monomial (Finsupp.single false k + Finsupp.single true l) ((a : R) * r) := by
      rw [← X_pow_mul_X_pow_mul_C_eq_monomial]
      simp only [Polynomial.aeval_monomial, algebraMap_int_eq, eq_intCast, map_mul, map_intCast]
      ring
    rw [h1, coeff_monomial, Polynomial.coeff_monomial]
    by_cases h2 : m true = l
    · by_cases h3 : k = m false
      · have e : Finsupp.single false k + Finsupp.single true l = m := by
          rw [h3, ← h2]; exact single_false_add_single_true m
        rw [if_pos e, if_pos h2, if_pos h3]
      · have e : ¬ (Finsupp.single false k + Finsupp.single true l = m) := fun h =>
          h3 (by rw [← h]; exact (single_false_add_single_true_apply k l).1.symm)
        rw [if_neg e, if_pos h2, if_neg h3, Int.cast_zero, zero_mul]
    · have e : ¬ (Finsupp.single false k + Finsupp.single true l = m) := fun h =>
        h2 (by rw [← h]; exact (single_false_add_single_true_apply k l).2)
      rw [if_neg e, if_neg h2]

noncomputable def MonomialBasisElement {δ : ℕ} {B : Type*} (ω : Module.Basis B ℤ R) (j : Fin δ × B) :
    MvPolynomial Bool R :=
  X true ^ (j.1 : ℕ) * C (ω j.2)

noncomputable def MonomialBasisCoordinate {B : Type*} (ω : Module.Basis B ℤ R) (k l : ℕ) (b : B)
    (p : MvPolynomial Bool R) : ℤ :=
  ω.repr (p.coeff (Finsupp.single false k + Finsupp.single true l)) b

theorem monomialBasisCoordinate_aeval_mul_element {δ : ℕ} {B : Type*} [DecidableEq B] (ω : Module.Basis B ℤ R) (k : ℕ) (l : Fin δ) (b : B)
    (p : Polynomial ℤ) (j : Fin δ × B) :
    MonomialBasisCoordinate ω k l b (Polynomial.aeval (X false : MvPolynomial Bool R) p * MonomialBasisElement ω j) =
      if j = (l, b) then p.coeff k else 0 := by
  unfold MonomialBasisCoordinate MonomialBasisElement
  rw [coeff_aeval_X_false_mul_X_true_pow_mul_C, (single_false_add_single_true_apply k (l : ℕ)).1, (single_false_add_single_true_apply k (l : ℕ)).2]
  obtain ⟨j1, j2⟩ := j
  by_cases h : (l : ℕ) = j1
  · have hl : j1 = l := Fin.ext h.symm
    subst hl
    rw [if_pos h, ← zsmul_eq_mul, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply]
    by_cases hb : j2 = b
    · subst hb; simp
    · rw [if_neg hb, if_neg (by simp [hb])]; simp
  · rw [if_neg h, map_zero, Finsupp.zero_apply,
      if_neg (fun e => h (by simp only [Prod.mk.injEq] at e; rw [e.1]))]

theorem monomialBasisCoordinate_sum_aeval_mul_element {δ : ℕ} {B ι : Type*} [DecidableEq B] [Fintype ι] (ω : Module.Basis B ℤ R) (k : ℕ)
    (l : Fin δ) (b : B) (a : ι → Polynomial ℤ) (u : ι → Fin δ × B) :
    MonomialBasisCoordinate ω k l b (∑ i, Polynomial.aeval (X false : MvPolynomial Bool R) (a i) * MonomialBasisElement ω (u i)) =
      ∑ i, if u i = (l, b) then (a i).coeff k else 0 := by
  unfold MonomialBasisCoordinate
  rw [coeff_sum, map_sum, Finsupp.finset_sum_apply]
  exact Finset.sum_congr rfl fun i _ => monomialBasisCoordinate_aeval_mul_element ω k l b (a i) (u i)

theorem coeff_basisCombination_eq_zero_of_le {δ : ℕ} {B ι : Type*} [Fintype ι] (ω : Module.Basis B ℤ R)
    (a : ι → Polynomial ℤ) (u : ι → Fin δ × B) (m : Bool →₀ ℕ) (hm : δ ≤ m true) :
    (∑ i, Polynomial.aeval (X false : MvPolynomial Bool R) (a i) * MonomialBasisElement ω (u i)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold MonomialBasisElement
  have := (u i).1.isLt
  rw [coeff_aeval_X_false_mul_X_true_pow_mul_C, if_neg (by omega)]

theorem degreeOf_map_basisCombination_lt {δ : ℕ} (hδ : 0 < δ) {B ι : Type*} [Fintype ι] {F : Type*} [CommRing F]
    (g : R →+* F) (ω : Module.Basis B ℤ R) (a : ι → Polynomial ℤ) (u : ι → Fin δ × B) :
    degreeOf true (map g (∑ i, Polynomial.aeval (X false : MvPolynomial Bool R) (a i) *
      MonomialBasisElement ω (u i))) < δ := by
  rw [degreeOf_lt_iff hδ]
  intro m hm
  by_contra h
  rw [mem_support_iff, coeff_map, coeff_basisCombination_eq_zero_of_le ω a u m (by omega), map_zero] at hm
  exact hm rfl

theorem not_dvd_of_degreeOf_true_lt {F : Type*} [Field F] (fK q : MvPolynomial Bool F) {δ : ℕ}
    (hf : δ ≤ degreeOf true fK) (hq0 : q ≠ 0) (hq : degreeOf true q < δ) : ¬ fK ∣ q := by
  rintro ⟨r, rfl⟩
  have hf0 : fK ≠ 0 := by rintro rfl; simp at hq0
  have hr0 : r ≠ 0 := by rintro rfl; simp at hq0
  rw [degreeOf_mul_eq (hp := hf0) (hq := hr0)] at hq
  omega

theorem le_degreeOf_map_of_degreeOf_sub_X_pow_lt {F : Type*} [CommRing F] [Nontrivial F] (g : R →+* F) (f : MvPolynomial Bool R)
    {δ : ℕ} (hd : (f - X true ^ δ).degreeOf true < δ) : δ ≤ degreeOf true (map g f) := by
  have h1 : (f - X true ^ δ).coeff (Finsupp.single true δ) = 0 := by
    by_contra h
    have := monomial_le_degreeOf true (mem_support_iff.mpr h)
    simp only [Finsupp.single_eq_same] at this
    omega
  have h2 : (map g f).coeff (Finsupp.single true δ) = 1 := by
    rw [coeff_map, ← sub_add_cancel f (X true ^ δ), MvPolynomial.coeff_add, h1, zero_add, X_pow_eq_monomial,
      coeff_monomial, if_pos rfl, map_one]
  have h4 : (map g f).coeff (Finsupp.single true δ) ≠ 0 := by rw [h2]; exact one_ne_zero
  have := monomial_le_degreeOf true (mem_support_iff.mpr h4)
  simpa using this

def IsCongruentToBasisCombination (δ : ℕ) {B : Type*} [Fintype B] (ω : Module.Basis B ℤ R)
    (f p : MvPolynomial Bool R) : Prop :=
  ∃ a : Fin δ × B → Polynomial ℤ,
    p - ∑ j, Polynomial.aeval (X false : MvPolynomial Bool R) (a j) * MonomialBasisElement ω j ∈ Ideal.span {f}

section good

variable {δ : ℕ} {B : Type*} [Fintype B] (ω : Module.Basis B ℤ R) (f : MvPolynomial Bool R)

theorem isCongruentToBasisCombination_zero : IsCongruentToBasisCombination δ ω f 0 := ⟨0, by simp⟩

theorem isCongruentToBasisCombination_add {p q : MvPolynomial Bool R} (hp : IsCongruentToBasisCombination δ ω f p)
    (hq : IsCongruentToBasisCombination δ ω f q) : IsCongruentToBasisCombination δ ω f (p + q) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨a + b, ?_⟩
  have e : p + q - ∑ j, Polynomial.aeval (X false : MvPolynomial Bool R) ((a + b) j) * MonomialBasisElement ω j =
      (p - ∑ j, Polynomial.aeval (X false : MvPolynomial Bool R) (a j) * MonomialBasisElement ω j) +
      (q - ∑ j, Polynomial.aeval (X false : MvPolynomial Bool R) (b j) * MonomialBasisElement ω j) := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
  rw [e]; exact Ideal.add_mem _ ha hb

theorem isCongruentToBasisCombination_neg {p : MvPolynomial Bool R} (hp : IsCongruentToBasisCombination δ ω f p) :
    IsCongruentToBasisCombination δ ω f (-p) := by
  obtain ⟨a, ha⟩ := hp
  refine ⟨-a, ?_⟩
  have e : -p - ∑ j, Polynomial.aeval (X false : MvPolynomial Bool R) ((-a) j) * MonomialBasisElement ω j =
      -(p - ∑ j, Polynomial.aeval (X false : MvPolynomial Bool R) (a j) * MonomialBasisElement ω j) := by
    simp only [Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]; ring
  rw [e]; exact neg_mem ha

theorem isCongruentToBasisCombination_of_sub_mem_span {p q : MvPolynomial Bool R} (hq : IsCongruentToBasisCombination δ ω f q)
    (h : p - q ∈ Ideal.span {f}) : IsCongruentToBasisCombination δ ω f p := by
  obtain ⟨a, ha⟩ := hq
  refine ⟨a, ?_⟩
  have e : p - ∑ j, Polynomial.aeval (X false : MvPolynomial Bool R) (a j) * MonomialBasisElement ω j =
      (p - q) + (q - ∑ j, Polynomial.aeval (X false : MvPolynomial Bool R) (a j) * MonomialBasisElement ω j) := by
    ring
  rw [e]; exact Ideal.add_mem _ h ha

theorem isCongruentToBasisCombination_sum {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial Bool R)
    (h : ∀ i ∈ s, IsCongruentToBasisCombination δ ω f (g i)) : IsCongruentToBasisCombination δ ω f (∑ i ∈ s, g i) :=
  Finset.sum_induction g (IsCongruentToBasisCombination δ ω f) (fun _ _ => isCongruentToBasisCombination_add ω f) (isCongruentToBasisCombination_zero ω f) h

theorem isCongruentToBasisCombination_aeval_mul_element (q : Polynomial ℤ) (j : Fin δ × B) :
    IsCongruentToBasisCombination δ ω f (Polynomial.aeval (X false : MvPolynomial Bool R) q * MonomialBasisElement ω j) := by
  classical
  refine ⟨Pi.single j q, ?_⟩
  have e : ∑ j', Polynomial.aeval (X false : MvPolynomial Bool R) ((Pi.single j q : Fin δ × B → Polynomial ℤ) j') * MonomialBasisElement ω j' =
      Polynomial.aeval (X false : MvPolynomial Bool R) q * MonomialBasisElement ω j := by
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [e, sub_self]; exact Submodule.zero_mem _

theorem isCongruentToBasisCombination_monomial_of_lt (s : Bool →₀ ℕ) (r : R) (hs : s true < δ) :
    IsCongruentToBasisCombination δ ω f (monomial s r) := by
  classical
  have hr : ∑ b, ((ω.repr r b : ℤ) : R) * ω b = r := by
    simpa only [zsmul_eq_mul] using ω.sum_repr r
  have e00 : (X false ^ (s false) * X true ^ (s true) * C r : MvPolynomial Bool R) = monomial s r := by
    rw [X_pow_mul_X_pow_mul_C_eq_monomial, single_false_add_single_true]
  have e : monomial s r = ∑ b, Polynomial.aeval (X false : MvPolynomial Bool R)
      (Polynomial.C (ω.repr r b) * Polynomial.X ^ (s false)) * MonomialBasisElement ω ((⟨s true, hs⟩ : Fin δ), b) := by
    rw [← e00]
    conv_lhs => rw [← hr]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [MonomialBasisElement, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, algebraMap_int_eq,
      eq_intCast, map_intCast]
    ring
  rw [e]
  exact isCongruentToBasisCombination_sum ω f _ _ fun b _ => isCongruentToBasisCombination_aeval_mul_element ω f _ _

theorem isCongruentToBasisCombination_of_degreeOf_sub_lt [Nontrivial R] (hδ : 0 < δ) (hd : (f - X true ^ δ).degreeOf true < δ)
    (p : MvPolynomial Bool R) : IsCongruentToBasisCombination δ ω f p := by
  suffices H : ∀ N (p : MvPolynomial Bool R), degreeOf true p ≤ N → IsCongruentToBasisCombination δ ω f p from
    H _ p le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p hp
    rw [← support_sum_monomial_coeff p]
    refine isCongruentToBasisCombination_sum ω f _ _ fun s hs => ?_
    have hsN : s true ≤ N := (monomial_le_degreeOf true hs).trans hp
    by_cases hlow : s true < δ
    · exact isCongruentToBasisCombination_monomial_of_lt ω f s _ hlow
    · push_neg at hlow
      obtain ⟨q, hq⟩ : ∃ q : MvPolynomial Bool R,
          q = X false ^ (s false) * X true ^ (s true - δ) * C (p.coeff s) := ⟨_, rfl⟩
      have e00 : (X false ^ (s false) * X true ^ (s true) * C (p.coeff s) : MvPolynomial Bool R) =
          monomial s (p.coeff s) := by
        rw [X_pow_mul_X_pow_mul_C_eq_monomial, single_false_add_single_true]
      have hpow : (X true ^ (s true) : MvPolynomial Bool R) = X true ^ (s true - δ) * X true ^ δ := by
        rw [← pow_add, Nat.sub_add_cancel hlow]
      have e0 : monomial s (p.coeff s) = q * X true ^ δ := by
        rw [← e00, hpow, hq]; ring
      have hqdeg : degreeOf true q ≤ s true - δ := by
        rw [hq]
        refine (degreeOf_mul_le _ _ _).trans ?_
        rw [degreeOf_C, add_zero]
        refine (degreeOf_mul_le _ _ _).trans ?_
        rw [degreeOf_X_pow_of_ne _ (by decide : true ≠ false), zero_add]
        refine (degreeOf_pow_le _ _ _).trans ?_
        rw [degreeOf_X, if_pos rfl, mul_one]
      refine isCongruentToBasisCombination_of_sub_mem_span ω f (isCongruentToBasisCombination_neg ω f (ih (s true - 1) (by omega) (q * (f - X true ^ δ)) ?_)) ?_
      · calc degreeOf true (q * (f - X true ^ δ)) ≤ degreeOf true q + degreeOf true (f - X true ^ δ) :=
              degreeOf_mul_le _ _ _
          _ ≤ s true - 1 := by omega
      · rw [e0, show q * X true ^ δ - -(q * (f - X true ^ δ)) = q * f by ring]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)

end good

end MumfordTateTateForms.LU
