import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
open MvPolynomial

def Nzd {B : Type} [CommRing B] (J : Ideal B) (x : B) : Prop := ∀ b, x * b ∈ J → b ∈ J

def es {B : Type} [CommRing B] {n : ℕ} (x : Fin n → B) (k : ℕ) : B := ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ I, x i

theorem map_elementarySymm {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) {n : ℕ} (x : Fin n → B) (k : ℕ) : f (es x k) = es (fun i => f (x i)) k := by
  simp [es, map_sum, map_prod]

theorem elementarySymm_zero₂ {B : Type} [CommRing B] {n : ℕ} (x : Fin n → B) : es x 0 = 1 := by simp [es]

theorem elementarySymm_card_succ {B : Type} [CommRing B] {n : ℕ} (x : Fin n → B) : es x (n + 1) = 0 := by
  rw [es, Finset.powersetCard_eq_empty.2 (by simp), Finset.sum_empty]

theorem esymm_cons {B : Type} [CommRing B] (a : B) (s : Multiset B) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Function.comp_def, Multiset.sum_map_mul_left]

theorem elementarySymmetric_succ {B : Type} [CommRing B] {n : ℕ} (x : Fin (n + 1) → B) (k : ℕ) :
    es x (k + 1) = es (fun i : Fin n => x i.succ) (k + 1) + x 0 * es (fun i : Fin n => x i.succ) k := by
  simp only [es, ← Finset.esymm_map_val]
  rw [show ((Finset.univ : Finset (Fin (n + 1))).val.map x) = x 0 ::ₘ ((Finset.univ : Finset (Fin n)).val.map fun i => x i.succ) by
    simp [Fin.univ_succ, Multiset.map_map, Function.comp_def], esymm_cons]

variable {A : Type} [CommRing A]

def uu (n : ℕ) (s : ℕ → A) (k : ℕ) : MvPolynomial (Fin n) A := es MvPolynomial.X k - C (s k)

def ShiftedEsymmIdeal (n : ℕ) (s : ℕ → A) (k : ℕ) : Ideal (MvPolynomial (Fin n) A) := Ideal.span (uu n s '' Set.Icc 1 k)

theorem JJ_zero_eq_bot (n : ℕ) (s : ℕ → A) : ShiftedEsymmIdeal n s 0 = ⊥ := by simp [ShiftedEsymmIdeal]

theorem JJ_succ_eq_sup_span (n : ℕ) (s : ℕ → A) (k : ℕ) : ShiftedEsymmIdeal n s (k + 1) = ShiftedEsymmIdeal n s k ⊔ Ideal.span {uu n s (k + 1)} := by
  rw [ShiftedEsymmIdeal, ShiftedEsymmIdeal, ← Ideal.span_union, show Set.Icc 1 (k + 1) = Set.Icc 1 k ∪ {k + 1} by ext; simp; omega, Set.image_union, Set.image_singleton]

theorem map_shiftedEsymm {C' : Type} [CommRing C'] (f : A →+* C') (n : ℕ) (s : ℕ → A) (k : ℕ) :
    MvPolynomial.map f (uu n s k) = uu n (fun k => f (s k)) k := by
  simp [uu, map_elementarySymm]

theorem map_shiftedEsymmIdeal {C' : Type} [CommRing C'] (f : A →+* C') (n : ℕ) (s : ℕ → A) (k : ℕ) :
    (ShiftedEsymmIdeal n s k).map (MvPolynomial.map f) = ShiftedEsymmIdeal n (fun k => f (s k)) k := by
  simp only [ShiftedEsymmIdeal, Ideal.map_span, ← Set.image_comp, Function.comp_def, map_shiftedEsymm]

open Polynomial in
def tt' (s : ℕ → A) : ℕ → A[X]
  | 0 => 1
  | k + 1 => Polynomial.C (s (k + 1)) - Polynomial.X * tt' s k

theorem tt'_monic (s : ℕ → A) (k : ℕ) : ((-1) ^ k * tt' s k : Polynomial A).Monic ∧ (Nontrivial A → ((-1) ^ k * tt' s k).natDegree = k) := by
  induction k with
  | zero => simp [tt']
  | succ k ih =>
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact ⟨Subsingleton.elim (α := A) _ _, fun c => absurd hA (not_subsingleton A)⟩
    obtain ⟨m, d⟩ := ih
    have e : (-1) ^ (k + 1) * tt' s (k + 1) = Polynomial.X * ((-1) ^ k * tt' s k) + Polynomial.C ((-1) ^ (k + 1) * s (k + 1)) := by
      simp [tt', pow_succ]; ring
    have mx : (Polynomial.X * ((-1) ^ k * tt' s k)).Monic := Polynomial.monic_X.mul m
    have dx : (Polynomial.X * ((-1) ^ k * tt' s k)).natDegree = k + 1 := by
      rw [Polynomial.monic_X.natDegree_mul m, Polynomial.natDegree_X, d inferInstance]; ring
    rw [e]
    refine ⟨mx.add_of_left ?_, fun _ => ?_⟩
    · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      rw [Polynomial.degree_eq_natDegree mx.ne_zero, dx]; exact_mod_cast Nat.succ_pos k
    · rw [Polynomial.natDegree_add_C, dx]

theorem eq_zero_of_tt_mul_eq_zero (s : ℕ → A) (k : ℕ) (b : Polynomial A) (e : tt' s k * b = 0) : b = 0 := by
  refine (tt'_monic s k).1.mul_right_eq_zero_iff.1 ?_
  rw [mul_assoc, e, mul_zero]

theorem map_tt' {C' : Type} [CommRing C'] (f : A →+* C') (s : ℕ → A) : ∀ k, (tt' s k).map f = tt' (fun k => f (s k)) k
  | 0 => Polynomial.map_one f
  | k + 1 => by simp [tt', map_tt' f s k]

variable (A) in
def eq' (n : ℕ) : MvPolynomial (Fin (n + 1)) A ≃ₐ[A] MvPolynomial (Fin n) (Polynomial A) :=
  (renameEquiv A (finSuccEquiv' (0 : Fin (n + 1)))).trans (optionEquivRight A (Fin n))

theorem eq'_zero (n : ℕ) : eq' A n (X 0) = C Polynomial.X := by simp [eq']
theorem eq'_succ (n : ℕ) (i : Fin n) : eq' A n (X i.succ) = X i := by
  simp [eq', finSuccEquiv'_above (Fin.zero_le i.castSucc)]
theorem eq'_C (n : ℕ) (a : A) : eq' A n (C a) = C (Polynomial.C a) := by simp [eq']

theorem equiv_shiftedEsymm_succ_succ (n : ℕ) (s : ℕ → A) (k : ℕ) :
    eq' A n (uu (n + 1) s (k + 1)) = uu n (tt' s) (k + 1) + C Polynomial.X * uu n (tt' s) k := by
  have := map_elementarySymm (eq' A n).toRingEquiv.toRingHom (fun i => (X i : MvPolynomial (Fin (n + 1)) A)) (k + 1)
  change eq' A n _ = es (fun i => eq' A n (X i)) (k + 1) at this
  rw [uu, map_sub, this, elementarySymmetric_succ, eq'_C, eq'_zero]
  simp only [eq'_succ, uu, tt', map_sub, map_mul]
  ring

theorem shiftedEsymm_zero (n : ℕ) (s : ℕ → A) (h : s 0 = 1) : uu n s 0 = 0 := by simp [uu, elementarySymm_zero₂, h]

theorem shiftedEsymm_mem_shiftedEsymmIdeal (n : ℕ) (s : ℕ → A) (h : s 0 = 1) (k : ℕ) : uu n s k ∈ ShiftedEsymmIdeal n s k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [shiftedEsymm_zero n s h]; exact zero_mem _
  · exact Ideal.subset_span ⟨k, ⟨hk, le_rfl⟩, rfl⟩

theorem map_equiv_shiftedEsymmIdeal (n : ℕ) (s : ℕ → A) : ∀ k, (ShiftedEsymmIdeal (n + 1) s k).map (eq' A n).toRingEquiv.toRingHom = ShiftedEsymmIdeal n (tt' s) k
  | 0 => by simp [JJ_zero_eq_bot]
  | k + 1 => by
    rw [JJ_succ_eq_sup_span, Ideal.map_sup, map_equiv_shiftedEsymmIdeal n s k, Ideal.map_span, Set.image_singleton, JJ_succ_eq_sup_span]
    change _ ⊔ Ideal.span {eq' A n _} = _
    rw [equiv_shiftedEsymm_succ_succ]
    have m : C Polynomial.X * uu n (tt' s) k ∈ ShiftedEsymmIdeal n (tt' s) k := Ideal.mul_mem_left _ _ (shiftedEsymm_mem_shiftedEsymmIdeal _ _ rfl _)
    refine le_antisymm (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 ?_)) (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 ?_))
    · exact add_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) (Ideal.mem_sup_left m)
    · exact (Ideal.add_mem_iff_left _ (Ideal.mem_sup_left m)).1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

theorem mem_map_iff_mem (n : ℕ) (J : Ideal (MvPolynomial (Fin (n + 1)) A)) (b : MvPolynomial (Fin (n + 1)) A) :
    eq' A n b ∈ J.map (eq' A n).toRingEquiv.toRingHom ↔ b ∈ J := by
  refine ⟨fun m => ?_, fun m => Ideal.mem_map_of_mem (eq' A n).toRingEquiv.toRingHom m⟩
  obtain ⟨c, hc, e⟩ := (Ideal.mem_map_iff_of_surjective _ (eq' A n).surjective).1 m
  exact (eq' A n).injective e ▸ hc

theorem regular : ∀ (n : ℕ) (A : Type) [CommRing A] (s : ℕ → A),
    (∀ k < n, Nzd (ShiftedEsymmIdeal n s k) (uu n s (k + 1))) ∧ ∀ a : A, (∀ b, a * b = 0 → b = 0) → Nzd (ShiftedEsymmIdeal n s n) (C a) := by
  intro n
  induction n with
  | zero =>
    intro A _ s
    refine ⟨fun k hk => absurd hk (by omega), fun a ha b e => ?_⟩
    rw [JJ_zero_eq_bot, Ideal.mem_bot] at e ⊢
    ext m
    have := congrArg (fun p : MvPolynomial (Fin 0) A => p.coeff m) e
    simp only [CompatibilityTheory.MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    simpa using ha _ this
  | succ n ih =>
    intro A _ s
    refine ⟨fun k hk b e => ?_, fun a ha b e => ?_⟩
    · rw [← mem_map_iff_mem, map_equiv_shiftedEsymmIdeal] at e ⊢
      rw [map_mul, equiv_shiftedEsymm_succ_succ, add_mul] at e
      have e' := (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (shiftedEsymm_mem_shiftedEsymmIdeal n (tt' s) rfl k)))).1 e
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with lt | rfl
      · exact (ih _ (tt' s)).1 k lt _ e'
      · refine (ih _ (tt' s)).2 _ (eq_zero_of_tt_mul_eq_zero s (k + 1)) _ ?_
        rw [uu, elementarySymm_card_succ, zero_sub, neg_mul, Ideal.neg_mem_iff] at e'
        exact e'
    · rw [← mem_map_iff_mem, map_equiv_shiftedEsymmIdeal] at e ⊢
      rw [map_mul, eq'_C] at e
      generalize eq' A n b = b at e ⊢
      have top : ShiftedEsymmIdeal n (tt' s) (n + 1) = ShiftedEsymmIdeal n (tt' s) n ⊔ Ideal.span {C (tt' s (n + 1))} := by
        rw [JJ_succ_eq_sup_span, uu, elementarySymm_card_succ, zero_sub, Ideal.span_singleton_neg]
      rw [top, sup_comm, Ideal.mem_span_singleton_sup] at e ⊢
      obtain ⟨c, j, hj, e⟩ := e
      let f : Polynomial A →+* Polynomial (A ⧸ Ideal.span {a}) := Polynomial.mapRingHom (Ideal.Quotient.mk _)
      have sf : Function.Surjective f := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
      have cm : MvPolynomial.map f c ∈ (ShiftedEsymmIdeal n (tt' s) n).map (MvPolynomial.map f) := by
        rw [map_shiftedEsymmIdeal]
        refine (ih _ _).2 (f (tt' s (n + 1))) (fun b hb => ?_) _ ?_
        · rw [show f (tt' s (n + 1)) = tt' _ (n + 1) from map_tt' (Ideal.Quotient.mk _) s (n + 1)] at hb
          exact eq_zero_of_tt_mul_eq_zero _ _ b hb
        · have e2 := congrArg (MvPolynomial.map f) e
          rw [map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C,
            show f (Polynomial.C a) = 0 by simp [f], map_zero, zero_mul, add_eq_zero_iff_eq_neg] at e2
          rw [mul_comm, e2, Ideal.neg_mem_iff, ← map_shiftedEsymmIdeal]
          exact Ideal.mem_map_of_mem _ hj
      obtain ⟨j', hj', e'⟩ := (Ideal.mem_map_iff_of_surjective _ (MvPolynomial.map_surjective _ sf)).1 cm
      have km : c - j' ∈ RingHom.ker (MvPolynomial.map (σ := Fin n) f) := by rw [RingHom.mem_ker, map_sub, e', sub_self]
      rw [MvPolynomial.ker_map, Polynomial.ker_mapRingHom, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, Ideal.map_span,
        Set.image_singleton, Ideal.mem_span_singleton] at km
      obtain ⟨z, hz⟩ := km
      have m : b - z * C (tt' s (n + 1)) ∈ ShiftedEsymmIdeal n (tt' s) n := by
        refine (ih _ _).2 (Polynomial.C a) (fun b hb => ?_) _ ?_
        · ext i
          have := congrArg (fun q => CompatibilityTheory.Polynomial.coeff q i) hb
          simpa using ha _ (by simpa using this)
        · have : C (Polynomial.C a) * (b - z * C (tt' s (n + 1))) = j' * C (tt' s (n + 1)) + j := by linear_combination -e + C (tt' s (n + 1)) * hz
          rw [this]
          exact add_mem (Ideal.mul_mem_right _ _ hj') hj
      exact ⟨z, _, m, by ring⟩

end ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
