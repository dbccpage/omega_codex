import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.RationalFunctionsOnLine

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial Classical

theorem sep_zero {k : Type} [Field k] [Infinite k] {D : ℕ} (v : Fin D → k)
    (h : ∀ a : k, ∑ i, v i * a ^ (i : ℕ) = 0) : v = 0 := by
  have : ∑ i : Fin D, Polynomial.monomial (i : ℕ) (v i) = 0 :=
    Polynomial.funext fun a => by simpa [Polynomial.eval_finsetSum] using h a
  funext i
  have := congrArg (Polynomial.coeff · i) this
  simpa [Polynomial.coeff_monomial, Fin.val_inj] using this

theorem sep_zero' {k : Type} [Field k] [Infinite k] {D d : ℕ} (u : Fin D → MvPolynomial (Fin d) k)
    (h : ∀ a : k, ∑ i, u i * C a ^ (i : ℕ) = 0) : u = 0 := by
  funext i
  refine MvPolynomial.funext fun y => ?_
  have := sep_zero (fun i => eval y (u i)) fun a => by simpa using congrArg (eval y) (h a)
  simpa using congrFun this i

theorem sep_of_sml : SmallSetProperties → SeparatelyRationalIsRational := by
  intro hS k _ _ _ _ d
  induction d with
  | zero =>
    intro c _
    refine ⟨C (c 0), 1, one_ne_zero, ?_⟩
    show _ = ∅
    ext y
    simp [Subsingleton.elim y 0]
  | succ d ih =>
    intro c hc
    obtain ⟨h1, h2, h3, h4, -⟩ := hS k d
    have hU : ∀ N N' : Set (Fin d → k), IsSmallSet d N → IsSmallSet d N' → IsSmallSet d (N ∪ N') := fun N N' a b => by
      rw [Set.union_eq_iUnion]
      exact h3 _ _ fun i => by cases i <;> assumption
    choose f g hg hfg using fun a : k => ih (fun y => c (Fin.cons a y)) fun i y => by
      simpa only [Fin.cons_update] using hc i.succ (Fin.cons a y)
    have hl : ∀ y : Fin d → k, ∃ (D : ℕ) (f g : Fin D → k), g ≠ 0 ∧
        ∀ a, c (Fin.cons a y) * ∑ i, g i * a ^ (i : ℕ) = ∑ i, f i * a ^ (i : ℕ) := fun y =>
      exists_rational_expression_on_whole_line (fun a => c (Fin.cons a y)) (by
        simpa only [Fin.update_cons_zero] using hc 0 (Fin.cons 0 y))
    obtain ⟨D, hD⟩ : ∃ D : ℕ, ¬ IsSmallSet d {y : Fin d → k | ∃ (f g : Fin D → k), g ≠ 0 ∧
        ∀ a, c (Fin.cons a y) * ∑ i, g i * a ^ (i : ℕ) = ∑ i, f i * a ^ (i : ℕ)} := by
      by_contra H
      push Not at H
      exact h1 (h2 _ _ (fun y _ => Set.mem_iUnion.2 (hl y)) (h3 _ _ H))
    let w : k → Fin D ⊕ Fin D → MvPolynomial (Fin d) k := fun a =>
      Sum.elim (fun i => f a * C a ^ (i : ℕ)) fun i => - (g a * C a ^ (i : ℕ))
    rcases orthogonal_vector_or_spans_up_to_multiple w with ⟨u, hu, hw⟩ | H
    · have hw' : ∀ a, f a * ∑ i, u (.inl i) * C a ^ (i : ℕ) = g a * ∑ i, u (.inr i) * C a ^ (i : ℕ) := by
        intro a
        rw [← sub_eq_zero, ← hw a, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum,
          sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp only [w, Sum.elim_inl, Sum.elim_inr] <;> ring
      let L : (Fin D → MvPolynomial (Fin d) k) → MvPolynomial (Fin (d + 1)) k := fun v =>
        ∑ i, rename Fin.succ (v i) * X 0 ^ (i : ℕ)
      have hL : ∀ v a y, eval (Fin.cons a y : Fin (d + 1) → k) (L v)
          = eval y (∑ i, v i * C a ^ (i : ℕ)) := fun v a y => by
        simp [L, eval_rename, Function.comp_def]
      refine ⟨L fun i => u (.inr i), L fun i => u (.inl i), fun e => hu ?_, ?_⟩
      · have e1 : ∀ a : k, ∑ i, u (.inl i) * C a ^ (i : ℕ) = 0 := fun a =>
          MvPolynomial.funext fun y => by rw [← hL, e, map_zero, map_zero]
        have e2 : ∀ a : k, ∑ i, u (.inr i) * C a ^ (i : ℕ) = 0 := fun a => by
          have := hw' a
          rw [e1, mul_zero] at this
          exact (mul_eq_zero.1 this.symm).resolve_left (hg a)
        funext j
        rcases j with i | i
        · exact congrFun (sep_zero' _ e1) i
        · exact congrFun (sep_zero' _ e2) i
      · show Set.Countable _
        convert Set.countable_empty
        refine Set.eq_empty_of_forall_notMem fun a ha => ha ?_
        refine h2 _ _ (fun y hy => ?_) (hU _ _ (hfg a) (h4 _ (hg a)))
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
        refine hy ?_
        rw [hL, hL]
        have := congrArg (eval y) (hw' a)
        rw [map_mul, map_mul, ← hn.1] at this
        exact mul_left_cancel₀ hn.2 (by linear_combination this)
    · exfalso
      choose δ S r hδ hr using H
      refine hD (h2 _ _ (fun y hy => ?_) (h3 _ _ fun i => hU _ _ (h4 _ (hδ i))
        (h3 (S i) _ fun a => hfg a)))
      obtain ⟨F, G, hG, hy⟩ := hy
      by_contra hn
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_not] at hn
      refine hG (funext fun i => ?_)
      have h0 : ∀ a ∈ S (.inl i), ∑ j, eval y (w a j) * Sum.elim G F j = 0 := fun a ha => by
        have e := (hn (.inl i)).2 ⟨a, ha⟩
        have e' := hy a
        rw [Fintype.sum_sum_type]
        simp only [w, Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, eval_C, map_neg]
        have : eval y (f a) * ∑ i, G i * a ^ (i : ℕ) + - (eval y (g a) * ∑ i, F i * a ^ (i : ℕ)) = 0 := by
          rw [← e, ← e']; ring
        rw [← this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring
      have h5 : ∑ j, eval y (if j = .inl i then δ (.inl i) else 0) * Sum.elim G F j = 0 := by
        have hr' : ∀ j : Fin D ⊕ Fin D, (if j = .inl i then δ (.inl i) else 0)
            = ∑ a ∈ S (.inl i), r (.inl i) a * w a j := fun j => by convert hr (.inl i) j
        simp only [hr', map_sum, map_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a ha => ?_
        simp only [mul_assoc]
        rw [← Finset.mul_sum, h0 a ha, mul_zero]
      rw [Finset.sum_eq_single (.inl i) (fun j _ hj => by simp [hj]) (by simp), if_pos rfl] at h5
      exact (mul_eq_zero.1 h5).resolve_left (hn (.inl i)).1

end ProPGrothendieck.SurfaceActionLimitTower.M
