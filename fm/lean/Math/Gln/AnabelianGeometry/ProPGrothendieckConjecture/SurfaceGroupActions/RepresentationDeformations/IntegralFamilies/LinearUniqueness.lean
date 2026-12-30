import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {V σ : Type} [Group V] [TopologicalSpace V]
omit [TopologicalSpace V] in
theorem isLinearMap_iteratedDifference (l : List V) : IsLinearMap ℂ_[p] (IteratedDifference₂ l : (V → ℂ_[p]) → _) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons a l h => exact ⟨fun _ _ => funext fun y => by simp only [IteratedDifference₂, h.1, Pi.add_apply]; ring, fun _ _ => funext fun y => by simp [IteratedDifference₂, h.2, mul_sub]⟩
omit [TopologicalSpace V] in
theorem iteratedDifference_left_and_right_difference (l : List V) (x y) (f : V → ℂ_[p]) : IteratedDifference₂ (l ++ [x]) f = IteratedDifference₂ l (fun v => f (x * v) - f v) ∧ IteratedDifference₂ l (fun v => f (v * y) - f v) = fun v => IteratedDifference₂ l f (v * y) - IteratedDifference₂ l f v := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l h => exact ⟨funext fun v => by simp only [List.cons_append, IteratedDifference₂, h], funext fun v => by simp only [IteratedDifference₂, h, mul_assoc]; ring⟩
omit [TopologicalSpace V] in
theorem dl_cocycle_eq_coeff_add_prod_mul (ch : V →* PS p σ) (h : ∀ v, ch v 0 = 1) {c k : V → PS p σ} (e : ∀ x y, c (x * y) = k x + ch x * c y) (o : ∀ v, k v 0 = 0) (l : List V) :
    l.length ≤ (l.map (ch · - 1)).prod.order ∧ ∃ A : PS p σ, l.length ≤ A.order ∧ (k = 0 → A = 0) ∧ ∀ I y, IteratedDifference₂ l (c · I) y = coeff I (A + (l.map (ch · - 1)).prod * c y) := by
  induction l with
  | nil => exact ⟨by simp, 0, by simp, fun _ => rfl, fun I y => by simp; rfl⟩
  | cons a l i =>
    obtain ⟨u, A, -, -, w⟩ := i
    have t : ∀ B : PS p σ, constantCoeff B = 0 → ((a :: l).length : ℕ∞) ≤ (B * (l.map (ch · - 1)).prod).order := fun B b => le_trans (by
      rw [List.length_cons, Nat.cast_succ, add_comm]; exact add_le_add (one_le_order_iff_constCoeff_eq_zero.2 b) u) le_order_mul
    refine ⟨t _ (by rw [map_sub, map_one]; exact sub_eq_zero.2 (h a)), _, t _ (o a), fun z => by simp [z], fun I y => ?_⟩
    simp only [IteratedDifference₂, w, e, ← map_sub, List.map_cons, List.prod_cons]
    congr 1; ring
theorem iteratedDifference_perm_of_isPolynomialInHoms {f : V → ℂ_[p]} (h : IsPolynomialInHoms f) {l l' : List V} (e : l.Perm l') : IteratedDifference₂ l f = IteratedDifference₂ l' f := by
  have k : ∀ (l : List V) x a b y, IteratedDifference₂ l f (x * (a * (b * y))) = IteratedDifference₂ l f (x * (b * (a * y))) := fun l => by
    induction l with
    | nil =>
      intro x a b y
      show f _ = f _
      induction h using Algebra.adjoin_induction with
      | mem φ m => simp only [m.2]; ring
      | algebraMap => rfl
      | add _ _ _ _ u v => exact congrArg₂ (· + ·) u v
      | mul _ _ _ _ u v => exact congrArg₂ (· * ·) u v
    | cons c l i => intro x a b y; simp only [IteratedDifference₂, ← mul_assoc c x, i _ a]
  induction e with
  | nil => rfl
  | cons _ _ i => simp only [IteratedDifference₂, i]
  | swap a b l => exact funext fun y => by have := k l 1 a b y; simp only [IteratedDifference₂, one_mul] at *; rw [this]; ring
  | trans _ _ u v => exact u.trans v
theorem prod_map_X_eq_monomial_toFinsupp (w : List σ) [DecidableEq σ] : (w.map X).prod = monomial (Multiset.toFinsupp (w : Multiset σ)) (1 : ℂ_[p]) := by
  induction w with
  | nil => simp
  | cons a w i => rw [List.map_cons, List.prod_cons, i, X_def, monomial_mul_monomial, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, one_mul]
theorem coeff_mul_fx_eq_zero {A : PS p (Fin g ⊕ Fin g)} {I : Fin g ⊕ Fin g →₀ ℕ} (h : ∀ J : Fin g ⊕ Fin g →₀ ℕ, J.degree + 1 = I.degree → coeff J A = 0) (j) : coeff I (A * fx p j) = 0 := by
  have k : ∀ j, coeff I (A * X j) = 0 := fun j => by
    rw [X_def, coeff_mul_monomial]
    split_ifs with e
    · rw [h _ (by simpa using congrArg Finsupp.degree (tsub_add_cancel_of_le e)), zero_mul]
    · rfl
  rcases j with j | j <;> simp [fx, k]
theorem exists_eq_mul_fx_of_koszul_relation (g2 : 2 ≤ g) (m : ℕ) (ξ : Fin g ⊕ Fin g → PS p (Fin g ⊕ Fin g)) (h : ∀ i j (I : Fin g ⊕ Fin g →₀ ℕ), I.degree ≤ m → coeff I (ξ i * fx p j - ξ j * fx p i) = 0) :
    ∃ u, ∀ i (I : Fin g ⊕ Fin g →₀ ℕ), I.degree < m → ξ i I = (u * fx p i) I := by
  have := NoZeroDivisors.to_isCancelMulZero (PS p (Fin g ⊕ Fin g))
  obtain ⟨η, e⟩ : ∃ η : _ → PS p (Fin g ⊕ Fin g), ∀ i I, coeff I (η i) = if I.degree < m then coeff I (ξ i) else 0 := ⟨fun i I => _, fun _ _ => rfl⟩
  have k : ∀ i j, η i * fx p j = η j * fx p i := fun i j => MvPowerSeries.ext fun I => by
    by_cases n : I.degree ≤ m
    · have t := fun i j => coeff_mul_fx_eq_zero (A := η i - ξ i) (I := I) (fun J o => by rw [map_sub, e, if_pos (by omega), sub_self]) j
      simp only [sub_mul, map_sub] at t h
      linear_combination t i j - t j i + h i j I n
    · rw [coeff_mul_fx_eq_zero fun J o => by rw [e, if_neg (by omega)], coeff_mul_fx_eq_zero fun J o => by rw [e, if_neg (by omega)]]
  obtain ⟨o, n, -⟩ := mk_four g2 (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩)
  obtain ⟨u, w⟩ := ((mk_fp o).2.2 _ _ (Dvd.intro_left _ (k _ o))).resolve_right (mk_fn n.symm)
  exact ⟨u, fun i I d => ((e i I).trans (if_pos d)).symm.trans (congrArg (coeff I) (show η i = u * fx p i from mul_right_cancel₀ (mk_fp o).1 (by rw [k, w]; ring)))⟩
theorem const_of_invariant_under_generators [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {a b : Fin g → V} (hP : ProP p V) (sf : IsProPSurfaceGroup p a b) {f : V → ℂ_[p]} (c : Continuous f) :
    ((∀ i y, f (Sum.elim a b i * y) = f y) → ∀ x, f x = f 1) ∧ ((∀ i y, f (y * Sum.elim a b i) = f y) → ∀ x, f x = f 1) :=
  ⟨fun h x => mul_one x ▸ mk_ind hP sf ⟨⟨{x | ∀ y, f (x * y) = f y}, fun u v y => by rw [mul_assoc, u, v]⟩, by simp⟩ (by
    show IsClosed {x | ∀ y, f (x * y) = f y}; rw [Set.ofPred_forall]; exact isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const) h x 1,
  fun h x => one_mul x ▸ mk_ind hP sf ⟨⟨{x | ∀ y, f (y * x) = f y}, fun u v y => by rw [← mul_assoc, v, u]⟩, by simp⟩ (by
    show IsClosed {x | ∀ y, f (y * x) = f y}; rw [Set.ofPred_forall]; exact isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const) h x 1⟩
theorem eq_zero_of_generator_differences_eq_zero [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {a b : Fin g → V} (hP : ProP p V) (sf : IsProPSurfaceGroup p a b) (m : ℕ) {f : V → ℂ_[p]} (h : IsPolynomialOfDegreeLt m f)
    (e : ∀ w : List _, w.length < m → IteratedDifference₂ (w.map (Sum.elim a b)) f 1 = 0) : f = 0 := by
  induction m generalizing f with
  | zero => exact h.2 [] rfl
  | succ m i => exact funext fun x => ((const_of_invariant_under_generators hP sf h.1).1 (fun k y => sub_eq_zero.1 (congrFun (i (f := fun v => f (Sum.elim a b k * v) - f v)
      ⟨(h.1.comp (continuous_const_mul _)).sub h.1, fun l o => (iteratedDifference_left_and_right_difference l _ 1 f).1.symm.trans (h.2 _ (by simp [o]))⟩ fun w o => by
        simpa [(iteratedDifference_left_and_right_difference _ _ 1 f).1] using e (w ++ [k]) (by simpa using o)) y)) x).trans (e [] m.succ_pos)
theorem linearUniqueness_main : JetsSpannedByCoefficients := by
  classical
  intro p _ V _ _ _ _ _ _ g a b hP sf ch c m ⟨u1, u2, u3⟩
  have h1 : ∀ s : PS p _, ∃ l : V →₀ ℂ_[p], ∀ I : Fin g ⊕ Fin g →₀ ℕ, I.degree ≤ m → Finsupp.linearCombination ℂ_[p] ch l I = s I := fun s => by
    obtain ⟨l, e⟩ := (Finsupp.range_linearCombination ℂ_[p] (v := ch)).ge (show ∑ I ∈ (Finsupp.finite_of_degree_le m).toFinset, s I • (I.toMultiset.toList.map X).prod ∈ _ by
      rw [← MonoidHom.coe_mrange, ← Submonoid.closure_eq (MonoidHom.mrange ch), ← Algebra.adjoin_eq_span]
      refine Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ (Subalgebra.list_prod_mem _ fun x o => ?_)
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 o
      simpa using Subalgebra.sub_mem _ (Algebra.subset_adjoin (R := ℂ_[p]) (show 1 + X i ∈ Set.range ch from ⟨_, u1 i⟩)) (one_mem _))
    refine ⟨l, fun I d => ?_⟩
    refine (congrArg (coeff I) e).trans ?_
    simp only [prod_map_X_eq_monomial_toFinsupp, map_sum, map_smul, coeff_monomial, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp, smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact (Finset.sum_ite_eq _ _ _).trans (if_pos (by simpa using d))
  have d1 := dl_cocycle_eq_coeff_add_prod_mul ch (fun v => ((u2 0).2 v).2) (c := ch) (k := 0) (by simp) fun _ => rfl
  have h2 : ∀ I : Fin g ⊕ Fin g →₀ ℕ, I.degree < m → IsPolynomialOfDegreeLt m (ch · I) ∧ ∀ i j, IsPolynomialOfDegreeLt m (c i j · I) := fun I d => by
    have t : ∀ {A P : PS p _} (B), m ≤ A.order → m ≤ P.order → coeff I (A + P * B) = 0 := fun B x y => by
      rw [map_add, coeff_of_lt_order (lt_of_lt_of_le (by simpa using d) x), coeff_of_lt_order (lt_of_lt_of_le (by simpa using d) (y.trans (le_self_add.trans le_order_mul))), add_zero]
    exact ⟨⟨(u2 I).1, fun l e => let ⟨x, _, y, _, z⟩ := d1 l; funext fun v => (z I v).trans (t _ (e ▸ y) (e ▸ x))⟩, fun i j => ⟨((u3 i j).2.1 I).1, fun l e =>
      let ⟨x, _, y, _, z⟩ := dl_cocycle_eq_coeff_add_prod_mul ch (fun v => ((u2 0).2 v).2) (u3 i j).1 (fun v => (((u3 i j).2.1 0).2 v).2) l; funext fun v => (z I v).trans (t _ (e ▸ y) (e ▸ x))⟩⟩
  have h3 : ∀ f, IsPolynomialOfDegreeLt m f → IsPolynomialInHoms f → ∃ x : _ → ℂ_[p], f = ∑ I ∈ (Finsupp.finite_of_degree_lt m).toFinset, x I • (ch · I) := fun f u v => by
    have t : ∀ l (x : _ → ℂ_[p]), IteratedDifference₂ l (f - ∑ I ∈ (Finsupp.finite_of_degree_lt m).toFinset, x I • (ch · I)) = IteratedDifference₂ l f - ∑ I ∈ (Finsupp.finite_of_degree_lt m).toFinset, (x I : ℂ_[p]) • IteratedDifference₂ l (ch · I) :=
      fun l x => by simpa only [map_sum, map_smul, IsLinearMap.mk'_apply] using map_sub ((isLinearMap_iteratedDifference l).mk' _) f (∑ I ∈ (Finsupp.finite_of_degree_lt m).toFinset, x I • (ch · I))
    refine ⟨fun I => IteratedDifference₂ (I.toMultiset.toList.map (Sum.elim a b)) f 1, sub_eq_zero.1 (eq_zero_of_generator_differences_eq_zero hP sf m ⟨u.1.sub ?_, fun l e => ?_⟩ fun w e => ?_)⟩
    · rw [Finset.sum_fn]; exact continuous_finsetSum _ fun I _ => (u2 I).1.const_smul _
    · rw [t, u.2 l e, Finset.sum_eq_zero fun I o => by rw [(h2 I (by simpa using o)).1.2 l e, smul_zero], sub_self]
    obtain ⟨-, A, -, x, y⟩ := d1 (w.map (Sum.elim a b))
    have z : (Multiset.toFinsupp (Multiset.ofList w)).degree < m := by
      rwa [show Finsupp.degree _ = _ from (Finsupp.card_toMultiset _).symm, Multiset.toFinsupp_toMultiset]
    simp only [x rfl, List.map_map, Function.comp_def, u1, add_sub_cancel_left, zero_add, prod_map_X_eq_monomial_toFinsupp] at y
    simp [t, y, coeff_monomial, z, iteratedDifference_perm_of_isPolynomialInHoms v ((Multiset.coe_eq_coe.1 (Multiset.coe_toList (Multiset.ofList w))).map _)]
  refine ⟨fun s => (h1 s).imp fun l e I d => (linearCombination_series_apply l ch I).symm.trans (e I d), h2, fun f u => ⟨fun v => ?_, fun v => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := h3 f u v
    exact Submodule.sum_mem _ fun I o => Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, by simpa using o, rfl⟩)
  choose x hx using fun k => h3 (fun v => f (v * Sum.elim a b k) - f v) ⟨(u.1.comp (continuous_mul_const _)).sub u.1, fun l e => by rw [(iteratedDifference_left_and_right_difference l 1 _ f).2, u.2 l e]; exact funext fun _ => sub_self _⟩ (v (Sum.elim a b k))
  obtain ⟨B, b1, b2⟩ : ∃ B : _ → PS p (Fin g ⊕ Fin g) →ₗ[ℂ_[p]] ℂ_[p], (∀ k y, f (y * Sum.elim a b k) = f y + B k (ch y)) ∧
      ∀ k s t, (∀ I : Fin g ⊕ Fin g →₀ ℕ, I.degree < m → s I = t I) → B k s = B k t := ⟨fun k => ∑ I ∈ (Finsupp.finite_of_degree_lt m).toFinset, x k I • coeff I,
    fun k y => sub_eq_iff_eq_add'.1 ((congrFun (hx k) y).trans (by rw [Finset.sum_apply, LinearMap.sum_apply]; rfl)), fun k s t e => by
      rw [LinearMap.sum_apply, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun I o => congrArg (x k I • ·) (e I (by simpa using o))⟩
  have fo : ∀ y, ∑ k, B k (ch y * fx p k) = 0 := fun y => by
    have t : ∀ (L : List (Fin g)) v, ch v = ch y → f (v * (L.map fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod) =
        f v + (L.map fun i => B (.inl i) (ch y * fx p (.inl i)) + B (.inr i) (ch y * fx p (.inr i))).sum := fun L => by
      induction L with
      | nil => simp
      | cons i L k =>
        intro v e
        have c1 : ch (v * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) = ch y := by
          rw [map_mul, map_mul, map_mul, map_mul, mul_right_comm (ch (a i)), ← map_mul ch (a i), mul_inv_cancel, map_one, one_mul, ← map_mul ch (b i), mul_inv_cancel, map_one, mul_one, e]
        have c2 := b1 (.inl i) (v * (a i * b i * (a i)⁻¹ * (b i)⁻¹) * Sum.elim a b (.inr i))
        rw [b1 (.inr i), map_mul ch _ (Sum.elim a b _), c1, show _ * _ = v * Sum.elim a b (.inl i) * Sum.elim a b (.inr i) by simp [mul_assoc], b1, b1, map_mul, e, u1, u1] at c2
        rw [List.map_cons, List.prod_cons, ← mul_assoc, k _ c1, List.map_cons, List.sum_cons]
        simp only [fx, Sum.elim_inl, Sum.elim_inr, mul_add, mul_one, map_add, mul_neg, map_neg] at c2 ⊢
        linear_combination -c2
    have := t (List.finRange g) y rfl
    rw [← List.ofFn_eq_map, ← rel, sf.2.1, mul_one, ← List.ofFn_eq_map, List.sum_ofFn] at this
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    linear_combination -this
  have := (Finsupp.finite_of_degree_le (σ := Fin g ⊕ Fin g) m).to_subtype
  have k := mem_span_of_iInf_ker_le_ker (K := ∑ k, B k ∘ₗ LinearMap.proj k) (L := fun t : _ × _ × {I : Fin g ⊕ Fin g →₀ ℕ | I.degree ≤ m} =>
    coeff t.2.2.1 ∘ₗ (LinearMap.mulRight ℂ_[p] (fx p t.2.1) ∘ₗ LinearMap.proj t.1 - LinearMap.mulRight ℂ_[p] (fx p t.1) ∘ₗ LinearMap.proj t.2.1)) fun ξ o => by
      obtain ⟨s, e⟩ := exists_eq_mul_fx_of_koszul_relation sf.1 m ξ fun i j I d => (Submodule.mem_iInf _).1 o (i, j, ⟨I, d⟩)
      obtain ⟨l, w⟩ := h1 s
      rw [LinearMap.mem_ker, LinearMap.sum_apply]
      show ∑ k, B k (ξ k) = 0
      rw [Finset.sum_congr rfl fun k _ => b2 k (ξ k) _ fun I d => (e k I d).trans (coeff_mul_congr_of_degree_le (fun J n => (w J (by omega)).symm) _)]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, fo, smul_zero, Finset.sum_const_zero]
  obtain ⟨φ, s1, s2, s3, s4⟩ := Submodule.span_induction (p := fun K _ => ∃ φ ∈ Submodule.span ℂ_[p] {φ | ∃ (i j : _) (I : Fin g ⊕ Fin g →₀ ℕ), I.degree ≤ m ∧ φ = fun v => c i j v I},
      Continuous φ ∧ φ 1 = 0 ∧ ∀ k y, φ (y * Sum.elim a b k) = φ y + K (Pi.single k (ch y))) (by
      rintro _ ⟨⟨i, j, I, d⟩, rfl⟩
      refine ⟨_, Submodule.subset_span ⟨i, j, I, d, rfl⟩, ((u3 i j).2.1 I).1, congrFun (show c i j 1 = 0 by simpa using (u3 i j).1 1 1) I, fun k y => ?_⟩
      show coeff I (c i j _) = coeff I (c i j y) + _
      simp [(u3 i j).1, (u3 i j).2.2, mul_sub, Pi.single_apply, eq_comm (a := k)]) ⟨0, zero_mem _, continuous_const, rfl, by simp⟩
    (fun _ _ _ _ ⟨φ, a1, a2, a3, a4⟩ ⟨ψ, b1, b2, b3, b4⟩ => ⟨φ + ψ, add_mem a1 b1, a2.add b2, by simp [a3, b3], fun k y => by simp [a4, b4]; ring⟩)
    (fun r _ _ ⟨φ, a1, a2, a3, a4⟩ => ⟨r • φ, Submodule.smul_mem _ _ a1, a2.const_smul r, by simp [a3], fun k y => by simp [a4, mul_add]⟩) k
  convert s1 using 2 with y
  have := (const_of_invariant_under_generators hP sf (u.1.sub s2)).2 (fun k y => by simp [b1, s4, Pi.single_apply, apply_ite (B _), -Fintype.sum_sum_type]) y
  simp only [Pi.sub_apply, s3] at this
  linear_combination this
end ProPGrothendieck.SurfaceGroupOuterActions.M
