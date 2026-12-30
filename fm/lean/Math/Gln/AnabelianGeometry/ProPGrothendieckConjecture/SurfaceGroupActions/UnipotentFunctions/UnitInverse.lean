import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.LinearUniqueness

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (isLinearMap_iteratedDifference iteratedDifference_left_and_right_difference dl_cocycle_eq_coeff_add_prod_mul iteratedDifference_perm_of_isPolynomialInHoms prod_map_X_eq_monomial_toFinsupp linearCombination_series_apply mk_c0 IsPolynomialOfDegreeLt IsPolynomialInHoms)
variable {p : ℕ} [Fact p.Prime] {V σ : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {w0 : σ → V}
theorem const_of_invariant_generators (hP : ProP p V) (sf : IsFreeProPOn₄ p w0) {f : V → ℂ_[p]} (c : Continuous f) :
    ((∀ i y, f (w0 i * y) = f y) → ∀ x, f x = f 1) ∧ ((∀ i y, f (y * w0 i) = f y) → ∀ x, f x = f 1) :=
  ⟨fun h x => mul_one x ▸ mem_closed_submonoid_of_generators₂ hP sf ⟨⟨{x | ∀ y, f (x * y) = f y}, fun u v y => by rw [mul_assoc, u, v]⟩, by simp⟩ (by
    show IsClosed {x | ∀ y, f (x * y) = f y}; rw [Set.ofPred_forall]; exact isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const) h x 1,
  fun h x => one_mul x ▸ mem_closed_submonoid_of_generators₂ hP sf ⟨⟨{x | ∀ y, f (y * x) = f y}, fun u v y => by rw [← mul_assoc, v, u]⟩, by simp⟩ (by
    show IsClosed {x | ∀ y, f (y * x) = f y}; rw [Set.ofPred_forall]; exact isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const) h x 1⟩
theorem eq_zero_of_iteratedDifference_words (hP : ProP p V) (sf : IsFreeProPOn₄ p w0) (m : ℕ) {f : V → ℂ_[p]} (h : IsPolynomialOfDegreeLt m f)
    (e : ∀ w : List _, w.length < m → IteratedDifference₂ (w.map w0) f 1 = 0) : f = 0 := by
  induction m generalizing f with
  | zero => exact h.2 [] rfl
  | succ m i => exact funext fun x => ((const_of_invariant_generators hP sf h.1).1 (fun k y => sub_eq_zero.1 (congrFun (i (f := fun v => f (w0 k * v) - f v)
      ⟨(h.1.comp (continuous_const_mul _)).sub h.1, fun l o => (iteratedDifference_left_and_right_difference l _ 1 f).1.symm.trans (h.2 _ (by simp [o]))⟩ fun w o => by
        simpa [(iteratedDifference_left_and_right_difference _ _ 1 f).1] using e (w ++ [k]) (by simpa using o)) y)) x).trans (e [] m.succ_pos)
theorem mCA_holds : jetsSpannedByCoeffsStatement := by
  classical
  intro p _ V σ _ _ _ _ _ _ _ _ _ w0 hP sf ch c m ⟨u1, u2, u3⟩
  have h1 : ∀ s : PS p _, ∃ l : V →₀ ℂ_[p], ∀ I : σ →₀ ℕ, I.degree ≤ m → Finsupp.linearCombination ℂ_[p] ch l I = s I := fun s => by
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
  have t : ∀ {I : σ →₀ ℕ} {A P : PS p _} (B), I.degree < m → m ≤ A.order → m ≤ P.order → coeff I (A + P * B) = 0 := fun B d x y => by
    rw [map_add, coeff_of_lt_order (lt_of_lt_of_le (by simpa using d) x), coeff_of_lt_order (lt_of_lt_of_le (by simpa using d) (y.trans (le_self_add.trans le_order_mul))), add_zero]
  have h2 : ∀ I : σ →₀ ℕ, I.degree < m → IsPolynomialOfDegreeLt m (ch · I) ∧ ∀ i, I.degree + 1 < m → IsPolynomialOfDegreeLt m (c i · I) := fun I d => by
    refine ⟨⟨(u2 I).1, fun l e => let ⟨x, _, y, _, z⟩ := d1 l; funext fun v => (z I v).trans (t _ d (e ▸ y) (e ▸ x))⟩, fun i d => ⟨((u3 i).2.1 I).1, fun l e => ?_⟩⟩
    obtain ⟨x, _, y, -, z⟩ := dl_cocycle_eq_coeff_add_prod_mul ch (fun v => ((u2 0).2 v).2) (c := (X i * c i ·)) (k := (X i * c i ·)) (fun x y => by simp only [(u3 i).1]; ring) (fun v => mk_c0 (by simp)) l
    simp only [fun v => (coeff_single_add_X_mul₂ i (c i v) I).symm]
    exact funext fun v => (z _ v).trans (t _ (by simpa [add_comm] using d) (e ▸ y) (e ▸ x))
  have h3 : ∀ f, IsPolynomialOfDegreeLt m f → IsPolynomialInHoms f → ∃ x : _ → ℂ_[p], f = ∑ I ∈ (Finsupp.finite_of_degree_lt m).toFinset, x I • (ch · I) := fun f u v => by
    have t : ∀ l (x : _ → ℂ_[p]), IteratedDifference₂ l (f - ∑ I ∈ (Finsupp.finite_of_degree_lt m).toFinset, x I • (ch · I)) = IteratedDifference₂ l f - ∑ I ∈ (Finsupp.finite_of_degree_lt m).toFinset, (x I : ℂ_[p]) • IteratedDifference₂ l (ch · I) :=
      fun l x => by simpa only [map_sum, map_smul, IsLinearMap.mk'_apply] using map_sub ((isLinearMap_iteratedDifference l).mk' _) f (∑ I ∈ (Finsupp.finite_of_degree_lt m).toFinset, x I • (ch · I))
    refine ⟨fun I => IteratedDifference₂ (I.toMultiset.toList.map w0) f 1, sub_eq_zero.1 (eq_zero_of_iteratedDifference_words hP sf m ⟨u.1.sub ?_, fun l e => ?_⟩ fun w e => ?_)⟩
    · rw [Finset.sum_fn]; exact continuous_finsetSum _ fun I _ => (u2 I).1.const_smul _
    · rw [t, u.2 l e, Finset.sum_eq_zero fun I o => by rw [(h2 I (by simpa using o)).1.2 l e, smul_zero], sub_self]
    obtain ⟨-, A, -, x, y⟩ := d1 (w.map w0)
    have z : (Multiset.toFinsupp (Multiset.ofList w)).degree < m := by
      rwa [show Finsupp.degree _ = _ from (Finsupp.card_toMultiset _).symm, Multiset.toFinsupp_toMultiset]
    simp only [x rfl, List.map_map, Function.comp_def, u1, add_sub_cancel_left, zero_add, prod_map_X_eq_monomial_toFinsupp] at y
    simp [t, y, coeff_monomial, z, iteratedDifference_perm_of_isPolynomialInHoms v ((Multiset.coe_eq_coe.1 (Multiset.coe_toList (Multiset.ofList w))).map _)]
  refine ⟨fun s => (h1 s).imp fun l e I d => (linearCombination_series_apply l ch I).symm.trans (e I d), h2, fun f u => ⟨fun v => ?_, fun v => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := h3 f u v
    exact Submodule.sum_mem _ fun I o => Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, by simpa using o, rfl⟩)
  choose x hx using fun k => h3 (fun v => f (v * w0 k) - f v) ⟨(u.1.comp (continuous_mul_const _)).sub u.1, fun l e => by rw [(iteratedDifference_left_and_right_difference l 1 _ f).2, u.2 l e]; exact funext fun _ => sub_self _⟩ (v (w0 k))
  have s : ∀ i, c i 1 = 0 := fun i => by simpa using (u3 i).1 1 1
  convert Submodule.sum_mem _ fun k (_ : k ∈ Finset.univ) => Submodule.sum_mem _ fun I (o : I ∈ (Finsupp.finite_of_degree_lt m).toFinset) =>
    Submodule.smul_mem _ (x k I) (Submodule.subset_span (s := {φ | ∃ (i : σ) (I : σ →₀ ℕ), I.degree ≤ m ∧ φ = fun v => c i v I}) ⟨k, I, le_of_lt (by simpa using o), rfl⟩)
  rename_i y
  have := (const_of_invariant_generators hP sf (f := fun y => f y - ∑ k, ∑ I ∈ (Finsupp.finite_of_degree_lt m).toFinset, x k I * coeff I (c k y))
    (u.1.sub (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun I _ => continuous_const.mul ((u3 k).2.1 I).1))).2 (fun k y => by
      rw [sub_eq_iff_eq_add'.1 (congrFun (hx k) y)]
      simp [(u3 _).1, (u3 _).2.2, mul_add, Finset.sum_add_distrib, apply_ite (coeff _)]
      exact add_sub_add_right_eq_sub _ _ _) y
  simp only [s, map_zero, mul_zero, Finset.sum_const_zero, sub_zero] at this
  simp only [← this, sub_sub_cancel, Finset.sum_apply]
  rfl
end ProPGrothendieck.SurfaceGroupOuterActions.K
