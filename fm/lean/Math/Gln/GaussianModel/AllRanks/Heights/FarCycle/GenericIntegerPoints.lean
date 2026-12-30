import Mathlib

noncomputable section

namespace Grand.FarCycle
open Filter Topology Real

variable {ι : Type} {f : (ι → ℤ) → ℝ}

structure IsCount (f : (ι → ℤ) → ℝ) : Prop where
  nonneg (x) : 0 ≤ f x
  line (a b : ι → ℤ) (c₀ : ℤ) {t : ℝ} : f (a + c₀ • b) < t → ∀ᶠ c : ℤ in atTop, f (a + c • b) < t

theorem IsCount.iInf_le (h : IsCount f) (x) : ⨅ x, f x ≤ f x := ciInf_le ⟨0, Set.forall_mem_range.2 h.nonneg⟩ x

theorem IsCount.tendsto (h : IsCount f) {l} (e : ∀ t > ⨅ x, f x, ∀ᶠ x in l, f x < t) : Tendsto f l (𝓝 (⨅ x, f x)) :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun x => l.trans_le (h.iInf_le x), e⟩

open Classical in
theorem isCount_poly {K : Type} [Field K] [CharZero K] (P : MvPolynomial ι K) : IsCount fun x => if P.eval (fun j => (x j : K)) = 0 then 1 else 0 := by
  refine ⟨fun _ => by positivity, fun a b c₀ t l => ?_⟩
  split_ifs at l with z
  · exact .of_forall fun _ => by grind
  have e (c : ℤ) : P.eval (fun j => ((a + c • b) j : K)) = (P.aeval fun i => .C (a i : K) + .X * .C (b i : K) : Polynomial K).eval (c : K) := by
    clear z; induction P using MvPolynomial.induction_on <;> simp_all
  simp only [e] at z ⊢
  generalize (P.aeval fun i => .C (a i : K) + .X * .C (b i : K) : Polynomial K) = p at z
  filter_upwards [atTop_le_cofinite (Int.cast_injective.tendsto_cofinite.eventually
    (p.finite_setOfPred_isRoot fun h => z (by simp [h])).eventually_cofinite_notMem)] with c (n : ¬p.eval (c : K) = 0)
  rwa [ite_eq_right n]

variable (ι) in
theorem exists_general : ∃ 𝒜 : Ultrafilter (ι → ℤ), ∀ f : (ι → ℤ) → ℝ, IsCount f → ∀ t > ⨅ x, f x, ∀ᶠ x in 𝒜, f x < t := by
  classical
  have (s : Finset {p : ((ι → ℤ) → ℝ) × ℝ // IsCount p.1 ∧ ⨅ x, p.1 x < p.2}) : ∃ x, ∀ p ∈ s, p.1.1 x < p.1.2 := by
    induction s using Finset.induction with
    | empty => simp
    | insert p s _ ih =>
      obtain ⟨x, h⟩ := ih
      obtain ⟨y, k⟩ := exists_lt_of_ciInf_lt p.2.2
      obtain ⟨c, h⟩ := ((p.2.1.line x (y - x) 1 (by simpa using k)).and (s.eventually_all.2 fun q m => q.2.1.line x (y - x) 0 (by simpa using h q m))).exists
      exact ⟨_, (Finset.forall_mem_insert ..).2 h⟩
  choose x h using this
  exact ⟨(Ultrafilter.of atTop).map x, fun f c t l => ((eventually_ge_atTop {⟨(f, t), c, l⟩}).filter_mono (Ultrafilter.of_le _)).mono fun s m =>
    h s ⟨(f, t), c, l⟩ (Finset.singleton_subset_iff.1 m)⟩

variable (ι) [Fintype ι] [DecidableEq ι]

structure Grid where
  pt : ℕ → ι → ℤ
  𝒱 : ι → Ultrafilter ℕ
  unit : ℕ → ℝ
  one_le (k) : 1 ≤ unit k
  tendsto_count (i) {f} : IsCount f → Tendsto (fun k => f (pt k)) (𝒱 i) (𝓝 (⨅ x, f x))
  slack (i) (C : ℝ) : ∀ᶠ k in 𝒱 i, C * (1 + ∑ j, |(pt k j : ℝ)|) ≤ exp (unit k)
  tendsto_log (i j) : Tendsto (fun k => log (pt k j) / unit k) (𝒱 i) (𝓝 (Pi.single (M := fun _ => ℝ) j 1 i))

instance : Nonempty (Grid ι) := by
  obtain ⟨𝒜, gen⟩ := exists_general ι
  obtain ⟨e⟩ : Nonempty ((ι → ℤ) × ℤ ≃ ℕ) := inferInstance
  let 𝒱 i := 𝒜.bind fun a => (Ultrafilter.of atTop).map fun c => e (Function.update a i c, c)
  have key {i} {P : (ι → ℤ) × ℤ → Prop} (h : ∀ᶠ a in 𝒜, ∀ᶠ c in atTop, P (Function.update a i c, c)) : ∀ᶠ k in 𝒱 i, P (e.symm k) :=
    eventually_bind.2 (h.mono fun a h => by simpa using h.filter_mono (Ultrafilter.of_le _))
  have c : Tendsto ((↑) : ℤ → ℝ) atTop atTop := tendsto_intCast_atTop_atTop
  have t : Tendsto (fun c : ℤ => log c) atTop atTop := tendsto_log_atTop.comp c
  have r : Tendsto (fun c : ℤ => √(log c)) atTop atTop := tendsto_sqrt_atTop.comp t
  refine ⟨fun k => (e.symm k).1, 𝒱, fun k => max 1 (log (e.symm k).2 + √(log (e.symm k).2)), by simp, fun i f h => ?_, fun i C => ?_, fun i j => ?_⟩
  · refine h.tendsto (l := map (fun k => (e.symm k).1) (𝒱 i)) fun t l => key (P := (f ·.1 < t)) ((gen f h t l).mono fun a l => ?_)
    have e (c : ℤ) : Function.update a i 0 + c • Pi.single i 1 = Function.update a i c := by ext j; by_cases h : j = i <;> simp [h]
    simpa only [e] using h.line (Function.update a i 0) (Pi.single i 1) (a i) (t := t) (by rwa [e, Function.update_eq_self])
  · refine key (P := fun p => C * (1 + ∑ j, |(p.1 j : ℝ)|) ≤ exp (max 1 (log p.2 + √(log p.2)))) (.of_forall fun a => ?_)
    filter_upwards [c.eventually_ge_atTop 1, eventually_all.2 fun j => c.eventually_ge_atTop |(a j : ℝ)|,
      (tendsto_exp_atTop.comp r).eventually_ge_atTop (|C| * (1 + Fintype.card ι))] with c one big l
    have le j : |(Function.update a i c j : ℝ)| ≤ c := by
      rw [Function.update_apply]; split; exacts [(abs_of_nonneg (by linarith)).le, big j]
    rw [Function.comp] at l
    grw [← le_max_right, exp_add, exp_log (by linarith), ← l, le_abs_self C, Finset.sum_le_card_nsmul _ _ _ fun j _ => le j]
    simp; nlinarith [abs_nonneg C]
  refine fun U m => key (P := fun p => log (p.1 j) / max 1 (log p.2 + √(log p.2)) ∈ U) (.of_forall fun a => Tendsto.eventually_mem ?_ m)
  obtain rfl | n := eq_or_ne j i
  · rw [Pi.single_eq_same]
    refine Tendsto.congr' ?_ (by simpa using (r.inv_tendsto_atTop.const_add 1).inv₀ (by simp))
    filter_upwards [t.eventually_ge_atTop 1, r.eventually_gt_atTop 0] with c l p
    rw [Function.update_self, max_eq_right (by linarith)]
    field_simp; linarith [sq_sqrt (zero_le_one.trans l)]
  · simpa [n, n.symm] using (tendsto_atTop_mono (fun _ => le_max_right 1 _) (t.atTop_add_atTop r)).const_div_atTop (log (a j))

namespace Grid
variable {ι} (G : Grid ι) (i : ι)

theorem unit_pos (k) : 0 < G.unit k := one_pos.trans_le (G.one_le k)

theorem tendsto_unit : Tendsto G.unit (G.𝒱 i) atTop := tendsto_atTop.2 fun C => (G.slack i (exp C)).mono fun _ h =>
  exp_le_exp.1 ((le_mul_of_one_le_right (exp_nonneg C) (by simp; positivity)).trans h)

theorem le_atTop : (G.𝒱 i : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ le_cofinite_iff_eventually_ne.2 fun k =>
  ((G.tendsto_unit i).eventually_ne_atTop (G.unit k)).mono fun _ => ne_of_apply_ne _

theorem eventually_eval_ne {K : Type} [Field K] [CharZero K] {P : MvPolynomial ι K} (z : P ≠ 0) : ∀ᶠ k in G.𝒱 i, P.eval (fun j => (G.pt k j : K)) ≠ 0 := by
  obtain ⟨x, n⟩ : ∃ x : ι → ℤ, P.eval (fun j => (x j : K)) ≠ 0 := by
    by_contra! h
    refine z (MvPolynomial.funext_set _ (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x m => ?_)
    choose y e using fun i => m i trivial
    simpa [e] using h y
  exact ((G.tendsto_count i (isCount_poly P)).eventually_lt_const (u := 1) (((isCount_poly P).iInf_le x).trans_lt (by simp [n]))).mono (by grind)

end Grid
end Grand.FarCycle
