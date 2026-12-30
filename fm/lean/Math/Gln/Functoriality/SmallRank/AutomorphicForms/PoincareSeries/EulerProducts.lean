import Mathlib
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
variable {𝕜 : Type} [RCLike 𝕜] {M : Type} [Countable M]
theorem hasSum_pi {ι : Type} [Fintype ι] {A : ι → M → 𝕜} (h : ∀ i, Summable (A i)) :
    HasSum (fun a : ι → M => ∏ i, A i (a i)) (∏ i, ∑' x, A i x) := by
  let _ : MeasurableSpace M := ⊤
  have hi : ∀ i, Integrable (A i) Measure.count := fun i =>
    integrable_count_iff.2 (summable_norm_iff.2 (h i))
  have e : Measure.pi (fun _ : ι => (Measure.count : Measure M)) = Measure.count :=
    Measure.ext_of_singleton fun a => by simp
  have h1 := Integrable.fintype_prod_dep (μ := fun _ => Measure.count) hi
  have h2 := integral_fintype_prod_eq_prod (μ := fun _ => Measure.count) A
  rw [e] at h1 h2
  rw [integral_countable h1] at h2
  simp only [integral_countable (hi _), measureReal_def, Measure.count_singleton,
    ENNReal.toReal_one, one_smul] at h2
  rw [← h2]
  exact (integrable_count_iff.1 h1).of_norm.hasSum
variable [Zero M] {V : Type} {A : V → M → 𝕜} {T : Finset V}
theorem fp_eq (hT : ∀ v ∉ T, A v 0 = 1) {S : Finset V} (hS : T ⊆ S) {a : V →₀ M} (ha : a.support ⊆ S) :
    ∏ᶠ v, A v (a v) = ∏ v ∈ S, A v (a v) :=
  finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
    by_contra hc
    refine hv ?_
    show A v (a v) = 1
    rw [Finsupp.notMem_support_iff.1 fun h => hc (ha h), hT v fun h => hc (hS h)]
open Classical in
theorem hasSum_sub (h : ∀ v, Summable (A v)) (hT : ∀ v ∉ T, A v 0 = 1) {S : Finset V} (hS : T ⊆ S) :
    HasSum (fun a : V →₀ M => if a.support ⊆ S then ∏ᶠ v, A v (a v) else 0)
      (∏ v ∈ S, ∑' x, A v x) := by
  let e : (S → M) → (V →₀ M) := fun x => Finsupp.onFinset S
    (fun v => if h : v ∈ S then x ⟨v, h⟩ else 0) fun v hv => by by_contra hc; simp [hc] at hv
  have he : ∀ x (v : S), e x v = x v := fun x v => by simp [e, v.2]
  have hs : ∀ x, (e x).support ⊆ S := fun x => Finsupp.support_onFinset_subset
  have hi : Function.Injective e := fun x y hxy => funext fun v => by rw [← he x, hxy, he]
  refine (hi.hasSum_iff fun a ha => if_neg fun h' => ha ⟨fun v => a v, ?_⟩).1 ?_
  · ext v
    by_cases hv : v ∈ S
    · exact he (fun v => a v) ⟨v, hv⟩
    · rw [Finsupp.notMem_support_iff.1 fun h => hv (h' h)]
      exact Finsupp.notMem_support_iff.1 fun h => hv (hs (fun v => a v) h)
  · rw [← Finset.prod_coe_sort S]
    clear_value e
    have e2 : ((fun a : V →₀ M => if a.support ⊆ S then ∏ᶠ v, A v (a v) else 0) ∘ e) =
        fun x => ∏ v : S, A v (x v) := funext fun x => by
      rw [Function.comp_apply, if_pos (hs x), fp_eq hT hS (hs x), ← Finset.prod_coe_sort S]
      simp only [he]
    rw [e2]
    exact hasSum_pi (A := fun v : S => A v) fun v => h v
theorem hasProd_finsupp (h : ∀ v, Summable (A v)) (hT : ∀ v ∉ T, A v 0 = 1)
    (hs : Summable fun a : V →₀ M => ∏ᶠ v, A v (a v)) :
    HasProd (fun v => ∑' x, A v x) (∑' a : V →₀ M, ∏ᶠ v, A v (a v)) := by
  classical
  have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter (Finset V)))
    (f := fun S (a : V →₀ M) => if a.support ⊆ S then ∏ᶠ v, A v (a v) else 0)
    (summable_norm_iff.2 hs) (fun a => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop a.support] with S hS
      exact (if_pos hS).symm)) (.of_forall fun S a => by split_ifs <;> simp)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop T] with S hS
  convert (hasSum_sub h hT hS).tsum_eq
theorem prod_bdd {B u : V → ℝ} (h0 : ∀ v, 0 ≤ B v) (hu : Summable u) (h : ∀ᶠ v in cofinite, B v ≤ 1 + u v) :
    ∃ K : ℝ, ∀ S : Finset V, ∏ v ∈ S, B v ≤ K := by
  have hb : Summable fun v => max (B v - 1) 0 :=
    Summable.of_norm_bounded_eventually hu.norm (h.mono fun v hv => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self (u v), Real.norm_eq_abs (u v)]) (norm_nonneg _))
  refine ⟨Real.exp (∑' v, max (B v - 1) 0), fun S => ?_⟩
  calc ∏ v ∈ S, B v ≤ ∏ v ∈ S, Real.exp (max (B v - 1) 0) :=
        Finset.prod_le_prod₀ (fun v _ => h0 v) fun v _ => by
          linarith [Real.add_one_le_exp (max (B v - 1) 0), le_max_left (B v - 1) 0]
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.2 (hb.sum_le_tsum S fun v _ => le_max_right _ _)
theorem finsupp_bd {A : V → M → ℝ} {B : V → ℝ} {K : ℝ} (h0 : ∀ v x, 0 ≤ A v x) (h : ∀ v, Summable (A v))
    (hT : ∀ v ∉ T, A v 0 = 1) (hB : ∀ v, ∑' x, A v x ≤ B v) (hK : ∀ S : Finset V, ∏ v ∈ S, B v ≤ K) :
    Summable (fun a : V →₀ M => ∏ᶠ v, A v (a v)) ∧ ∑' a : V →₀ M, ∏ᶠ v, A v (a v) ≤ K := by
  classical
  have hp : ∀ a : V →₀ M, 0 ≤ ∏ᶠ v, A v (a v) := fun a => finprod_nonneg fun v => h0 v _
  have key : ∀ s : Finset (V →₀ M), ∑ a ∈ s, ∏ᶠ v, A v (a v) ≤ K := fun s => by
    have h1 := hasSum_sub h hT (S := T ∪ s.biUnion Finsupp.support) Finset.subset_union_left
    have h2 := sum_le_hasSum s (fun a _ => by split_ifs; exacts [hp a, le_rfl]) h1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a ha => ?_)) (h2.trans (le_trans
      (Finset.prod_le_prod₀ (fun v _ => tsum_nonneg (h0 v)) fun v _ => hB v) (hK _)))
    exact (if_pos ((Finset.subset_biUnion_of_mem _ ha).trans Finset.subset_union_right)).symm
  exact ⟨summable_of_sum_le hp key, Real.tsum_le_of_sum_le hp key⟩
end SymplecticTransfer.AbstractUnfolding
