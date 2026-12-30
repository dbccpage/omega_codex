import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces

theorem norm_prod_sub_prod_le {ι : Type*} (G : Finset ι) (x y : ι → ℂ) (ε : ι → ℝ)
    (hε : ∀ v ∈ G, 0 ≤ ε v) (hx : ∀ v ∈ G, ‖x v‖ ≤ 1 + ε v) (hy : ∀ v ∈ G, ‖y v‖ ≤ 1 + ε v) :
    ‖∏ v ∈ G, x v - ∏ v ∈ G, y v‖ ≤ (∏ v ∈ G, (1 + ε v)) * ∑ v ∈ G, ‖x v - y v‖ := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | insert a G ha ih =>
    have hε' : ∀ v ∈ G, 0 ≤ ε v := fun v hv => hε v (Finset.mem_insert_of_mem hv)
    have hεa := hε a (Finset.mem_insert_self a G)
    have hx' : ∀ v ∈ G, ‖x v‖ ≤ 1 + ε v := fun v hv => hx v (Finset.mem_insert_of_mem hv)
    have hy' : ∀ v ∈ G, ‖y v‖ ≤ 1 + ε v := fun v hv => hy v (Finset.mem_insert_of_mem hv)
    have hxa := hx a (Finset.mem_insert_self a G)
    have hya := hy a (Finset.mem_insert_self a G)
    have ea : 0 ≤ 1 + ε a := (norm_nonneg _).trans hxa
    have hP : ‖∏ v ∈ G, y v‖ ≤ ∏ v ∈ G, (1 + ε v) := by
      rw [norm_prod]; exact Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) hy'
    have hP0 : 0 ≤ ∏ v ∈ G, (1 + ε v) := (norm_nonneg _).trans hP
    have hS0 : 0 ≤ ∑ v ∈ G, ‖x v - y v‖ := Finset.sum_nonneg fun v _ => norm_nonneg _
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have e : x a * ∏ v ∈ G, x v - y a * ∏ v ∈ G, y v =
        x a * (∏ v ∈ G, x v - ∏ v ∈ G, y v) + (x a - y a) * ∏ v ∈ G, y v := by ring
    rw [e]
    calc ‖x a * (∏ v ∈ G, x v - ∏ v ∈ G, y v) + (x a - y a) * ∏ v ∈ G, y v‖
        ≤ ‖x a‖ * ‖∏ v ∈ G, x v - ∏ v ∈ G, y v‖ + ‖x a - y a‖ * ‖∏ v ∈ G, y v‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ (1 + ε a) * ((∏ v ∈ G, (1 + ε v)) * ∑ v ∈ G, ‖x v - y v‖) +
            ‖x a - y a‖ * ∏ v ∈ G, (1 + ε v) := by
          gcongr
          exact ih hε' hx' hy'
      _ ≤ (1 + ε a) * (∏ v ∈ G, (1 + ε v)) * (‖x a - y a‖ + ∑ v ∈ G, ‖x v - y v‖) := by
          nlinarith [mul_nonneg (mul_nonneg hεa (norm_nonneg (x a - y a))) hP0]

theorem prod_le_exp {ι : Type*} (ε : ι → ℝ) (hε0 : ∀ v, 0 ≤ ε v) (hεs : Summable ε) (G : Finset ι) :
    ∏ v ∈ G, (1 + ε v) ≤ Real.exp (∑' v, ε v) := by
  calc ∏ v ∈ G, (1 + ε v) ≤ ∏ v ∈ G, Real.exp (ε v) :=
        Finset.prod_le_prod₀ (fun v _ => by linarith [hε0 v]) fun v _ => by
          linarith [Real.add_one_le_exp (ε v)]
    _ = Real.exp (∑ v ∈ G, ε v) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hεs.sum_le_tsum G fun v _ => hε0 v)

theorem norm_prod_le_exp {ι : Type*} (ε : ι → ℝ) (hε0 : ∀ v, 0 ≤ ε v) (hεs : Summable ε) (G : Finset ι)
    (x : ι → ℂ) (hx : ∀ v ∈ G, ‖x v - 1‖ ≤ ε v) : ‖∏ v ∈ G, x v‖ ≤ Real.exp (∑' v, ε v) := by
  rw [norm_prod]
  refine le_trans (Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v hv => ?_) (prod_le_exp ε hε0 hεs G)
  have := norm_le_norm_add_norm_sub' (x v) 1
  rw [norm_one] at this
  linarith [hx v hv, norm_sub_rev (x v) 1]

theorem unif_prod {ι α : Type*} (u : ℕ → ι → α → ℂ) (U : ι → α → ℂ) (s : Set α) (ε : ι → ℝ)
    (hε0 : ∀ v, 0 ≤ ε v) (hεs : Summable ε) (hb : ∀ t v, ∀ a ∈ s, ‖u t v a - 1‖ ≤ ε v)
    (hU : ∀ v, TendstoUniformlyOn (fun t => u t v) (U v) atTop s)
    (F : ℕ → Finset ι) (hF : ∀ t v, v ∉ F t → ∀ a ∈ s, u t v a = 1) :
    UniformCauchySeqOn (fun t a => ∏ v ∈ F t, u t v a) atTop s := by
  classical
  rw [Metric.uniformCauchySeqOn_iff]
  intro δ hδ
  set K := Real.exp (∑' v, ε v) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have hd1 : 0 < δ / (8 * K) := by positivity
  obtain ⟨E, hE⟩ : ∃ E : Finset ι, ∑' v, ε v - δ / (8 * K) < ∑ v ∈ E, ε v :=
    (hεs.hasSum.eventually (lt_mem_nhds (by linarith))).exists
  set δ2 := δ / (8 * K * (E.card + 1)) with hδ2
  have hδ20 : 0 < δ2 := by positivity
  have hT : ∀ᶠ t in atTop, ∀ v ∈ E, ∀ a ∈ s, dist (U v a) (u t v a) < δ2 := by
    rw [Filter.eventually_all_finset]
    intro v _
    exact Metric.tendstoUniformlyOn_iff.1 (hU v) δ2 hδ20
  obtain ⟨T, hT⟩ := eventually_atTop.1 hT
  refine ⟨T, fun m hm n hn a ha => ?_⟩
  set G := F m ∪ F n ∪ E with hG
  have e1 : ∏ v ∈ F m, u m v a = ∏ v ∈ G, u m v a :=
    Finset.prod_subset (fun v hv => by simp [hG, hv]) fun v _ hv => hF m v hv a ha
  have e2 : ∏ v ∈ F n, u n v a = ∏ v ∈ G, u n v a :=
    Finset.prod_subset (fun v hv => by simp [hG, hv]) fun v _ hv => hF n v hv a ha
  have hxb : ∀ t v, ‖u t v a‖ ≤ 1 + ε v := fun t v => by
    have := norm_le_norm_add_norm_sub' (u t v a) 1
    rw [norm_one] at this
    linarith [hb t v a ha, norm_sub_rev (u t v a) 1]
  rw [dist_eq_norm, e1, e2]
  refine (norm_prod_sub_prod_le G _ _ ε (fun v _ => hε0 v) (fun v _ => hxb m v) fun v _ => hxb n v).trans_lt ?_
  have hP := prod_le_exp ε hε0 hεs G
  have hd : ∀ v, ‖u m v a - u n v a‖ ≤ (if v ∈ E then 2 * δ2 else 2 * ε v) := by
    intro v
    split_ifs with hv
    · have h1 := hT m hm v hv a ha
      have h2 := hT n hn v hv a ha
      have h3 := dist_triangle (u m v a) (U v a) (u n v a)
      have h4 := dist_comm (u m v a) (U v a)
      rw [← dist_eq_norm]; linarith
    · have := norm_sub_le_norm_sub_add_norm_sub (u m v a) 1 (u n v a)
      rw [norm_sub_rev 1] at this
      linarith [hb m v a ha, hb n v a ha]
  have hS : ∑ v ∈ G, ‖u m v a - u n v a‖ < δ / (2 * K) := by
    calc ∑ v ∈ G, ‖u m v a - u n v a‖ ≤ ∑ v ∈ G, (if v ∈ E then 2 * δ2 else 2 * ε v) :=
          Finset.sum_le_sum fun v _ => hd v
      _ = ∑ v ∈ G.filter (· ∈ E), 2 * δ2 + ∑ v ∈ G.filter (· ∉ E), 2 * ε v := by
          rw [Finset.sum_ite]
      _ ≤ E.card * (2 * δ2) + 2 * (∑' v, ε v - ∑ v ∈ E, ε v) := by
          gcongr
          · rw [Finset.sum_const, nsmul_eq_mul]
            gcongr
            exact fun v hv => (Finset.mem_filter.1 hv).2
          · rw [← Finset.mul_sum]
            gcongr
            have hdisj : Disjoint (G.filter (· ∉ E)) E :=
              Finset.disjoint_left.2 fun v hv hvE => (Finset.mem_filter.1 hv).2 hvE
            have := hεs.sum_le_tsum (G.filter (· ∉ E) ∪ E) fun v _ => hε0 v
            rw [Finset.sum_union hdisj] at this
            linarith
      _ < δ / (2 * K) := by
          have h3 : (E.card : ℝ) * (2 * δ2) ≤ δ / (4 * K) := by
            rw [hδ2]
            have hc : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
            have h5 : (E.card : ℝ) / (E.card + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            calc (E.card : ℝ) * (2 * (δ / (8 * K * (E.card + 1)))) = δ / (4 * K) * ((E.card : ℝ) / (E.card + 1)) := by
                  field_simp; ring
              _ ≤ δ / (4 * K) * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
              _ = _ := mul_one _
          have h4 : (δ / (4 * K)) + 2 * (δ / (8 * K)) = δ / (2 * K) := by field_simp; ring
          linarith
  have hS0 : 0 ≤ ∑ v ∈ G, ‖u m v a - u n v a‖ := Finset.sum_nonneg fun v _ => norm_nonneg _
  calc (∏ v ∈ G, (1 + ε v)) * ∑ v ∈ G, ‖u m v a - u n v a‖ ≤ K * ∑ v ∈ G, ‖u m v a - u n v a‖ :=
        mul_le_mul_of_nonneg_right hP hS0
    _ < K * (δ / (2 * K)) := mul_lt_mul_of_pos_left hS hK0
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

end ArtinGaloisProofs.FactorizationOverPlaces
