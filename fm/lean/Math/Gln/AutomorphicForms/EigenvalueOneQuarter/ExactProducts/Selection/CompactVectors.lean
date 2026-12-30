import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Order.Zorn
import Mathlib.Topology.Order.Compact

open Set

namespace ExactProducts

variable {I : Type*} {G : Set (I → ℝ)}

theorem exists_le_of_forall_sum_le_of_fintype [Fintype I] (hG : IsCompact G) (hc : Convex ℝ G)
    {x : I → ℝ} (h : ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → ∃ y ∈ G, ∑ i, c i * y i ≤ ∑ i, c i * x i) :
    ∃ y ∈ G, y ≤ x := by
  classical
  by_contra! hne
  obtain ⟨f, u, v, hu, huv, hv⟩ := geometric_hahn_banach_closed_compact (convex_Iic x) isClosed_Iic
    hc hG (disjoint_left.2 fun y hy hy' => hne y hy' hy)
  have expand (y : I → ℝ) : f y = ∑ i, f (Pi.single i 1) * y i := by
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have pos (i) : 0 ≤ f (Pi.single i 1) := by
    by_contra! neg
    have hx := hu x (mem_Iic.2 le_rfl)
    have ht : 0 ≤ (u - f x) / -f (Pi.single i 1) := div_nonneg (by linarith) (by linarith)
    have := hu (x - ((u - f x) / -f (Pi.single i 1)) • Pi.single i 1) (mem_Iic.2 <|
      sub_le_self _ <| smul_nonneg ht (Pi.single_nonneg.2 zero_le_one))
    rw [map_sub, map_smul, smul_eq_mul, div_neg, neg_mul, div_mul_cancel₀ _ neg.ne] at this
    linarith
  obtain ⟨y, hy, le⟩ := h _ pos
  rw [← expand, ← expand] at le
  linarith [hu x (mem_Iic.2 le_rfl), hv y hy]

theorem exists_le_of_forall_sum_le (hG : IsCompact G) (hc : Convex ℝ G) {x : I → ℝ}
    (h : ∀ (s : Finset I) (c : I → ℝ), (∀ i, 0 ≤ c i) →
      ∃ y ∈ G, ∑ i ∈ s, c i * y i ≤ ∑ i ∈ s, c i * x i) : ∃ y ∈ G, y ≤ x := by
  classical
  have := hG.inter_iInter_nonempty (fun i => {y | y i ≤ x i})
    (fun i => isClosed_le (continuous_apply i) continuous_const) fun s => ?_
  · obtain ⟨y, hy, le⟩ := this
    exact ⟨y, hy, fun i => mem_iInter.1 le i⟩
  let r : (I → ℝ) →ₗ[ℝ] (s → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  have hr : Continuous r := continuous_pi fun i => continuous_apply _
  obtain ⟨_, ⟨y, hy, rfl⟩, le⟩ := exists_le_of_forall_sum_le_of_fintype (hG.image hr)
    (hc.linear_image r) (x := r x) fun c hc => by
      obtain ⟨y, hy, le⟩ := h s (fun i => if hi : i ∈ s then c ⟨i, hi⟩ else 0)
        fun i => by split_ifs; exacts [hc _, le_rfl]
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [← Finset.sum_coe_sort s, ← Finset.sum_coe_sort s] at le
      simpa [r, LinearMap.funLeft_apply] using le
  exact ⟨y, hy, mem_iInter₂.2 fun i hi => le ⟨i, hi⟩⟩

variable (G) in
structure IsLowerFace (E : Set (I → ℝ)) : Prop where
  nonempty : E.Nonempty
  isClosed : IsClosed E
  subset : E ⊆ G
  mem : ∀ x ∈ E, ∀ y ∈ G, ∀ z ∈ G, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    (∀ i, a * y i + b * z i ≤ x i) → y ∈ E

theorem IsLowerFace.argmin (hG : IsCompact G) {E : Set (I → ℝ)} (hE : IsLowerFace G E) (i : I) :
    IsLowerFace G {x ∈ E | ∀ y ∈ E, x i ≤ y i} where
  nonempty := (hG.of_isClosed_subset hE.isClosed hE.subset).exists_isMinOn hE.nonempty
    (continuous_apply i).continuousOn
  isClosed := by
    have : IsClosed (⋂ y ∈ E, {x : I → ℝ | x i ≤ y i}) :=
      isClosed_biInter fun y _ => isClosed_le (continuous_apply i) continuous_const
    convert hE.isClosed.inter this using 1
    ext x
    simp
  subset _ hx := hE.subset hx.1
  mem x hx y hy z hz a b ha hb hab le := by
    have hyE := hE.mem x hx.1 y hy z hz a b ha hb hab le
    have hzE := hE.mem x hx.1 z hz y hy b a hb ha (by linarith) fun j => by linarith [le j]
    refine ⟨hyE, fun w hw => le_trans ?_ (hx.2 w hw)⟩
    have h1 := mul_le_mul_of_nonneg_left (hx.2 z hzE) hb.le
    have h2 : x i = a * x i + b * x i := by rw [← add_mul, hab, one_mul]
    exact le_of_mul_le_mul_left (by linarith [le i]) ha

theorem exists_lower_extreme (hG : IsCompact G) (hne : G.Nonempty) (i₀ : I) :
    ∃ x ∈ G, (∀ y ∈ G, x i₀ ≤ y i₀) ∧ ∀ y ∈ G, ∀ z ∈ G, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      (∀ i, a * y i + b * z i ≤ x i) → y = x := by
  have top : IsLowerFace G G := ⟨hne, hG.isClosed, subset_rfl, fun _ _ _ hy _ _ _ _ _ _ _ _ => hy⟩
  have zorn := zorn_superset_nonempty {E | IsLowerFace G E} ?_ _ (top.argmin hG i₀)
  · obtain ⟨E, hsub, hE⟩ := zorn
    obtain ⟨x, hx⟩ := hE.prop.nonempty
    have const (i) : ∀ y ∈ E, ∀ z ∈ E, y i ≤ z i := fun y hy =>
      (hE.2 (hE.prop.argmin hG i) (fun _ h => h.1) hy).2
    refine ⟨x, hE.prop.subset hx, (hsub hx).2, fun y hy z hz a b ha hb hab le => ?_⟩
    have hyE := hE.prop.mem x hx y hy z hz a b ha hb hab le
    exact funext fun i => (const i y hyE x hx).antisymm (const i x hx y hyE)
  intro c hc chain ⟨E, hE⟩
  refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun F hF => (hc hF).isClosed,
    (sInter_subset_of_mem hE).trans (hc hE).subset,
    fun x hx y hy z hz a b ha hb hab le F hF => (hc hF).mem x (hx F hF) y hy z hz a b ha hb hab le⟩,
    fun _ hF => sInter_subset_of_mem hF⟩
  have : Nonempty c := ⟨⟨E, hE⟩⟩
  exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
    (fun x hx y hy => (chain.total hx hy).elim (fun h => ⟨x, hx, subset_rfl, h⟩)
      fun h => ⟨y, hy, h, subset_rfl⟩) (fun F hF => (hc hF).nonempty)
    (fun F hF => hG.of_isClosed_subset (hc hF).isClosed (hc hF).subset)
    fun F hF => (hc hF).isClosed

end ExactProducts
