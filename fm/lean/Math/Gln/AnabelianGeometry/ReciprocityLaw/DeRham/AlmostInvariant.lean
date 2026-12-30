import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Limit
open Filter Topology Module Asymptotics

variable {𝕜 ι α β E E₀ E₁ : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [NormedAddCommGroup E₁]
  [NormedSpace 𝕜 E₁]

def invariants (ρ : ι → E →L[𝕜] E) : Submodule 𝕜 E where
  carrier := {x | ∀ g, ρ g x = x}
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' _ := map_zero _
  smul_mem' c x hx g := by rw [map_smul, hx g]

def AlmostInvariant (ρ : ι → E →L[𝕜] E) (l : Filter α) (x : α → E) : Prop :=
  Tendsto (fun a : α × ι => ρ a.2 (x a.1) - x a.1) (l ×ˢ ⊤) (𝓝 0)

def IsProper (ρ : ι → E →L[𝕜] E) : Prop :=
  ∀ (U : Ultrafilter ℕ) (x : ℕ → E), x =O[U] (fun _ => (1 : ℝ)) →
    AlmostInvariant ρ (U.1 ×ˢ U.1) (fun n => x n.1 - x n.2) → ∃ y, Tendsto x U (𝓝 y)

structure IsExtension (ρ₀ : ι → E₀ →L[𝕜] E₀) (ρ : ι → E →L[𝕜] E) (ρ₁ : ι → E₁ →L[𝕜] E₁)
    (i : E₀ →L[𝕜] E) (π : E →L[𝕜] E₁) : Prop where
  left : ∀ g u, ρ g (i u) = i (ρ₀ g u)
  right : ∀ g x, ρ₁ g (π x) = π (ρ g x)
  exact : ∀ x, π x = 0 ↔ ∃ u, i u = x
  norm_le : ∃ c : ℝ, 0 < c ∧ ∀ u, ‖u‖ ≤ c * ‖i u‖
  exists_lift : ∃ c : ℝ, 0 < c ∧ ∀ z, ∃ x, π x = z ∧ ‖x‖ ≤ c * ‖z‖

variable {ρ₀ : ι → E₀ →L[𝕜] E₀} {ρ : ι → E →L[𝕜] E} {ρ₁ : ι → E₁ →L[𝕜] E₁}

theorem mem_invariants {x : E} : x ∈ invariants ρ ↔ ∀ g, ρ g x = x := Iff.rfl

namespace AlmostInvariant
variable {l : Filter α} {x y : α → E}

theorem sub (hx : AlmostInvariant ρ l x) (hy : AlmostInvariant ρ l y) :
    AlmostInvariant ρ l fun n => x n - y n := by
  have h := Tendsto.sub hx hy
  rw [sub_zero] at h
  exact h.congr fun a => by rw [map_sub, sub_sub_sub_comm]

theorem comp (hx : AlmostInvariant ρ l x) {l' : Filter β} {f : β → α} (hf : Tendsto f l' l) :
    AlmostInvariant ρ l' fun n => x (f n) :=
  (Tendsto.comp hx (hf.prodMap tendsto_id) :)

theorem map (hx : AlmostInvariant ρ l x) (π : E →L[𝕜] E₁) (h : ∀ g x, ρ₁ g (π x) = π (ρ g x)) :
    AlmostInvariant ρ₁ l fun n => π (x n) :=
  ((π.continuous.tendsto' 0 0 π.map_zero).comp hx).congr fun a => by simp [h]

theorem of_norm_le {ε : α → ℝ} (h : ∀ n g, ‖ρ g (x n) - x n‖ ≤ ε n) (hε : Tendsto ε l (𝓝 0)) :
    AlmostInvariant ρ l x :=
  squeeze_zero_norm (fun a => h a.1 a.2) (hε.comp tendsto_fst)

theorem eventually_le (hx : AlmostInvariant ρ l x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ g, ‖ρ g (x n) - x n‖ ≤ ε :=
  mem_prod_top.1 ((tendsto_zero_iff_norm_tendsto_zero.1 hx).eventually (ge_mem_nhds hε))

theorem limit_mem [l.NeBot] (hx : AlmostInvariant ρ l x) {z : E} (hz : Tendsto x l (𝓝 z)) :
    z ∈ invariants ρ := fun g =>
  sub_eq_zero.1 (tendsto_nhds_unique ((((ρ g).continuous.tendsto z).comp hz).sub hz)
    (Tendsto.comp hx (tendsto_id.prodMk (tendsto_top (f := fun _ => g))) :))

end AlmostInvariant

theorem isProper_of_closedRange [LocallyCompactSpace 𝕜] [CompleteSpace E]
    [FiniteDimensional 𝕜 (invariants ρ)] {c : ℝ} (hc : 0 < c)
    (h : ∀ x ε, (∀ g, ‖ρ g x - x‖ ≤ ε) → ∃ y : invariants ρ, ‖x - y‖ ≤ c * ε) : IsProper ρ := by
  intro U x hb hx
  have := FiniteDimensional.proper 𝕜 (invariants ρ)
  obtain ⟨R, hR⟩ := hb.bound
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨m, hm⟩ := (hx.eventually_le (ε := ε / 4 / c) (by positivity)).curry.exists
  obtain ⟨k, hk⟩ := (hm.mono fun n hn => h _ _ hn).choice
  simp only [mul_div_cancel₀ _ hc.ne', norm_one, mul_one] at hk hR
  have hkR : ∀ᶠ n in U, k n ∈ Metric.closedBall 0 (‖x m‖ + R + ε / 4) := by
    filter_upwards [hk, hR] with n h₁ h₂
    rw [mem_closedBall_zero_iff, ← Submodule.norm_coe]
    linarith [norm_le_insert (x m - x n) (k n), norm_sub_le (x m) (x n)]
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' (U.map k) hkR
  refine ⟨Metric.ball (x m - y) (ε / 2), mem_map.2 ?_, fun a ha b hb => ?_⟩
  · filter_upwards [hk, Metric.tendsto_nhds.1 (show Tendsto k U (𝓝 y) from hy) (ε / 4)
      (by positivity)] with n h₁ h₂
    rw [Subtype.dist_eq, dist_eq_norm] at h₂
    rw [Set.mem_preimage, mem_ball_iff_norm', sub_right_comm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (x m - x n) (k n) y]
  · linarith [dist_triangle_right a b (x m - y), Metric.mem_ball.1 ha, Metric.mem_ball.1 hb]

section Product
variable {κ : Type} {σ : κ → ι → E₁ →L[𝕜] E₁} (e : E ≃L[𝕜] (κ → E₁))
  (he : ∀ k g x, σ k g (e x k) = e (ρ g x) k)

include he in
theorem isProper_of_pi (h : ∀ k, IsProper (σ k)) : IsProper ρ := by
  intro U x hb hx
  let π (k : κ) : E →L[𝕜] E₁ := (ContinuousLinearMap.proj k).comp e.toContinuousLinearMap
  choose y hy using fun k => h k U (fun n => π k (x n)) (((π k).isBigO_comp _ _).trans hb)
    (by simpa only [map_sub] using hx.map (π k) (he k))
  have : Tendsto (fun n => e (x n)) U (𝓝 y) := tendsto_pi_nhds.2 hy
  exact ⟨_, ((e.symm.continuous.tendsto y).comp this).congr fun n => e.symm_apply_apply _⟩

def invariantsPi : invariants ρ ≃ₗ[𝕜] ∀ k, invariants (σ k) where
  toFun x k := ⟨e x k, fun g => by rw [he, x.2 g]⟩
  invFun y := ⟨e.symm fun k => y k, fun g => e.injective <| funext fun k => by
    simpa [← he] using (y k).2 g⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv _ := by simp
  right_inv _ := by simp

end Product

namespace IsExtension
variable {i : E₀ →L[𝕜] E} {π : E →L[𝕜] E₁} (h : IsExtension ρ₀ ρ ρ₁ i π)
include h

theorem isProper {C : ℝ} (hC : ∀ g x, ‖ρ g x‖ ≤ C * ‖x‖) (h₀ : IsProper ρ₀) (h₁ : IsProper ρ₁) :
    IsProper ρ := by
  intro U x hb hx
  obtain ⟨z, hz⟩ := h₁ U (fun n => π (x n)) ((π.isBigO_comp _ _).trans hb)
    (by simpa only [map_sub] using hx.map π h.right)
  obtain ⟨c, -, hc⟩ := h.exists_lift
  choose s hs hsc using hc
  choose u hu using fun n => (h.exact (x n - s (π (x n) - z) - s z)).1 (by simp [hs])
  have hr : Tendsto (fun n => s (π (x n) - z)) U (𝓝 0) :=
    (isBigO_of_le' _ fun n => hsc _).trans_tendsto (tendsto_sub_nhds_zero_iff.2 hz)
  have hr' : AlmostInvariant ρ U fun n => s (π (x n) - z) :=
    .of_norm_le (fun n g => norm_sub_le_of_le (hC g _) le_rfl)
      (by simpa using (hr.norm.const_mul C).add hr.norm)
  have hi : AlmostInvariant ρ (U.1 ×ˢ U.1) fun n => i (u n.1 - u n.2) := by
    convert hx.sub ((hr'.comp tendsto_fst).sub (hr'.comp tendsto_snd)) using 2
    rw [map_sub, hu, hu]
    abel
  obtain ⟨d, -, hd⟩ := h.norm_le
  obtain ⟨v, hv⟩ := h₀ U u ((isBigO_of_le' _ fun n => hd (u n)).trans <| by
      simpa only [hu] using (hb.sub (hr.isBigO_one ℝ)).sub (isBigO_const_one ℝ (s z) _))
    ((isBigO_of_le' _ fun _ => hd _).trans_tendsto (Tendsto.congr (by simp [h.left]) hi))
  exact ⟨_, ((((i.continuous.tendsto v).comp hv).add_const (s z)).add hr).congr (by simp [hu])⟩

theorem map_le : (invariants ρ).map π.toLinearMap ≤ invariants ρ₁ := by
  rintro _ ⟨x, hx, rfl⟩ g
  exact (h.right g x).trans (congrArg π (hx g))

theorem rank_eq [FiniteDimensional 𝕜 (invariants ρ₀)] [FiniteDimensional 𝕜 (invariants ρ₁)] :
    Module.rank 𝕜 (invariants ρ) =
      (finrank 𝕜 ((invariants ρ).map π.toLinearMap) + finrank 𝕜 (invariants ρ₀) : ℕ) := by
  have := Submodule.finiteDimensional_of_le h.map_le
  obtain ⟨d, -, hd⟩ := h.norm_le
  have hi : Function.Injective i :=
    (injective_iff_map_eq_zero i).2 fun u hu => by simpa [hu] using hd u
  let f : invariants ρ₀ →ₗ[𝕜] invariants ρ :=
    i.toLinearMap.restrict fun u hu g => (h.left g u).trans (congrArg i (hu g))
  have hf : (π.toLinearMap.domRestrict (invariants ρ)).ker = f.range := by
    ext ⟨x, hx⟩
    refine (h.exact x).trans ⟨?_, fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩⟩
    rintro ⟨u, rfl⟩
    exact ⟨⟨u, fun g => hi ((h.left g u).symm.trans (hx g))⟩, rfl⟩
  rw [← (π.toLinearMap.domRestrict (invariants ρ)).rank_range_add_rank_ker, hf,
    rank_range_of_injective f fun u v huv => Subtype.ext (hi (congrArg Subtype.val huv)),
    LinearMap.range_domRestrict, Nat.cast_add, finrank_eq_rank, finrank_eq_rank]

end IsExtension

theorem IsProper.exists_finrank_le [CompleteSpace 𝕜] [FiniteDimensional 𝕜 (invariants ρ)]
    (h : IsProper ρ) (σ : ℕ → ι → E →L[𝕜] E) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hσ : ∀ n g x, ‖ρ g x - σ n g x‖ ≤ ε n * ‖x‖) :
    ∃ n, finrank 𝕜 (invariants (σ n)) ≤ finrank 𝕜 (invariants ρ) := by
  by_contra! hlt
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let K : Submodule 𝕜 (invariants ρ) :=
    { carrier := {y | ∃ x : ∀ n, invariants (σ n), Tendsto (fun n => (x n : E)) U (𝓝 y)}
      add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, hx.add hy⟩
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      smul_mem' := fun c _ ⟨x, hx⟩ => ⟨c • x, hx.const_smul c⟩ }
  let b := finBasis 𝕜 K
  choose v hv using fun k => (b k).2
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have (n : ℕ) := riesz_lemma_of_norm_lt hc (lt_add_one _)
    (Submodule.closed_of_finiteDimensional (b.constr 𝕜 fun k => v k n).range) (by
      by_contra! hs
      exact (hlt n).not_ge ((LinearMap.finrank_le_finrank_of_surjective hs).trans K.finrank_le))
  choose x hxR hx using this
  have hinv : AlmostInvariant ρ U fun n => (x n : E) := by
    refine .of_norm_le (ε := fun n => |ε n| * (‖c‖ + 1)) (fun n g => ?_)
      (by simpa using (hε.mono_left hU).abs.mul_const (‖c‖ + 1))
    have := hσ n g (x n)
    rw [(x n).2 g] at this
    exact this.trans (mul_le_mul (le_abs_self _) (hxR n) (norm_nonneg _) (abs_nonneg _))
  obtain ⟨y, hy⟩ := h U (fun n => x n) (isBigO_of_le' (c := ‖c‖ + 1) _ (by simpa using hxR))
    ((hinv.comp tendsto_fst).sub (hinv.comp tendsto_snd))
  let z : K := ⟨⟨y, hinv.limit_mem hy⟩, x, hy⟩
  have hz : Tendsto (fun n => (b.constr 𝕜 (fun k => v k n) z).1) U (𝓝 y) := by
    have hy : y = (∑ k, b.repr z k • b k).1.1 := by rw [b.sum_repr]
    rw [hy]
    simpa only [Basis.constr_apply_fintype, Basis.equivFun_apply, Submodule.coe_sum,
      Submodule.coe_smul] using tendsto_finsetSum _ fun k _ => (hv k).const_smul (b.repr z k)
  have := ge_of_tendsto' (hy.sub hz).norm fun n => hx n _ ⟨z, rfl⟩
  norm_num at this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Limit
