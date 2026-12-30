import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.Density
open Filter Topology Asymptotics

variable {ι κ : Type*} (N : ι → ℕ) (S : Set ι)

def count (x : ℕ) : ℝ := {a ∈ S | N a ≤ x}.ncard

def series (s : ℝ) : ℝ := ∑' a : S, (N a : ℝ) ^ (-s)

structure Converges : Prop where
  pos : ∀ a ∈ S, 0 < N a
  summable : ∀ s : ℝ, 1 < s → Summable fun a : S => (N a : ℝ) ^ (-s)

theorem count_nonneg (x : ℕ) : 0 ≤ count N S x := Nat.cast_nonneg _

@[simp] theorem abs_count (x : ℕ) : |count N S x| = count N S x := abs_of_nonneg (count_nonneg ..)

@[simp] theorem abs_series (s : ℝ) : |series N S s| = series N S s :=
  abs_of_nonneg (tsum_nonneg fun _ => by positivity)

variable {N S} in
theorem Converges.tendsto_atTop (h : Converges N S) (hS : ¬ Summable fun a : S => (N a : ℝ)⁻¹) :
    Tendsto (series N S) (𝓝[>] 1) atTop := by
  refine Filter.tendsto_atTop.2 fun b => ?_
  obtain ⟨t, ht⟩ : ∃ t : Finset S, b < ∑ a ∈ t, (N a : ℝ) ^ (-1 : ℝ) := by
    contrapose! hS
    exact summable_of_sum_le (c := b) (fun a => by positivity) (by simpa [Real.rpow_neg_one] using hS)
  have hc : Continuous fun s : ℝ => ∑ a ∈ t, (N a : ℝ) ^ (-s) :=
    continuous_finsetSum _ fun a _ =>
      (Real.continuous_const_rpow (by exact_mod_cast (h.pos a a.2).ne')).comp continuous_neg
  filter_upwards [nhdsWithin_le_nhds ((hc.tendsto 1).eventually_const_lt ht), self_mem_nhdsWithin]
    with s hs h1
  exact hs.le.trans ((h.summable s h1).sum_le_tsum t fun _ _ => by positivity)

variable [Northcott N]

theorem finite_below (x : ℕ) : {a ∈ S | N a ≤ x}.Finite :=
  (Northcott.finite_le (h := N) x).subset fun _ h => h.2

theorem count_mono {S T : Set ι} (h : S ⊆ T) {x y : ℕ} (hx : x ≤ y) : count N S x ≤ count N T y :=
  Nat.cast_le.2 (Set.ncard_le_ncard (fun _ ha => ⟨h ha.1, ha.2.trans hx⟩) (finite_below ..))

theorem count_add_count_compl (x : ℕ) : count N S x + count N Sᶜ x = count N .univ x := by
  have hd : Disjoint {a ∈ S | N a ≤ x} {a ∈ Sᶜ | N a ≤ x} :=
    Set.disjoint_left.2 fun _ h h' => h'.1 h.1
  unfold count
  rw [← Nat.cast_add, ← Set.ncard_union_eq hd (finite_below ..) (finite_below ..)]
  congr 2
  ext a
  by_cases h : a ∈ S <;> simp [h]

def below (x : ℕ) : Finset S :=
  ((Northcott.finite_le (h := N) x).preimage Subtype.val_injective.injOn).toFinset

@[simp] theorem mem_below {x : ℕ} {a : S} : a ∈ below N S x ↔ N a ≤ x := by simp [below]

theorem card_below (x : ℕ) : ((below N S x).card : ℝ) = count N S x := by
  rw [count, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 2
  ext a
  simp [and_comm]

theorem sum_below (f : ℕ → ℝ) (x : ℕ) : ∑ a ∈ below N S x, f (N a) =
    count N S x * f x + ∑ y ∈ .range x, count N S y * (f y - f (y + 1)) := by
  induction x with
  | zero =>
    rw [Finset.sum_congr rfl (g := fun _ => f 0) (by simp +contextual)]
    simp [card_below]
  | succ x ih =>
    have h : ∑ a ∈ below N S x, (f (N a) - f (x + 1)) =
        ∑ a ∈ below N S (x + 1), (f (N a) - f (x + 1)) := by
      refine Finset.sum_subset (fun a => by simp only [mem_below]; omega) fun a h h' => ?_
      rw [mem_below] at h h'
      rw [show N a = x + 1 by omega, sub_self]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_below] at h
    rw [Finset.sum_range_succ]
    linarith

variable {N S} {M : κ → ℕ} {T : Set κ}

theorem exists_count_le {c : ℝ} (hc : 0 ≤ c) (h : IsBigOWith c atTop (count N S) (count M T)) :
    ∃ d, ∀ x, count N S x ≤ c * count M T x + d := by
  obtain ⟨y, hy⟩ := eventually_atTop.1 h.bound
  refine ⟨count N S y, fun x => ?_⟩
  rcases le_total x y with hx | hx
  · exact le_add_of_nonneg_of_le (mul_nonneg hc (count_nonneg ..)) (count_mono N le_rfl hx)
  · exact le_add_of_le_of_nonneg (by simpa using hy x hx) (count_nonneg ..)

theorem exists_count_le_of_cofinite {S' : Set ι} (h : ∀ᶠ a in cofinite, a ∈ S → a ∈ S') :
    ∃ d, ∀ x, count N S x ≤ count N S' x + d := by
  refine ⟨{a | ¬ (a ∈ S → a ∈ S')}.ncard, fun x => ?_⟩
  rw [count, count, ← Nat.cast_add, Nat.cast_le]
  refine (Set.ncard_le_ncard (fun a ha => ?_) ((finite_below N S' x).union
    (eventually_cofinite.1 h))).trans (Set.ncard_union_le ..)
  by_cases h' : a ∈ S'
  exacts [.inl ⟨h', ha.2⟩, .inr fun k => h' (k ha.1)]

variable [Northcott M]

theorem count_le_mul_count (f : ι → κ) (n : ℕ) (hf : Set.MapsTo f S T) (hN : ∀ a, M (f a) ≤ N a)
    (hn : ∀ (a : ι) (t : Finset ι), (∀ b ∈ t, f b = f a) → t.card ≤ n) (x : ℕ) :
    count N S x ≤ n * count M T x := by
  classical
  rw [count, count, ← Nat.cast_mul, Nat.cast_le, Set.ncard_eq_toFinset_card _ (finite_below ..),
    Set.ncard_eq_toFinset_card _ (finite_below ..)]
  refine (Finset.card_le_mul_card_image (f := f) _ n ?_).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  · exact Finset.forall_mem_image.2 fun a _ => hn a _ fun b hb => (Finset.mem_filter.1 hb).2
  · refine Finset.image_subset_iff.2 fun a ha => ?_
    rw [Set.Finite.mem_toFinset] at ha ⊢
    exact ⟨hf ha.1, (hN a).trans ha.2⟩

theorem sum_below_le {c d : ℝ} (h : ∀ x, count N S x ≤ c * count M T x + d) {f : ℕ → ℝ}
    (hf : Antitone f) (h0 : ∀ x, 0 ≤ f x) (x : ℕ) :
    ∑ a ∈ below N S x, f (N a) ≤ c * ∑ b ∈ below M T x, f (M b) + d * f 0 := by
  have h1 := mul_le_mul_of_nonneg_right (h x) (h0 x)
  have h2 := Finset.sum_le_sum (s := .range x) fun y _ =>
    mul_le_mul_of_nonneg_right (h y) (sub_nonneg.2 (hf (y.le_add_right 1)))
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    Finset.sum_range_sub'] at h2
  rw [sum_below, sum_below]
  linarith

variable (hT : Converges M T) (hS : ∀ a ∈ S, 0 < N a)
include hT hS

theorem Converges.sum_le {c d : ℝ} (hc : 0 ≤ c) (h : ∀ x, count N S x ≤ c * count M T x + d)
    {s : ℝ} (hs : 1 < s) (t : Finset S) : ∑ a ∈ t, (N a : ℝ) ^ (-s) ≤ c * series M T s + d := by
  have key := sum_below_le h (f := fun n => ((max n 1 : ℕ) : ℝ) ^ (-s))
    (fun m n hmn => Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith))
    (fun _ => by positivity) (t.sup fun a => N a)
  have hN (a : S) : max (N a) 1 = N a := max_eq_left (hS a a.2)
  have hM (b : T) : max (M b) 1 = M b := max_eq_left (hT.pos b b.2)
  simp only [hN, hM, Nat.zero_max, Nat.cast_one, Real.one_rpow, mul_one] at key
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => by positivity).trans
    (key.trans ?_)
  · exact (mem_below N S).2 (Finset.le_sup (f := fun a : S => N a) ha)
  · gcongr
    exact (hT.summable s hs).sum_le_tsum _ fun _ _ => by positivity

theorem Converges.series_le {c d : ℝ} (hc : 0 ≤ c) (h : ∀ x, count N S x ≤ c * count M T x + d) :
    ∀ᶠ s in 𝓝[>] 1, series N S s ≤ c * series M T s + d := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact Real.tsum_le_of_sum_le (fun _ => by positivity) (hT.sum_le hS hc h hs)

theorem Converges.of_isBigO (h : count N S =O[atTop] count M T) : Converges N S := by
  obtain ⟨c, hc, h⟩ := h.exists_nonneg
  obtain ⟨d, hd⟩ := exists_count_le hc h
  exact ⟨hS, fun s hs => summable_of_sum_le (fun _ => by positivity) (hT.sum_le hS hc hd hs)⟩

theorem Converges.tendsto_of_isBigO (h : count N S =O[atTop] count M T)
    (hd : Tendsto (series N S) (𝓝[>] 1) atTop) : Tendsto (series M T) (𝓝[>] 1) atTop := by
  obtain ⟨c, hc, h⟩ := h.exists_pos
  obtain ⟨d, h⟩ := exists_count_le hc.le h
  exact (tendsto_const_mul_atTop_of_pos hc).1
    (Tendsto.atTop_of_add_const d (tendsto_atTop_mono' _ (hT.series_le hS hc.le h) hd))

variable (hd : Tendsto (series M T) (𝓝[>] 1) atTop)
include hd

theorem Converges.isBigOWith {c : ℝ} (hc : 0 < c) (h : IsBigOWith c atTop (count N S) (count M T)) :
    IsBigOWith (c + c) (𝓝[>] 1) (series N S) (series M T) := by
  obtain ⟨d, h⟩ := exists_count_le hc.le h
  refine .of_bound ?_
  filter_upwards [hT.series_le hS hc.le h, (hd.const_mul_atTop hc).eventually_ge_atTop d] with s _ _
  simp only [Real.norm_eq_abs, abs_series]
  linarith

theorem Converges.isBigO (h : count N S =O[atTop] count M T) :
    series N S =O[𝓝[>] 1] series M T :=
  let ⟨_, hc, h⟩ := h.exists_pos
  (hT.isBigOWith hS hd hc h).isBigO

theorem Converges.isLittleO (h : count N S =o[atTop] count M T) :
    series N S =o[𝓝[>] 1] series M T :=
  .of_isBigOWith fun c hc => add_halves c ▸ hT.isBigOWith hS hd (half_pos hc) (h.def' (half_pos hc))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.Density
