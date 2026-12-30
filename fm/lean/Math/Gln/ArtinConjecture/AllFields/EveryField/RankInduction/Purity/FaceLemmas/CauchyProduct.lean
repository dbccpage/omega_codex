import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.PatchedElements
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.SeriesContinuity
open IsLocalRing Filter MC
open Pat (StageIndex₂ StageUltrafilter₃)
open Sh (StageRingProduct FactorsThroughGerm)
variable {A B G K : Type} [CommRing A] [CommRing B] [CommGroup G] [TopologicalSpace G] {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* B}

variable (x) in
structure IsPt : Prop where
  surj : Function.Surjective x
  congr : ∀ {a b : StageRingProduct R}, (∀ᶠ i in StageUltrafilter₃, a i = b i) → x a = x b
  sum : ∀ {X : Type} [Nonempty X] (J : Ideal B) (t : StageIndex₂ → Finset X) (f : ∀ i : StageIndex₂, X → R i.1),
    (∀ s : StageIndex₂ → X, (∀ᶠ i in StageUltrafilter₃, s i ∈ t i) → (x fun i => f i (s i)) ∈ J) → (x fun i => ∑ a ∈ t i, f i a) ∈ J

theorem isPt [IsLocalRing A] [IsNoetherianRing A] {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x) {q : A →+* B} (su : Function.Surjective q) : IsPt (q.comp x) := by
  have cg {a b : StageRingProduct R} (h : ∀ᶠ i in StageUltrafilter₃, a i = b i) : x a = x b := by
    rw [← sub_eq_zero, ← map_sub]; exact (Sh.Kunneth₂.exists_adic l).choose_spec.ae _ (h.mono fun _ => sub_eq_zero.2)
  refine ⟨su.comp l.surj, fun h => congrArg q (cg h), fun {X} _ J t f h => ?_⟩
  obtain ⟨r, z, mem, sp⟩ := l.exists_gen (𝔟 := J.comap q) (X := fun _ => X) (f := fun i a => if a ∈ t i then f i a else 0) fun s => by
    obtain m | m := StageUltrafilter₃.em fun i => s i ∈ t i
    · rw [cg (b := fun i => f i (s i)) (m.mono fun _ m => if_pos m)]; exact h s m
    · rw [cg (a := fun i => if s i ∈ t i then f i (s i) else 0) (b := 0) (m.mono fun _ m => if_neg m), map_zero]; exact zero_mem _
  have m (i) : ∑ a ∈ t i, f i a ∈ Ideal.span (.range (z · i)) := sum_mem fun a m => by simpa only [if_pos m] using sp i a
  choose w hw using fun i => Ideal.mem_span_range_iff_exists_fun.1 (m i)
  rw [show (fun i => ∑ a ∈ t i, f i a) = ∑ k, (w · k) * z k by ext; simp [hw], map_sum]
  exact sum_mem fun k _ => by rw [map_mul]; exact J.mul_mem_left _ (mem k)

theorem IsPt.expand (pt : IsPt x) (t : StageIndex₂ → Finset ℕ) (α β : ∀ i : StageIndex₂, ℕ → R i.1) {r} (d : Fin r → ℕ → StageRingProduct R) (γ : Fin r → StageRingProduct R)
    (h : ∀ s : StageIndex₂ → ℕ, (x fun i => β i (s i)) = ∑ a, (x fun i => d a (s i) i) * x (γ a)) :
    ∑ a, (x fun i => ∑ s ∈ t i, d a s i * α i s) * x (γ a) = x fun i => ∑ s ∈ t i, α i s * β i s := by
  simp only [← map_mul, ← map_sum] at h ⊢
  rw [← sub_eq_zero, ← map_sub]
  refine .trans (congrArg x (funext fun i => ?_)) (Ideal.mem_bot.1 (pt.sum ⊥ t (fun i s => α i s * (∑ a, d a s i * γ a i - β i s)) fun s _ => ?_))
  · simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; simp only [mul_assoc, mul_left_comm]
  · have : x ((fun i => α i (s i)) * (∑ a, (fun i => d a (s i) i) * γ a - fun i => β i (s i))) = 0 := by rw [map_mul, map_sub, h, sub_self, mul_zero]
    exact Ideal.mem_bot.2 (.trans (congrArg x (by ext; simp)) this)

variable [ArtinSoluble.CA.IsCNL B] (U : OpenSubgroup G)

variable (x) in
structure Reads (α : G → ℤ → StageRingProduct R) (θ : 𝔸 B G) : Prop where
  eq : ∀ g k, co θ U g k = x (α g k)
  tail : ∀ e : ℕ, ∃ N : ℕ, ∀ g (k : StageIndex₂ → ℤ), (∀ i, k i + N < 0) → (x fun i => α g (k i) i) ∈ maximalIdeal B ^ e

variable {U} in
theorem Reads.pick (pt : IsPt x) {α θ} (h : Reads x U α θ) (e : ℕ) :
    ∃ N : ℕ, ∀ g (k : StageIndex₂ → ℤ), (x fun i => α g (k i) i) ∈ maximalIdeal B ^ e ∨ ∀ᶠ i in StageUltrafilter₃, ¬ k i + N < 0 :=
  (h.tail e).imp fun N h g k => (StageUltrafilter₃.em _).imp_left fun l => by
    rw [pt.congr (b := fun i => α g (min (k i) (-N - 1)) i) (l.mono fun i l => by rw [min_eq_left (by omega)])]
    exact h g _ (by omega)

variable [Finite (G ⧸ U.toSubgroup)]

def box (N : ℕ) : Finset (G × ℤ) := (Set.finite_range fun q : G ⧸ U.toSubgroup => q.out).toFinset ×ˢ Finset.Icc (-N : ℤ) N

theorem co_tail (θ : 𝔸 B G) (e : ℕ) : ∃ N : ℕ, ∀ g (k : ℤ), k + N < 0 → co θ U g k ∈ maximalIdeal B ^ e := by
  obtain ⟨a, h⟩ := eventually_atBot.1 (eventually_all.2 fun q : G ⧸ U.toSubgroup => 𝕆.exists_iff.1 ⟨(ArtinSoluble.Iwasawa.proj U θ).coeff q, fun _ => rfl⟩ e)
  exact ⟨a.natAbs, fun g k l => h k (by omega) g⟩

theorem co_mul (θ μ : 𝔸 B G) (g k) (e : ℕ) : ∀ᶠ L in atTop, Ideal.Quotient.mk (maximalIdeal B ^ e) (co (θ * μ) U g k) =
    ∑ z ∈ box U L, Ideal.Quotient.mk _ (co θ U (g / z.1) (k - z.2)) * Ideal.Quotient.mk _ (co μ U z.1 z.2) := by
  obtain ⟨M, h⟩ := co_tail U θ e
  obtain ⟨M', h'⟩ := co_tail U μ e
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  filter_upwards [eventually_ge_atTop (M + M' + k.natAbs)] with L l
  rw [box, Finset.sum_product, Set.Finite.toFinset_range, Finset.sum_image (ι := G) (κ := G ⧸ U.toSubgroup) (g := fun q => q.out) Quotient.out_injective.injOn, co, map_mul, MonoidAlgebra.coeff_mul_apply_right,
    Finsupp.sum_fintype _ _ fun _ => mul_zero _]
  refine (congrArg _ (map_sum (𝕆.isLinear_coeff (R := B) k).mk' _ _)).trans ((map_sum ..).trans (Finset.sum_congr rfl fun q _ => ?_))
  have := Ideal.Quotient.eq.2 (𝕆.coeff_mul (a := -L) (b := k - L) (fun i _ => h' q.out i (by omega)) (fun i _ => h (g / q.out) i (by omega)) k)
  simp only [co, IsLinearMap.mk'_apply, div_eq_mul_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', sub_sub_cancel] at this ⊢
  rw [mul_comm, this, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm, map_mul]

variable {U} in
theorem IsPt.cauchy (pt : IsPt x) {υ α β θ μ μ'} (r₀ : Reads x U υ θ) (r₁ : Reads x U α μ) (r₂ : Reads x U β μ') {N : StageIndex₂ → ℕ} (hN : ∀ i, i.1 ≤ N i) (g k) :
    (x fun i => ∑ z ∈ box U (N i) ×ˢ box U (N i), υ (g / (z.1.1 * z.2.1)) (k - (z.1.2 + z.2.2)) i * α z.1.1 z.1.2 i * β z.2.1 z.2.2 i) = co (θ * μ * μ') U g k := by
  let f (z : (G × ℤ) × G × ℤ) : StageRingProduct R := υ (g / (z.1.1 * z.2.1)) (k - (z.1.2 + z.2.2)) * α z.1.1 z.1.2 * β z.2.1 z.2.2
  change (x fun i => ∑ z ∈ _, f z i) = _
  refine BoundaryRing₂.sep fun I e le => Ideal.Quotient.eq.2 (le (Ideal.Quotient.eq.1 ?_))
  obtain ⟨M₀, h₀⟩ := r₀.pick pt e
  obtain ⟨M₁, h₁⟩ := r₁.pick pt e
  obtain ⟨M₂, h₂⟩ := r₂.pick pt e
  have big := eventually_ge_atTop (M₀ + M₁ + M₂ + k.natAbs)
  obtain ⟨L', l', e'⟩ := (big.and (co_mul U (θ * μ) μ' g k e)).exists
  obtain ⟨L, l, e₁⟩ := (big.and ((box U L').eventually_all.2 fun z _ => co_mul U θ μ (g / z.1) (k - z.2) e)).exists
  trans Ideal.Quotient.mk _ (x (∑ z ∈ box U L ×ˢ box U L', f z))
  · have ev : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, L + L' ≤ i.1 := show ∀ᶠ j : ℕ in ArtinSoluble.NatHyperfilter, ∀ᶠ _ : ℕ in ArtinSoluble.NatHyperfilter, L + L' ≤ j from
      Nat.hyperfilter_le_atTop ((eventually_ge_atTop _).mono fun _ l => .of_forall fun _ => l)
    have mono {a b} (l : a ≤ b) : box U a ⊆ box U b := Finset.product_subset_product_right (Finset.Icc_subset_Icc (by omega) (by omega))
    rw [Ideal.Quotient.eq, ← map_sub, pt.congr (b := fun i => ∑ z ∈ box U (N i) ×ˢ box U (N i) \ box U L ×ˢ box U L', f z i) (ev.mono fun i l => by
      have := hN i
      rw [Finset.sum_sdiff_eq_sub (Finset.product_subset_product (mono (by omega)) (mono (by omega))), Pi.sub_apply, Finset.sum_apply])]
    refine pt.sum _ _ _ fun s m => ?_
    simp only [box, Finset.mem_sdiff, Finset.mem_product, Set.Finite.mem_toFinset, Finset.mem_Icc, Set.mem_range] at m
    obtain ⟨a, ea⟩ := Ultrafilter.eventually_exists_iff.1 (m.mono fun _ m => m.1.1.1)
    obtain ⟨b, eb⟩ := Ultrafilter.eventually_exists_iff.1 (m.mono fun _ m => m.1.2.1)
    rw [pt.congr (b := (fun i => υ (g / (a.out * b.out)) (k - ((s i).1.2 + (s i).2.2)) i) * (fun i => α a.out (s i).1.2 i) * fun i => β b.out (s i).2.2 i)
      ((ea.and eb).mono fun i e => by rw [e.1, e.2]; rfl), map_mul, map_mul]
    refine (h₀ _ _).elim (fun h => Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)) fun n₀ => (h₁ _ _).elim (fun h => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
      fun n₁ => (h₂ _ _).elim (Ideal.mul_mem_left _ _) fun n₂ => ?_
    obtain ⟨i, ⟨⟨⟨a, -⟩, b, -⟩, m⟩, n₀, n₁, n₂⟩ := (m.and (n₀.and (n₁.and n₂))).exists
    exact (m ⟨⟨a, by omega⟩, b, by omega⟩).elim
  · rw [e', map_sum, map_sum, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun z m => ?_
    rw [e₁ z m, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by simp only [f, map_mul, r₀.eq, r₁.eq, r₂.eq, div_mul_eq_div_div_swap, sub_add_eq_sub_sub_swap]

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.SeriesContinuity
