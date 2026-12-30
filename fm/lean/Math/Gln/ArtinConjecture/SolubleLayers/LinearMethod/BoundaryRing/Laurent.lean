import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.HolomorphicFunctions
open Filter Topology IsUltrametricDist
noncomputable section
namespace ArtinSoluble.L.Laurent
variable {ι κ X C : Type} [NormedField C]

theorem exists_norm_btwn (p : ℕ) [hp : Fact p.Prime] (C : Type) [NormedField C] [NormedAlgebra ℚ_[p] C] [IsAlgClosed C]
    {a b : ℝ} (h0 : 0 < b) (h : a < b) : ∃ x : C, x ≠ 0 ∧ a < ‖x‖ ∧ ‖x‖ < b := by
  obtain ⟨c, hc, hb⟩ := exists_between (max_lt h0 h)
  obtain ⟨c0, ac⟩ := max_lt_iff.1 hc
  have p1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p : ℝ) ((one_lt_div c0).2 hb)
  obtain ⟨k, k1, k2⟩ := exists_mem_Ico_zpow (pow_pos c0 n) p1
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ_[p] C ((p : ℚ_[p])⁻¹ ^ (k + 1))) (n := n)
    (Nat.pos_of_ne_zero (by rintro rfl; linarith))
  have e : ‖x‖ ^ n = (p : ℝ) ^ (k + 1) := by rw [← norm_pow, hx, norm_algebraMap', norm_zpow, norm_inv, Padic.norm_p, inv_inv]
  have cx : c < ‖x‖ := lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (e ▸ k2)
  refine ⟨x, norm_pos_iff.1 (c0.trans cx), ac.trans cx, lt_of_pow_lt_pow_left₀ n h0.le ?_⟩
  rw [div_pow, lt_div_iff₀ (pow_pos c0 n)] at hn
  rw [e, zpow_add_one₀ (by positivity)]
  nlinarith

variable (C) in
def normFromBelowFilter (r : ℝ) : Filter C := comap (‖·‖) (𝓝[<] r)

theorem rim_hasBasis_annuli (r : ℝ) : (normFromBelowFilter C r).HasBasis (· < r) fun a => {x | a < ‖x‖ ∧ ‖x‖ < r} := (nhdsLT_basis r).comap _

theorem tendsto_norm_rim (r : ℝ) : Tendsto (‖·‖) (normFromBelowFilter C r) (𝓝 r) := tendsto_comap.mono_right nhdsWithin_le_nhds

theorem rim_neBot_of_pos (p : ℕ) [Fact p.Prime] (C : Type) [NormedField C] [NormedAlgebra ℚ_[p] C] [IsAlgClosed C] {r : ℝ}
    (h : 0 < r) : (normFromBelowFilter C r).NeBot := (rim_hasBasis_annuli r).neBot_iff.2 fun k => (exists_norm_btwn p C h k).imp fun _ h => h.2

def Rot (U : Set X) (e : ι → X → C) : Prop :=
  ∀ m n, m ≠ n → ∃ u : ι → C, (∀ k, ‖u k‖ ≤ 1) ∧ ‖u m - u n‖ = 1 ∧ ∀ x ∈ U, ∃ y ∈ U, ∀ k, e k y = u k * e k x

theorem Rot.comp {U : Set X} {e : ι → X → C} (h : Rot U e) {j : κ → ι} (hj : j.Injective) : Rot U fun k => e (j k) :=
  fun _ _ k => let ⟨u, a, b, c⟩ := h _ _ (hj.ne k)
    ⟨u ∘ j, fun _ => a _, b, fun x hx => (c x hx).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩

theorem small {f : ι → C} {s : C} (h : HasSum f s) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in cofinite, ‖f i‖ ≤ ε :=
  (tendsto_zero_iff_norm_tendsto_zero.1 h.summable.tendsto_cofinite_zero).eventually_le_const hε

variable (C) in
def pows : Submonoid (C → C) := .powers fun x => x

variable (C) in
def laurentMonomials : Submonoid (C → C) where
  carrier := {f | ∃ m : ℤ, ∀ x ≠ 0, f x = x ^ m}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := fun ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n, fun x hx => by simp [h x hx, k x hx, zpow_add₀ hx]⟩

theorem unif_id {U : Set C} : UnifLim (pows C) U fun x => x := .of_mem (Submonoid.mem_powers _)

theorem unif_zpow {U : Set C} (m : ℤ) : UnifLim (laurentMonomials C) U fun x => x ^ m := .of_mem ⟨m, fun _ _ => rfl⟩

theorem bdd_pows {U : Set C} {r : ℝ} (h : ∀ x ∈ U, ‖x‖ ≤ r) : UnifLim.Bdd (pows C) U := by
  rintro _ ⟨n, rfl⟩
  exact ⟨r ^ n, fun x hx => by simpa using pow_le_pow_left₀ (norm_nonneg _) (h x hx) n⟩

theorem bdd_laurentMonomials {U : Set C} {s r : ℝ} (h0 : 0 < s) (h : ∀ x ∈ U, s ≤ ‖x‖ ∧ ‖x‖ ≤ r) : UnifLim.Bdd (laurentMonomials C) U := by
  rintro f ⟨n, hn⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := s) (b := r)).exists_bound_of_continuousOn
    (continuousOn_id.zpow₀ n fun x hx => .inl (h0.trans_le hx.1).ne')
  exact ⟨B, fun x hx => by simpa [hn x (norm_pos_iff.1 (h0.trans_le (h x hx).1))] using hB _ (h x hx)⟩

def Round (U : Set C) : Prop := ∀ x ∈ U, ∀ y, ‖y‖ = ‖x‖ → y ∈ U

theorem round (P : ℝ → Prop) : Round {x : C | P ‖x‖} := fun _ h y e => show P ‖y‖ from e ▸ h

variable [IsUltrametricDist C]

theorem add_le {a b : C} {M : ℝ} (h : ‖a‖ ≤ M) (k : ‖b‖ ≤ M) : ‖a + b‖ ≤ M := (norm_add_le_max a b).trans (max_le h k)

theorem sub_le {a b : C} {M : ℝ} (h : ‖a‖ ≤ M) (k : ‖b‖ ≤ M) : ‖a - b‖ ≤ M :=
  sub_eq_add_neg a b ▸ add_le h (by rwa [norm_neg])

theorem eq_of_lt {a b : C} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

theorem sum_le {f : ι → C} {s : C} (h : HasSum f s) {M : ℝ} (h0 : 0 ≤ M) (k : ∀ i, ‖f i‖ ≤ M) : ‖s‖ ≤ M :=
  h.tsum_eq ▸ norm_tsum_le_of_forall_le_of_nonneg h0 k

theorem summable [CompleteSpace C] {f : ι → C} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ‖f i‖ ≤ ε) : Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Metric.nhds_basis_closedBall.tendsto_right_iff.2 (by simpa using h))

namespace Rot
variable {U : Set X} {e : ι → X → C} (h : Rot U e) {a b : ι → C} {f g : X → C} {M : ℝ} {x : X}
include h

theorem cauchy (ha : ∀ x ∈ U, HasSum (fun m => a m * e m x) (f x)) (hM : ∀ x ∈ U, ‖f x‖ ≤ M) (m : ι) (hx : x ∈ U) :
    ‖a m * e m x‖ ≤ M := by
  classical
  have key (s : Finset ι) : ∃ b : ι → C, (∀ k, ‖b k‖ ≤ ‖a k‖) ∧ ‖b m‖ = ‖a m‖ ∧ (∀ k ∈ s, k ≠ m → b k = 0) ∧
      ∀ x ∈ U, ∃ v, HasSum (fun m => b m * e m x) v ∧ ‖v‖ ≤ M := by
    induction s using Finset.induction with
    | empty => exact ⟨a, by simp, rfl, by simp, fun x hx => ⟨_, ha x hx, hM x hx⟩⟩
    | insert n s _ ih =>
      obtain ⟨b, b1, b2, b3, b4⟩ := ih
      obtain rfl | ne := eq_or_ne m n
      · exact ⟨b, b1, b2, by simpa using b3, b4⟩
      obtain ⟨u, u1, u2, u3⟩ := h m n ne
      refine ⟨fun k => b k * (u k - u n), fun k => by simpa using norm_mul_le_of_le (b1 k) (sub_le (u1 k) (u1 n)),
        by simp [u2, b2], by simp +contextual [b3], fun x hx => ?_⟩
      obtain ⟨y, hy, k⟩ := u3 x hx
      obtain ⟨⟨v, v1, v2⟩, w, w1, w2⟩ := And.intro (b4 y hy) (b4 x hx)
      exact ⟨_, (v1.sub (w1.mul_left (u n))).congr_fun fun i => by rw [k]; ring,
        sub_le v2 (by simpa using norm_mul_le_of_le (u1 n) w2)⟩
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  have h0 := ((norm_nonneg _).trans (hM x hx)).trans_lt hε
  have hs := eventually_cofinite.1 (small (ha x hx) h0)
  obtain ⟨b, b1, b2, b3, b4⟩ := key hs.toFinset
  obtain ⟨v, v1, v2⟩ := b4 x hx
  have := sub_le (v2.trans hε.le) (sum_le (hasSum_ite_sub_hasSum v1 m) h0.le fun i => by
    split_ifs with hi
    · simpa using h0.le
    by_cases k : ‖a i * e i x‖ ≤ ε
    · exact le_trans (by rw [norm_mul, norm_mul]; gcongr; exact b1 i) k
    · simpa [b3 i (hs.mem_toFinset.2 k) hi] using h0.le)
  simpa [b2] using this

theorem cauchy_sub (ha : ∀ x ∈ U, HasSum (fun m => a m * e m x) (f x)) (hb : ∀ x ∈ U, HasSum (fun m => b m * e m x) (g x))
    (hM : ∀ x ∈ U, ‖f x - g x‖ ≤ M) (m : ι) (hx : x ∈ U) : ‖(a m - b m) * e m x‖ ≤ M :=
  h.cauchy (a := a - b) (fun x hx => by simpa [sub_mul] using (ha x hx).sub (hb x hx)) hM m hx

theorem unique (ne : ∀ m, ∃ x ∈ U, e m x ≠ 0) (ha : ∀ x ∈ U, HasSum (fun m => a m * e m x) (f x))
    (hb : ∀ x ∈ U, HasSum (fun m => b m * e m x) (f x)) : a = b := funext fun m => by
  obtain ⟨x, hx, ne⟩ := ne m
  simpa [ne, sub_eq_zero] using norm_le_zero_iff.1 (h.cauchy_sub ha hb (by simp) m hx)

omit h [IsUltrametricDist C] in
theorem of_comb {N : Submonoid (X → C)} (hN : ∀ g ∈ N, ∃ m, ∀ x ∈ U, g x = e m x) (hg : IsComb N g) :
    ∃ a : ι → C, (∀ᶠ m in cofinite, a m = 0) ∧ ∀ x ∈ U, HasSum (fun m => a m * e m x) (g x) := by
  classical
  induction hg with
  | single k v =>
    obtain ⟨m, hm⟩ := hN _ k
    exact ⟨fun k => if k = m then v else 0, (eventually_cofinite_ne m).mono fun _ h => if_neg h,
      fun x hx => (hasSum_ite_eq m _).congr_fun fun k => by by_cases e : k = m <;> simp [e, hm x hx, mul_comm]⟩
  | add _ _ a b =>
    obtain ⟨⟨a, a0, ha⟩, b, b0, hb⟩ := And.intro a b
    exact ⟨a + b, (a0.and b0).mono fun _ h => by simp [h], fun x hx => by simpa [add_mul] using (ha x hx).add (hb x hx)⟩

theorem uniform {N : Submonoid (X → C)} (hN : ∀ g ∈ N, ∃ m, ∀ x ∈ U, g x = e m x) (hf : UnifLim N U f)
    (ha : ∀ x ∈ U, HasSum (fun m => a m * e m x) (f x)) (h0 : 0 < M) : ∀ᶠ m in cofinite, ∀ x ∈ U, ‖a m * e m x‖ ≤ M := by
  obtain ⟨g, g1, g2⟩ := hf M h0
  obtain ⟨b, b1, b2⟩ := of_comb hN g1
  exact b1.mono fun m k x hx => by simpa [k] using h.cauchy_sub ha b2 g2 m hx

theorem exists_series [CompleteSpace C] (ne : ∀ m, ∃ x ∈ U, e m x ≠ 0) {N : Submonoid (X → C)}
    (hN : ∀ g ∈ N, ∃ m, ∀ x ∈ U, g x = e m x) (hf : UnifLim N U f) :
    ∃ a : ι → C, ∀ x ∈ U, HasSum (fun m => a m * e m x) (f x) := by
  obtain ⟨ε, ε1, ε2, ε3⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g g1 g2 using fun n => hf _ (ε2 n)
  choose b _ hb using fun n => of_comb hN (g1 n)
  have key (n k) (hk : n ≤ k) (m x) (hx : x ∈ U) : ‖(b n m - b k m) * e m x‖ ≤ ε n :=
    h.cauchy_sub (hb n) (hb k) (fun x hx => by simpa using sub_le ((g2 k x hx).trans (ε1.antitone hk)) (g2 n x hx)) m hx
  have this (m) : ∃ a, Tendsto (b · m) atTop (𝓝 a) := by
    obtain ⟨x, hx, ne⟩ := ne m
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (fun n => ε n / ‖e m x‖)
      (fun n k hk => by rw [le_div_iff₀ (norm_pos_iff.2 ne), dist_eq_norm, ← norm_mul]; exact key n k hk m x hx)
      (by simpa using ε3.div_const ‖e m x‖))
  choose a ha using this
  refine ⟨a, fun x hx => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun d hd => ?_⟩
  obtain ⟨n, hn⟩ := (ε3.eventually_le_const hd).exists
  filter_upwards [Metric.nhds_basis_closedBall.tendsto_right_iff.1 (hb n x hx) d hd] with s hs
  rw [mem_closedBall_iff_norm] at hs ⊢
  have : ‖∑ m ∈ s, (b n m - a m) * e m x‖ ≤ d := norm_sum_le_of_forall_le_of_nonneg hd.le fun m _ =>
    le_of_tendsto (((ha m).const_sub _).mul_const _).norm ((eventually_ge_atTop n).mono fun k hk => (key n k hk m x hx).trans hn)
  refine le_of_eq_of_le (congrArg _ ?_) (sub_le (sub_le hs this) ((g2 n x hx).trans hn))
  simp [sub_mul]

end Rot

omit [IsUltrametricDist C] in
theorem int_cofinite {P : ℤ → Prop} : (∀ᶠ m in cofinite, P m) ↔ ∃ (k : ℤ) (d : ℕ), ∀ m, m < k ∨ k + d ≤ m → P m := by
  rw [Int.cofinite_eq, eventually_sup, eventually_atBot, eventually_atTop]
  exact ⟨fun ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, (b - a).toNat, fun m h => h.elim (fun h => ha m h.le) fun h => hb m (by omega)⟩,
    fun ⟨k, d, h⟩ => ⟨⟨k - 1, fun m _ => h m (by omega)⟩, k + d, fun m k => h m (.inr k)⟩⟩

theorem strassmann_circle [CompleteSpace C] {a : ℤ → C} {r : ℝ} (hr : 0 < r)
    (h : {x : C | ‖x‖ = r ∧ HasSum (fun m => a m * x ^ m) 0}.Infinite) : a = 0 := by
  suffices ∀ ε : ℝ, 0 < ε → ∀ (k : ℤ) (d : ℕ), (∀ m, m < k ∨ k + d ≤ m → ‖a m‖ * r ^ m ≤ ε) → ∀ m, ‖a m‖ * r ^ m ≤ ε by
    obtain ⟨x, rfl, hx⟩ := h.nonempty
    refine funext fun m => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) (zpow_pos hr m))
    obtain ⟨k, d, h⟩ := int_cofinite.1 (small hx hε)
    exact this ε hε k d (by simpa using h) m
  intro ε hε k d
  induction d generalizing a r with
  | zero => exact fun h m => h m (by omega)
  | succ d ih =>
    obtain ⟨x, rfl, hx⟩ := h.nonempty
    have x0 := norm_pos_iff.1 hr
    simp only [← norm_zpow, ← norm_mul]
    intro ha m
    choose b hb using fun m => hx.summable.indicator (Set.Ioi m)
    have key (m) {M : ℝ} (h0 : 0 ≤ M) (h : (∀ j ≤ m, ‖a j * x ^ j‖ ≤ M) ∨ ∀ j > m, ‖a j * x ^ j‖ ≤ M) : ‖b m‖ ≤ M := by
      obtain h | h := h
      · rw [← sub_zero (b m)]
        refine sum_le ((hb m).sub hx) h0 fun j => ?_
        by_cases e : m < j
        · simpa [e]
        · simpa [e] using h j (not_lt.1 e)
      · refine sum_le (hb m) h0 fun j => ?_
        by_cases e : m < j
        · simpa [e] using h j e
        · simpa [e]
    have dif (m) : a m * x ^ m = b (m - 1) - b m := (hasSum_ite_eq m _).unique (((hb _).sub (hb m)).congr_fun fun j => by
      simp only [Set.indicator_apply, Set.mem_Ioi]; split_ifs with e <;> first | omega | simp [e])
    have := ih (a := b) one_pos (((h.sdiff (Set.finite_singleton x)).image (mul_left_injective₀ (inv_ne_zero x0)).injOn).mono ?_)
      fun m hm => by simpa using key m hε.le (hm.imp (fun _ j _ => ha j (by omega)) fun _ j _ => ha j (by omega))
    · simp only [one_zpow, mul_one] at this
      exact dif m ▸ sub_le (this _) (this _)
    rintro _ ⟨y, ⟨⟨y1, y2⟩, y3⟩, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ z, y = z * x := ⟨y / x, by field_simp⟩
    replace y1 : ‖y‖ = 1 := by simpa [x0] using y1
    have y0 : y ≠ 0 := by rintro rfl; simp at y1
    simp only [mul_inv_cancel_right₀ x0]
    obtain ⟨s, hs⟩ : Summable fun m => b m * y ^ m := summable fun ε hε => by
      obtain ⟨k, d, h⟩ := int_cofinite.1 (small hx hε)
      exact int_cofinite.2 ⟨k, d, fun m hm => by
        simpa [y1] using key m hε.le (hm.imp (fun _ j _ => h j (by omega)) fun _ j _ => h j (by omega))⟩
    have : 0 = s * y - s := y2.unique (((((Equiv.subRight (1 : ℤ)).hasSum_iff.2 hs).mul_right y).sub hs).congr_fun fun m => by
      simp only [Function.comp, Equiv.subRight_apply, mul_assoc, ← zpow_add_one₀ y0, sub_add_cancel, mul_zpow]
      linear_combination y ^ m * dif m)
    obtain rfl : s = 0 := eq_zero_of_mul_eq_self_right (b := y) (by rintro rfl; simp at y3) (sub_eq_zero.1 this.symm)
    exact ⟨y1, hs⟩

variable [IsAlgClosed C] {U : Set C} {f : C → C} {a : ℤ → C} {x : C} {M : ℝ}

variable (C) in
theorem exists_rot {m n : ℤ} (h : m ≠ n) : ∃ z : C, ‖z‖ = 1 ∧ ‖z ^ m - z ^ n‖ = 1 := by
  wlog k : n < m
  · simpa only [norm_sub_rev] using this C h.symm (by omega)
  obtain ⟨d, rfl⟩ := Int.lt.dest k
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (.X * (.X - 1) - 1 : Polynomial C) (ne_of_eq_of_ne (b := 2) (by compute_degree!) (by simp))
  have e : ‖w‖ * ‖w - 1‖ = 1 := by rw [← norm_mul, show w * (w - 1) = 1 by simpa [sub_eq_zero] using hw, norm_one]
  have w1 : ‖w‖ = 1 := by
    obtain h | h | h := lt_trichotomy ‖w‖ 1
    · simpa [eq_of_lt (a := w - 1) (b := -1) (by simpa)] using e
    · exact h
    · rw [eq_of_lt (a := w - 1) (b := w) (by simpa)] at e; nlinarith
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w d.succ_pos
  have z1 : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) d.succ_ne_zero).1 (by rw [← norm_pow, hz, w1])
  refine ⟨z, z1, ?_⟩
  rw [zpow_add₀ (by rintro rfl; simp at z1), zpow_natCast, hz, ← mul_sub_one]
  simpa [z1, w1] using e

theorem Round.rot (h : Round U) : Rot U fun (m : ℤ) x => x ^ m := fun m n k =>
  let ⟨z, z1, z2⟩ := exists_rot C k
  ⟨(z ^ ·), by simp [z1], z2, fun x hx => ⟨z * x, h x hx _ (by simp [z1]), mul_zpow z x⟩⟩

theorem Round.rot_nat (h : Round U) : Rot U fun (m : ℕ) x => x ^ m := by simpa using h.rot.comp Nat.cast_injective

theorem cauchy (h : ∀ y : C, ‖y‖ = ‖x‖ → HasSum (fun m => a m * y ^ m) (f y) ∧ ‖f y‖ ≤ M) (m : ℤ) : ‖a m‖ * ‖x‖ ^ m ≤ M := by
  simpa using (round (· = ‖x‖)).rot.cauchy (fun y k => (h y k).1) (fun y k => (h y k).2) m (x := x) rfl

theorem cauchy_norm_coeff_le_of_eventually_rim [(normFromBelowFilter C 1).NeBot] (h : ∀ᶠ y in normFromBelowFilter C 1, HasSum (fun m => a m * y ^ m) (f y) ∧ ‖f y‖ ≤ M) (m : ℤ) :
    ‖a m‖ ≤ M := by
  obtain ⟨r, hr, h⟩ := (rim_hasBasis_annuli 1).eventually_iff.1 h
  simpa using le_of_tendsto (((tendsto_norm_rim (C := C) 1).zpow₀ m (.inl one_ne_zero)).const_mul ‖a m‖)
    ((rim_hasBasis_annuli 1).eventually_iff.2 ⟨r, hr, fun x hx => cauchy (fun y e => h (by simpa [e] using hx)) m⟩)

variable [CompleteSpace C]

theorem Round.exists_laurent (h : Round U) (h0 : 0 ∉ U) (hf : UnifLim (laurentMonomials C) U f) :
    ∃ a : ℤ → C, ∀ x ∈ U, HasSum (fun m => a m * x ^ m) (f x) := by
  obtain rfl | ⟨x, hx⟩ := U.eq_empty_or_nonempty
  · simp
  exact h.rot.exists_series (fun m => ⟨x, hx, zpow_ne_zero _ (ne_of_mem_of_not_mem hx h0)⟩) (N := laurentMonomials C)
    (fun _ ⟨m, k⟩ => ⟨m, fun x hx => k x (ne_of_mem_of_not_mem hx h0)⟩) hf

theorem Round.exists_taylor (h : Round U) (hx : x ∈ U) (h0 : x ≠ 0) (hf : UnifLim (pows C) U f) :
    ∃ a : ℤ → C, (∀ m < 0, a m = 0) ∧ ∀ x ∈ U, HasSum (fun m => a m * x ^ m) (f x) := by
  obtain ⟨a, ha⟩ := h.rot_nat.exists_series (fun m => ⟨x, hx, pow_ne_zero _ h0⟩) (N := pows C)
    (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩) hf
  refine ⟨fun m => if m < 0 then 0 else a m.toNat, fun m h => if_pos h, fun x hx => ?_⟩
  refine ((Nat.cast_injective (R := ℤ)).hasSum_iff fun m hm => ?_).1 ((ha x hx).congr_fun fun n => by simp [(Int.natCast_nonneg n).not_gt])
  simp [not_le.1 fun h => hm ⟨_, Int.toNat_of_nonneg h⟩]

theorem neg_eq_zero (h0 : x ≠ 0) (ha : ∀ y : C, ‖y‖ = ‖x‖ → HasSum (fun m => a m * y ^ m) (f y))
    (hf : UnifLim (pows C) {y | ‖y‖ = ‖x‖} f) : ∀ m < 0, a m = 0 := by
  obtain ⟨b, b1, b2⟩ := (round (· = ‖x‖)).exists_taylor (x := x) rfl h0 hf
  rwa [(round (· = ‖x‖)).rot.unique (fun m => ⟨x, rfl, zpow_ne_zero _ h0⟩) ha b2]

theorem strassmann_disc (hf : UnifLim (pows C) {x | ‖x‖ ≤ 1} f) (h : {x | ‖x‖ ≤ 1 ∧ f x = 0}.Infinite) (hx : ‖x‖ ≤ 1) :
    f x = 0 := by
  obtain ⟨c, hc, h⟩ : ∃ c : C, ‖c‖ ≤ 1 ∧ {x | ‖x - c‖ = 1 ∧ f x = 0}.Infinite := by
    by_contra! k
    refine h (((k 0 (by simp)).union (k 1 (by simp))).subset fun x hx => hx.1.eq_or_lt.imp (fun h => ⟨by simpa, hx.2⟩)
      fun h => ⟨by simpa using eq_of_lt (a := x - 1) (b := -1) (by simpa), hx.2⟩)
  have hB : UnifLim.Bdd (pows C) {x | ‖x‖ ≤ 1} := bdd_pows fun _ h => h
  obtain ⟨a, -, ha⟩ := (round (· ≤ 1)).exists_taylor (x := (1 : C)) (by simp) one_ne_zero
    (hf.comp hB (· + c) (fun x hx => add_le hx hc) (by rintro _ ⟨n, rfl⟩; exact (unif_id.add (.const c)).pow hB n))
  obtain rfl : a = 0 := strassmann_circle one_pos ((h.image (sub_left_injective (b := c)).injOn).mono (by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨hy.1, by simpa [hy.2] using ha (y - c) hy.1.le⟩))
  simpa using (ha _ (sub_le hx hc)).tsum_eq.symm

end ArtinSoluble.L.Laurent
