import Gln.GaussianModel.AllRanks.Volume.StableHulls
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section

namespace Grand.Volume

open GaussianFoundations.Laurent QuaternionForms Variety Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {M N P U W : I → Finset F} {κ : I → ℝ} {Λ Λ' v r : ℝ}

variable (𝒰) in
theorem exists_tendsto_norm (y : I → F) : ∃ σ ≥ 0, Tendsto (‖y ·‖) 𝒰 (𝓝 σ) :=
  (isCompact_Icc.ultrafilter_le_nhds' (𝒰.map (‖y ·‖)) (mem_map.2 (univ_mem' fun _ => ⟨norm_nonneg _, rank_le_one _⟩))).imp fun _ h => ⟨h.1.1, h.2⟩

namespace Counter

variable (𝓒)

def HasMult (W : I → Finset F) (v : ℝ) : Prop := ∀ Λ > 0, Λ * 𝓒.tail W Λ = min v Λ

def dim (M : I → Finset F) : ℝ := limUnder atTop fun Λ : ℝ => Λ * 𝓒.tail M Λ

variable {𝓒}

theorem dim_eq (h : ∀ Λ > v, Λ * 𝓒.tail M Λ = r) : 𝓒.dim M = r := (tendsto_nhds_of_eventually_eq ((eventually_gt_atTop v).mono h)).limUnder_eq

theorem dim_congr (h : ∀ Λ > 0, 𝓒.tail M Λ = 𝓒.tail N Λ) : 𝓒.dim M = 𝓒.dim N :=
  congrArg lim (map_congr ((eventually_gt_atTop 0).mono fun Λ p => congrArg _ (h Λ p)))

theorem HasMult.nonneg (h : 𝓒.HasMult W v) : 0 ≤ v := by linarith [h 1 one_pos, 𝓒.tail_nonneg one_pos W, min_le_left v 1]

theorem HasMult.dim (h : 𝓒.HasMult W v) : 𝓒.dim W = v := dim_eq fun Λ l => (h Λ (h.nonneg.trans_lt l)).trans (min_eq_left l.le)

theorem HasMult.congr (h : 𝓒.HasMult W v) (a : 𝓒.StableHullLe U W) (b : 𝓒.StableHullLe W U) : 𝓒.HasMult U v := fun Λ p => (b.tail_le p).antisymm (a.tail_le p) ▸ h Λ p

end Counter

variable [GaussianFoundations.Unbounded (𝒰 : Filter I)]

variable (𝒰) in
theorem exists_null : ∃ η : I → ℝ, (∀ n, 0 < η n) ∧ Tendsto η 𝒰 (𝓝 0) :=
  have ⟨f, t⟩ := GaussianFoundations.Unbounded.out (l := (𝒰 : Filter I))
  ⟨fun n => 1 / (f n + 1), fun _ => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat.comp t⟩

theorem Reads.exists_minimiser (b : Reads K 𝒰 𝓒.tail P κ N) (p : 0 < Λ) : ∃ (y : I → F) (σ : ℝ), 0 ≤ σ ∧ Tendsto (‖y ·‖) 𝒰 (𝓝 σ) ∧
    Tendsto (fun n => corank K (N n * P n) (ideal K (y n)) / κ n) 𝒰 (𝓝 (Λ * (𝓒.tail N Λ - σ))) ∧
      ∀ Λ' > 0, Λ' * (𝓒.tail N Λ' - σ) ≤ Λ * (𝓒.tail N Λ - σ) := by
  obtain ⟨η, e, t⟩ := exists_null 𝒰
  choose y h using fun n => exists_tail_lt (K := K) (S := N n * P n) (mul_pos p (b.pos n)) (lt_add_of_pos_right _ (e n))
  obtain ⟨σ, z, s⟩ := exists_tendsto_norm 𝒰 y
  have low {Λ} (p : 0 < Λ) n : Λ * (tail K (Λ * κ n) (N n * P n) - ‖y n‖) ≤ corank K (N n * P n) (ideal K (y n)) / κ n := by
    grw [tail_le (mul_pos p (b.pos n)) _ (y n)]; simp [← mul_div_assoc, mul_div_mul_left _ _ p.ne']
  have lim {Λ} (p : 0 < Λ) := ((b.tendsto p).sub s).const_mul Λ
  have := tendsto_of_tendsto_of_tendsto_of_le_of_le (lim p) (by simpa using (((b.tendsto p).add t).sub s).const_mul Λ) (low p) fun n => by
    dsimp only; grw [← h n]; simp [← mul_div_assoc, mul_div_mul_left _ _ p.ne']
  exact ⟨y, σ, z, s, this, fun _ q => le_of_tendsto_of_tendsto' (lim q) this (low q)⟩

namespace Counter

theorem exists_hasMult [Serves K F] (w : 𝓒.Bounded W) (free : ∀ g : I → 𝔖, 𝓒.StableHullLe (g • W) W) : ∃ v, 𝓒.HasMult W v := by
  obtain ⟨P, κ, o, neg, h⟩ := 𝓒.bases (Set.countable_singleton W)
  obtain ⟨b, parts⟩ := h W rfl
  have key {Λ} (p : 0 < Λ) (l : 𝓒.tail W Λ < 1) : ∀ Λ' > 0, Λ' * 𝓒.tail W Λ' ≤ Λ * 𝓒.tail W Λ := by
    obtain ⟨y, σ, z, s, c, le⟩ := b.exists_minimiser p
    obtain ⟨Y, sub, big⟩ := parts w _ _ c
    choose q ker rank using fun n => exists_cokernel (y n)
    obtain ⟨g, a⟩ := exists_separatedFamilies_smul W (single q)
    have u := 𝓒.tail_add_le p (q := q) (M := Y) (fun n s m => (ker n s).2 (sub n (subset_span m)).2) (g • W)
    have v := 𝓒.le_tail_mul p (by simpa only [rank] using s.const_sub 1) a.symm
    have := (((Sub.of_span (.of_forall fun n => (sub n).trans inf_le_left)).trans (.of_base o neg b.apart)).le.sup (free g)).tail_le p
    replace big := big Λ p
    rw [mul_div_cancel_left₀ _ p.ne'] at big
    rw [𝓒.tail_copy p] at v
    simpa [show σ = 0 by nlinarith] using le
  obtain ⟨Λ, p, l⟩ := 𝓒.tight w
  refine ⟨_, fun Λ' q => (le_min (key p l Λ' q) (mul_le_of_le_one_right q.le (𝓒.tail_le_one q W))).antisymm ?_⟩
  rcases (𝓒.tail_le_one q W).lt_or_eq with l | e
  exacts [min_le_of_left_le (key q l Λ p), by simp [e]]

theorem HasMult.exists_ideal (h : 𝓒.HasMult U v) (b : Reads K 𝒰 𝓒.tail P κ U) : ∃ y : I → F, Tendsto (‖y ·‖) 𝒰 (𝓝 0) ∧
    ∀ M ≤ U, Reads K 𝒰 𝓒.tail P κ M → ∀ Λ > v, Tendsto (fun n => corank K (M n * P n) (ideal K (y n)) / κ n) 𝒰 (𝓝 (Λ * 𝓒.tail M Λ)) := by
  have v0 := h.nonneg
  have e {Λ} (l : v < Λ) : Λ * 𝓒.tail U Λ = v := (h Λ (v0.trans_lt l)).trans (min_eq_left l.le)
  obtain ⟨y, σ, z, s, c, le⟩ := b.exists_minimiser (Λ := v + 2) (by positivity)
  obtain rfl : σ = 0 := by linarith [le (v + 1) (by positivity), e (Λ := v + 1) (by simp), e (Λ := v + 2) (by simp)]
  rw [sub_zero, e (by simp)] at c
  refine ⟨y, s, fun M l a Λ q => ?_⟩
  have p := v0.trans_lt q
  have t := (((a.tendsto p).add s).const_mul Λ).add (c.sub ((b.tendsto p).const_mul Λ))
  rw [e q, sub_self, add_zero, add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ((a.tendsto p).sub s).const_mul Λ) t (fun n => ?_) fun n => ?_ <;> dsimp only
  · grw [tail_le (mul_pos p (b.pos n)) _ (y n)]; simp [← mul_div_assoc, mul_div_mul_left _ _ p.ne']
  · have := mul_le_mul_of_nonneg_left (corank_add_tail_le (K := K) (mul_pos p (b.pos n)) (finsetSpan_mono (Finset.mul_subset_mul_right (t := P n) (l n))) (y n)) p.le
    simp only [mul_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne'] at this ⊢
    linarith

theorem HasMult.sup (h : 𝓒.HasMult W v) (l : 𝓒.StableHullLe M W) : 𝓒.HasMult (M ⊔ W) v := h.congr (l.sup (.of_le le_rfl)) (.of_le le_sup_right)

theorem HasMult.dim_eq (h : 𝓒.HasMult W v) (l : 𝓒.StableHullLe M W) (q : v < Λ) : 𝓒.dim M = Λ * 𝓒.tail M Λ :=
  have ⟨_, _, a, b⟩ := 𝓒.exists_reads [M, M ⊔ W]
  have ⟨_, _, t⟩ := (h.sup l).exists_ideal b
  Counter.dim_eq fun _ r => tendsto_nhds_unique (t M le_sup_left a _ r) (t M le_sup_left a _ q)

theorem HasMult.exists_meet (h : 𝓒.HasMult W v) (w : 𝓒.Bounded W) (m : 𝓒.StableHullLe M W) (n : 𝓒.StableHullLe N W) :
    ∃ Y, 𝓒.Sub Y M ∧ 𝓒.Sub Y N ∧ 𝓒.dim M + 𝓒.dim N ≤ 𝓒.dim (M ⊔ N) + 𝓒.dim Y := by
  obtain ⟨P, κ, o, neg, r⟩ := 𝓒.bases (Set.toFinite {M, N, M ⊔ N, W, M ⊔ N ⊔ W}).countable
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at r
  obtain ⟨⟨a, -⟩, ⟨b, -⟩, ⟨c, -⟩, ⟨-, parts⟩, u, -⟩ := r
  obtain ⟨y, s, t⟩ := (h.sup (m.sup n)).exists_ideal u
  have q := lt_add_one v
  have p := h.nonneg.trans_lt q
  let X i := (sp K (M i * P i) ⊔ ideal K (y i)) ⊓ (sp K (N i * P i) ⊔ ideal K (y i))
  have lim := ((t _ le_rfl u _ q).add (t _ le_sup_left c _ q)).sub ((t M (by order) a _ q).add (t N (by order) b _ q))
  have bound i : corank K (W i * P i) (X i) / κ i ≤ corank K ((M ⊔ N ⊔ W) i * P i) (ideal K (y i)) / κ i + corank K ((M ⊔ N) i * P i) (ideal K (y i)) / κ i -
      (corank K (M i * P i) (ideal K (y i)) / κ i + corank K (N i * P i) (ideal K (y i)) / κ i) := by
    have l {A} (l : A ≤ M ⊔ N ⊔ W) := finsetSpan_mono (K := K) (Finset.mul_subset_mul_right (t := P i) (l i))
    have e := congrArg ENNReal.toReal (Rk.sup_add_inf_right (Y := sp K (N i * P i) ⊔ ideal K (y i)) (sup_le_sup_right (l (A := M) (by order)) (ideal K (y i))))
    have f {Y} (l : ideal K (y i) ≤ Y) (S) : Rk (sp K S ⊔ ideal K (y i)) Y = Rk (sp K S) Y := by rw [Rk.sup_left, Rk.eq_zero (le_sup_of_le_right l), add_zero]
    rw [f (by order), f (by order), f (by order), f (by order), ← sup_sup_distrib_right, ← finsetSpan_union, ← Finset.union_mul] at e
    simp only [ENNReal.toReal_add Rk_finsetSpan_ne_top Rk_finsetSpan_ne_top] at e
    simp only [← add_div, ← sub_div, div_le_div_iff_of_pos_right (a.pos i)]
    linarith [show corank K _ (sp K ((M ⊔ N) i * P i) ⊔ _) + corank K _ (X i) = corank K _ _ + corank K _ _ from e, corank_mono (Y := X i) (l le_sup_right) le_rfl,
      corank_add (l (A := M) (by order)) (ideal K (y i)), corank_add (l (A := N) (by order)) (ideal K (y i)), corank_add (l le_sup_left) (ideal K (y i))]
  obtain ⟨d, -, k⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => corank K (W i * P i) (X i) / κ i)
    (mem_map.2 ((lim.eventually_le_const (lt_add_one _)).mono fun i l => ⟨div_nonneg corank_nonneg (a.pos i).le, (bound i).trans l⟩))
  obtain ⟨Y, sub, big⟩ := parts w X d k
  have ym : 𝓒.Sub Y M := (Sub.of_ideal s (.of_forall fun i _ m => (sub i m).2.1)).trans (.of_base o neg a.apart)
  refine ⟨Y, ym, (Sub.of_ideal s (.of_forall fun i _ m => (sub i m).2.2)).trans (.of_base o neg b.apart), ?_⟩
  replace big := mul_le_mul_of_nonneg_left ((m.sup n _ p).trans (big _ p)) p.le
  rw [mul_add, mul_div_cancel₀ _ p.ne'] at big
  rw [h.dim_eq m q, h.dim_eq n q, h.dim_eq (m.sup n) q, h.dim_eq (ym.le.trans m) q]
  linarith [le_of_tendsto_of_tendsto' k lim bound]

end Counter

end Grand.Volume
