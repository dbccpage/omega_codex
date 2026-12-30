import Gln.ForMathlib.Combinatorics.IdentityTensorDecomposition
import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.RandomPoint
later_mathlib

open Finset Filter Real
open Fintype (card)

namespace Tensor.Functional

open Classes Partitions RandomPoint

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] {P : Type} {r : ℝ} {F : Functional K P}
    {p c c' q : P}

section Crossing

abbrev crossingLegs {H W : Type} : Partitions (Bool ⊕ Bool) ((Bool → H) × (Bool → W)) :=
  fun v => .ker fun z => v.map z.1 z.2

variable (F) {W : Type} [Fintype W] [Nonempty W] [DecidableEq W]
    (S : Fermion.CrossingDecomposition W)

variable (K) in
def crossingTerm (i : S.ι) (z : (Bool → S.Alphabet) × (Bool → W)) : K :=
  S.term i z.1 (z.2 false) (z.2 true)

omit [Nonempty W] in
theorem edge_add_edge_le_sum_crossingTerm :
    edge K S.Alphabet (.inl false) (.inl true) + edge K W (.inr false) (.inr true) ≤
      classOf crossingLegs (∑ i, crossingTerm K S i) := by
  have total : ∑ i, crossingTerm K S i = fun z =>
    if z.1 false = z.1 true ∧ z.2 false = z.2 true then 1 else 0 := by
    simp [funext_iff, crossingTerm, ← Int.cast_sum, S.sum_term]
  let repeated := Prod.map (Function.const Bool (α := S.Alphabet)) (Function.const Bool (α := W))
  have injective : repeated.Injective := Function.const_injective.prodMap Function.const_injective
  simp only [total, edge, ghz_eq_classOf]
  refine IsSimulatedBy.of_injective injective ?entries (fun z ne _ => ?support) ?legs
  case entries => simp [repeated]
  case support =>
    obtain ⟨agree, agree'⟩ : z.1 false = z.1 true ∧ z.2 false = z.2 true := by simpa using ne
    exact ⟨(z.1 true, z.2 true), by simp [repeated, Prod.ext_iff, funext_iff, agree, agree']⟩
  case legs => simp +contextual [repeated, Setoid.ker_def]

variable {S} in
theorem comap_crossingTerm_le {i} (ne : S.term i ≠ 0) {y} (s)
    (hp : y (.inl s) = p ∧ y (.inr true) = p) (hq : y (.inl !s) = q) (hc : y (.inr false) = c) :
    F.comap y (classOf crossingLegs (crossingTerm K S i)) ≤
      exp (F.dist p c * log (card (S.Bond i s)) + F.dist q c * log (card S.Alphabet)) := by
  classical
  obtain ⟨enter, leave, term_eq⟩ := S.exists_term_eq i s
  obtain empty | _ := isEmpty_or_nonempty (S.Bond i s)
  · exact (ne (by simp [funext_iff, term_eq])).elim
  let Θ := (S.Bond i s × S.Alphabet) × (S.Alphabet × W) × W
  let label {A} (u v : P) : Partitions P A := .push ⊥ (cond · v u)
  let κ : Partitions P Θ := .prod (.prod (label p c) (label q c)) (.prod (label p p) (label c c))
  let h : S.Bond i s × (Bool → S.Alphabet) × (Bool → W) → Θ :=
    fun (b, u, w) => ((b, u !s), (u s, w true), w false)
  have bijective : h.Bijective := Function.bijective_iff_has_inverse.2
    ⟨fun ((b, u'), (u, w), w') => (b, (if · = s then u else u'), (cond · w w')),
      fun _ => by cases s <;> simp [h, Prod.ext_iff, funext_iff], fun _ => by simp [h, Θ]⟩
  let m : Θ → K := fun ((b, _), (u, w), _) => enter b u w
  let m' : Θ → K := fun ((b, u'), _, w') => leave b u' w'
  let one : Θ → K := 1 ⊠ 1 ⊠ (1 ⊠ 1)
  have entry (z) : crossingTerm K S i z = ∑ x with x.2 = z, (m * m') (h x) := by
    simp [crossingTerm, term_eq, sum_filter, Fintype.sum_prod_type, m, m', h]
  have weight (θ) : (m * (m' * one)) θ = ∑ x with h x = θ, (m * m') (h x) := by
    obtain ⟨x, rfl⟩ := bijective.2 θ
    simp [bijective.1.eq_iff, sum_filter, one]
  have known (v x x') : κ v (h x) (h x') → crossingLegs.push y v x.2 x'.2 := by
    cases s <;> simp_all +contextual [κ, label, Θ, h, Setoid.ker_def]
  have simulated : IsSimulatedBy (crossingLegs.push y) (crossingTerm K S i) κ (m * (m' * one)) :=
    .of_sum_fiber ((m * m') ∘ h) Prod.snd h entry (fun θ _ => weight θ)
      fun v x _ x' _ => known v x x'
  have m_known (θ θ') : κ p θ θ' → m θ = m θ' := by simp +contextual [κ, label, Θ, m]
  have m'_known (θ θ') : κ c θ θ' → m' θ = m' θ' := by simp +contextual [κ, label, Θ, m']
  calc _ ≤ F (classOf κ (m * (m' * one))) := F.obeys.monotone simulated
    _ ≤ F (classOf κ (m' * one)) :=
        F.le_of_rel (classOf_mul_rel_classOf (by simp [m, Θ]) p m_known 0)
    _ ≤ F (classOf κ one) :=
        F.le_of_rel (classOf_mul_rel_classOf (by simp [m', Θ]) c m'_known 0)
    _ = F (edge K (S.Bond i s) p c + edge K S.Alphabet q c +
          (edge K (S.Alphabet × W) p p + edge K W c c)) := by
        simp only [edge, ghz_eq_classOf]
        rfl
    _ = _ := by simp [exp_add]

end Crossing

theorem IsMeanExtension.dist_along_mul_log_two_le {G} (hG : F.IsMeanExtension G)
    (hr : r ∈ Set.Icc 0 1) {d β : ℝ} (left : F.dist p c ≤ r * d)
    (right : F.dist q c ≤ (1 - r) * d) (hβ : β ∈ Set.Ioc 0 1) :
    G.dist (of c) (along p q r) * log 2 ≤ (d - F.dist p q) * (24 / β) + (d + 1) * β := by
  let z (e : P) := Sum.elim (cond · q p) (cond · e c)
  let y (v) := along (z p v) (z q v) r
  obtain ⟨n, hn, S, heavy, names, bonds⟩ :=
    ((eventually_gt_atTop 0).and
      (Fermion.eventually_exists_crossingDecomposition Bool hβ (G.ghzRate y))).exists
  set α := log (card S.Alphabet)
  replace heavy : α ≤ n * (24 / β) := heavy.trans_eq (by simp [field]; norm_num)
  obtain ⟨hr₀, hr₁⟩ : 0 ≤ r ∧ 0 ≤ 1 - r := by simpa using hr
  have termComparisonBound : 0 ≤ d - F.dist p q := by linarith [F.dist_triangle p c q, F.dist_comm q c]
  have nonneg : 0 ≤ d := by linarith [F.dist_nonneg p q]
  have term (i) :
      G.comap y (classOf crossingLegs (crossingTerm K S i)) ≤ exp ((α + β * n) * d) := by
    obtain zero | ne := eq_or_ne (S.term i) 0
    · simp [show crossingTerm K S i = 0 by simp [funext_iff, crossingTerm, zero], exp_nonneg]
    set T := classOf crossingLegs (crossingTerm K S i)
    let b (s) := log (card (S.Bond i s))
    have thin : b true + b false ≤ 2 * α + β * n := by simpa using bonds i ne
    have first : F.comap (z p) T ≤ exp (r * d * b false + (1 - r) * d * α) := by
      grw [← left, ← right]
      exact F.comap_crossingTerm_le ne false ⟨rfl, rfl⟩ rfl rfl
    have last : F.comap (z q) T ≤ exp ((1 - r) * d * b true + r * d * α) := by
      grw [← left, ← right]
      exact F.comap_crossingTerm_le ne true ⟨rfl, rfl⟩ rfl rfl
    refine (hG.comap_along_le hr first last).trans (exp_le_exp.2 ?_)
    calc _ = (α + r * (1 - r) * (b true + b false - 2 * α)) * d := by ring
      _ ≤ (α + 1 * 1 * (β * n)) * d := by
          grw [thin, add_sub_cancel_left, sub_le_self 1 hr₀, hr.2]
          all_goals positivity [hβ.1]
      _ = _ := by ring
  have : Nonempty (RandomPoint P) := ⟨of p⟩
  have total := calc exp (F.dist p q * α + G.dist (of c) (along p q r) * (n * log 2))
    _ ≤ G.comap y (classOf crossingLegs (∑ i, crossingTerm K S i)) := by
        simpa [y, z, ← hG.comap_eq, exp_add] using
          (G.comap y).obeys.monotone (edge_add_edge_le_sum_crossingTerm S)
    _ ≤ exp ((α + β * n) * d) * exp (G.ghzRate y * log (card S.ι)) :=
        G.apply_sum_le _ y _ _ (exp_nonneg _) fun i _ => term i
    _ ≤ exp ((α + β * n) * d + β * n) := by grw [names, exp_add]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hn)
  linear_combination exp_le_exp.1 total + mul_le_mul_of_nonneg_left heavy termComparisonBound

variable (F)

theorem comap_le_of_isBetween {V : Type} (x : Classes K V) {a e c : V → P}
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.IsBetween r (a v) (e v) (c v)) :
    F.comap e x ≤ F.comap a x ^ (1 - r) * F.comap c x ^ r := by
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  let m (v) := along (a v) (c v) r
  have same (v) : G.dist (m v) (of (e v)) = 0 := by
    have near (β) (hβ : β ∈ Set.Ioc 0 1) :
        G.dist (of (e v)) (m v) * log 2 ≤ (F.dist (a v) (c v) + 1) * β := by
      simpa using hG.dist_along_mul_log_two_le hr (h v).left.le
        ((F.dist_comm ..).trans_le (h v).right.le) hβ
    have limit : G.dist (of (e v)) (m v) * log 2 ≤ 0 := by
      simpa using ContinuousWithinAt.closure_le (x := 0) (by simp) (by fun_prop) (by fun_prop) near
    exact (G.dist_comm ..).trans
      ((nonpos_of_mul_nonpos_left limit (log_pos one_lt_two)).antisymm (G.dist_nonneg ..))
  obtain ⟨Q, b, -, moved⟩ := exists_le_mul_exp_sum_dist (RandomPoint P) x
  have raised (y ε) (hε : 0 < ε) : F.comap y x ≤ exp (log (F.comap y x + ε)) := by
    grw [← le_exp_log, ← hε, add_zero]
  have mean (ε : ℝ) (hε : ε ∈ Set.Ioi 0) := calc F.comap e x
    _ = G.comap (of ∘ e) x := by rw [← hG.comap_eq, comap_comap]
    _ ≤ G.comap m x := by simpa [same] using moved G m (of ∘ e)
    _ ≤ _ := hG.comap_along_le hr (raised a ε hε) (raised c ε hε)
    _ = (F.comap a x + ε) ^ (1 - r) * (F.comap c x + ε) ^ r := by
        simp [rpow_def_of_pos, add_pos_of_nonneg_of_pos, hε.out, exp_add, mul_comm]
  simpa using ContinuousWithinAt.closure_le (x := 0) (by simp) (by fun_prop)
    (by fun_prop (disch := simp [hr.1, hr.2])) mean

theorem ghzRate_le_of_isBetween {V : Type} [Fintype V] {a e c : V → P} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.IsBetween r (a v) (e v) (c v)) :
    F.ghzRate e ≤ (1 - r) * F.ghzRate a + r * F.ghzRate c := by
  simpa [comap_ghz, ← exp_mul, ← exp_add, mul_right_comm _ (log 2), ← add_mul, log_pos, mul_comm r,
    mul_comm (1 - r)] using F.comap_le_of_isBetween (greenbergerHorneZeilinger Bool) hr h

theorem dist_le_of_isBetween {p c q p' c' q' : P} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : F.IsBetween r p c q) (h' : F.IsBetween r p' c' q') :
    F.dist c c' ≤ (1 - r) * F.dist p p' + r * F.dist q q' :=
  F.ghzRate_le_of_isBetween hr (Fin.forall_fin_two.2 ⟨h, h'⟩)

variable {F}

theorem uniform_convexity {d β : ℝ} (hp : F.dist p c ≤ d ∧ F.dist p c' ≤ d)
    (hq : F.dist q c ≤ d ∧ F.dist q c' ≤ d)
    (hβ : β ∈ Set.Ioc 0 1) : F.dist c c' * log 2 ≤
      (2 * d - F.dist p q) * (48 / β) + (4 * d + 2) * β := by
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  let m := along p q (1 / 2)
  have close {x} (hp : F.dist p x ≤ d) (hq : F.dist q x ≤ d) :
      G.dist (of x) m * log 2 ≤ (2 * d - F.dist p q) * (24 / β) + (2 * d + 1) * β :=
    hG.dist_along_mul_log_two_le (by norm_num) (by linarith) (by linarith) hβ
  calc _ ≤ G.dist (of c) m * log 2 + G.dist (of c') m * log 2 := by
        grw [← add_mul, G.dist_comm (of c'), ← G.dist_triangle, ← hG.comap_eq, dist_comap]
    _ ≤ _ := by linear_combination close hp.1 hq.1 + close hp.2 hq.2

end Tensor.Functional
