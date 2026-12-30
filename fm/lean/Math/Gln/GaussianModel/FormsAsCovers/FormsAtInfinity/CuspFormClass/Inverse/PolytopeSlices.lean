import Gln.GaussianModel.FormsAsCovers.NearClass.InverseImage.Defs
import Mathlib.Analysis.Convex.Deriv

noncomputable section

namespace FormsAsCovers.Infinity.True.Inverse

open Tests Near.Inverse Set

variable {P ι : Type} [AddCommGroup ι] {Y : Space P} {w : ι →+ ℝ} {u v : P × ℝ → ℝ} {γ g : P → ℝ} {t c η M : ℝ}

theorem mem_congr {f : P → ℝ} (h : f ∈ Y.Convex) (e : ∀ p, g p = f p) : g ∈ Y.Convex := funext e ▸ h

theorem exists_tangent {f : ℝ → ℝ} (h : ConvexOn ℝ univ f) (a : ℝ) : ∃ μ, ∀ υ, f a + μ * (υ - a) ≤ f υ := by
  refine ⟨derivWithin f (Ioi a) a, fun υ => ?_⟩
  obtain l | rfl | l := lt_trichotomy υ a
  · have := (h.slope_le_leftDeriv_of_mem_interior (mem_univ _) (by simp) l).trans (h.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 l)] at this; linarith
  · simp
  · have := h.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ _) l
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 l)] at this; linarith

theorem nonpos_of_ray {a b : ℝ} (h : ∀ c ≥ (0 : ℝ), c * a ≤ b) : a ≤ 0 := by
  by_contra! p
  have := h ((|b| + 1) / a) (by positivity)
  rw [div_mul_cancel₀ _ p.ne'] at this; linarith [le_abs_self b]

theorem iInf_le_add {f g : ℝ → ℝ} {A a δ : ℝ} (p : 0 < η) (pδ : 0 ≤ δ) (steep : ∀ υ, η * |υ| ≤ f υ + A) (top : f 0 ≤ A) (low : ∀ υ, c ≤ g υ)
    (le : ∀ υ, g υ ≤ f υ + δ * (a + |υ|)) : ⨅ υ, g υ ≤ (⨅ υ, f υ) + δ * (a + 2 * A / η) := by
  have k υ (l : f υ ≤ A) : ⨅ υ, g υ ≤ f υ + δ * (a + 2 * A / η) := (ciInf_le ⟨c, forall_mem_range.2 low⟩ υ).trans <| (le υ).trans <| by
    gcongr; exact (le_div_iff₀' p).2 (by linarith [steep υ])
  refine sub_le_iff_le_add.1 (le_ciInf fun υ => ?_)
  obtain l | l := le_total (f υ) A; exacts [by linarith [k υ l], by linarith [k 0 top]]

variable (Y w) in
inductive Over : (P × ℝ → ℝ) → Prop
  | term {g : P → ℝ} (k : ι) : g ∈ Y.Convex → Over fun x => g x.1 + w k * x.2
  | sup {u v : P × ℝ → ℝ} : Over u → Over v → Over (u ⊔ v)

variable (Y) in
abbrev Whole := Over Y (Int.castAddHom ℝ)

namespace Over

theorem congr (h : Over Y w u) (e : ∀ x, v x = u x) : Over Y w v := funext e ▸ h

theorem old (h : g ∈ Y.Convex) : Over Y w (g ∘ Prod.fst) := (term 0 h).congr (by simp)

theorem zero : Over Y w 0 := old (zero_mem _)

theorem add (h : Over Y w u) (k : Over Y w v) : Over Y w (u + v) := by
  induction h with
  | sup _ _ a b => exact (a.sup b).congr fun _ => (max_add_add_right ..).symm
  | term i h => induction k with
    | sup _ _ a b => exact (a.sup b).congr fun _ => (max_add_add_left ..).symm
    | term j k => exact (term (i + j) (add_mem h k)).congr fun _ => by simp; ring

theorem nsmul (h : Over Y w u) (n : ℕ) : Over Y w (n • u) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => exact succ_nsmul u n ▸ ih.add h

theorem smul (h : Over Y (.id ℝ) u) (p : 0 ≤ c) (m : ℝ) : Over Y (.id ℝ) fun x => c * u (x.1, m * x.2) := by
  induction h with
  | sup _ _ a b => exact (a.sup b).congr fun _ => mul_max_of_nonneg _ _ p
  | term i h => exact (term (c * i * m) (Y.Convex.smul_mem p h)).congr fun _ => by simp; ring

theorem convexOn (h : Over Y w u) (p) : ConvexOn ℝ univ fun υ => u (p, υ) := by
  induction h with
  | sup _ _ a b => exact a.sup b
  | @term g _ _ => exact ⟨convex_univ, fun _ _ _ _ _ _ _ _ e => le_of_eq (by simp only [smul_eq_mul]; linear_combination -g p * e)⟩

theorem exists_finset (h : Over Y w u) : ∃ s : Finset ((P → ℝ) × ℝ), (∀ i ∈ s, i.1 ∈ Y.Convex ∧ ∀ p υ, i.1 p + i.2 * υ ≤ u (p, υ)) ∧
    ∀ p υ, ∃ i ∈ s, u (p, υ) ≤ i.1 p + i.2 * υ := by
  classical
  induction h with
  | @term g k h => exact ⟨{(g, w k)}, by simpa, by simp⟩
  | @sup u v _ _ a b =>
    obtain ⟨⟨s, a, e⟩, t, b, f⟩ := And.intro a b
    refine ⟨s ∪ t, Finset.forall_mem_union.2 ⟨fun i m => (a i m).imp_right fun h p υ => le_max_of_le_left (h p υ),
      fun i m => (b i m).imp_right fun h p υ => le_max_of_le_right (h p υ)⟩, fun p υ => ?_⟩
    obtain l | l := le_total (u (p, υ)) (v (p, υ))
    exacts [(f p υ).imp fun _ h => ⟨Finset.mem_union_right _ h.1, max_le (l.trans h.2) h.2⟩,
      (e p υ).imp fun _ h => ⟨Finset.mem_union_left _ h.1, max_le h.2 (l.trans h.2)⟩]

open Finset in
theorem slice_mem [Nonempty P] (h : Over Y w u) (m : t ∈ weights u) : Near.Inverse.slice u t ∈ Y.Convex := by
  classical
  obtain ⟨s, le, ge⟩ := h.exists_finset
  let I := {p ∈ s ×ˢ s | p.1.2 ≤ t ∧ t ≤ p.2.2}
  have mean p (m : p ∈ I) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * p.1.2 + b * p.2.2 = t := Icc_subset_segment (𝕜 := ℝ) (mem_filter.1 m).2
  choose! a b pa pb one eq using mean
  have key p c (l : ∀ υ, c ≤ u (p, υ) - t * υ) : ∃ i ∈ I, c ≤ a i * i.1.1 p + b i * i.2.1 p := by
    by_contra! n
    have mem {φ ψ} (m : φ ∈ s) (k : ψ ∈ s) (x : φ.2 ≤ t) (y : t ≤ ψ.2) : (φ, ψ) ∈ I := mem_filter.2 ⟨mk_mem_product m k, x, y⟩
    obtain ⟨υ, x, y⟩ := Finset.exists_between' (({φ ∈ s | φ.2 < t}).image fun φ => (φ.1 p - c) / (t - φ.2))
      (({φ ∈ s | t < φ.2}).image fun φ => (c - φ.1 p) / (φ.2 - t)) <| by
      simp only [Finset.forall_mem_image, mem_filter]
      rintro φ ⟨m, x⟩ ψ ⟨k, y⟩
      have i := mem m k x.le y.le
      have n := n _ i; have e := eq _ i; have o := eq_sub_of_add_eq (one _ i)
      rw [div_lt_div_iff₀ (by simpa) (by simpa), ← e]
      rw [o] at n ⊢
      linarith [mul_lt_mul_of_pos_left n (sub_pos.2 (x.trans y))]
    simp only [Finset.forall_mem_image, mem_filter] at x y
    obtain ⟨φ, m, e⟩ := ge p υ
    replace l := l υ
    obtain k | k | k := lt_trichotomy φ.2 t
    · linarith [(div_lt_iff₀ (by simpa)).1 (x ⟨m, k⟩)]
    · have i := mem m m k.le k.ge
      have := n _ i
      rw [← add_mul, one _ i] at this; rw [k] at e; linarith
    · linarith [(lt_div_iff₀ (by simpa)).1 (y ⟨m, k⟩)]
  replace key p := key p _ (ciInf_le (m p))
  have ne : I.Nonempty := (key (Classical.arbitrary P)).imp fun _ => And.left
  refine mem_congr (sup'_mem (Y.Convex : Set (P → ℝ)) (fun _ h _ k => Y.sup_mem h k) I ne (fun i => a i • i.1.1 + b i • i.2.1) fun i m =>
    have k := mem_product.1 (mem_filter.1 m).1
    add_mem (Y.Convex.smul_mem (pa i m) (le _ k.1).1) (Y.Convex.smul_mem (pb i m) (le _ k.2).1)) fun p => ?_
  rw [Finset.sup'_apply]
  refine le_antisymm ((le_sup'_iff _).2 (key p)) (sup'_le _ _ fun i m => le_ciInf fun υ => ?_)
  have k := mem_product.1 (mem_filter.1 m).1
  have x := mul_le_mul_of_nonneg_left ((le _ k.1).2 p υ) (pa i m)
  have y := mul_le_mul_of_nonneg_left ((le _ k.2).2 p υ) (pb i m)
  change a i * i.1.1 p + b i * i.2.1 p ≤ _
  linear_combination x + y + u (p, υ) * one i m - υ * eq i m

end Over

theorem whole_abs : Whole Y fun x => |x.2| := ((Over.term 1 (zero_mem _)).sup (.term (-1) (zero_mem _))).congr (by simp [abs_eq_max_neg])

variable (Y γ) in
structure Closed : Prop where
  nonneg (p : P) : 0 ≤ γ p
  bound {g : P → ℝ} : g ∈ Y.Convex → ∃ M, ∀ p, |g p| ≤ M * γ p
  limit {g : P → ℝ} : (∀ ε > 0, ∃ f ∈ Y.Convex, ∀ p, |g p - f p| ≤ ε * γ p) → g ∈ Y.Convex

open Filter Topology in
theorem Closed.of_small (C : Closed Y γ) (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ f ∈ Y.Convex, ∀ p, |g p - f p| ≤ δ * M * γ p) : g ∈ Y.Convex := C.limit fun ε p => by
  obtain ⟨δ, ⟨f, m, l⟩, k⟩ := (h.and (nhdsWithin_le_nhds (((continuous_mul_const M).tendsto' 0 0 (zero_mul _)).eventually_le_const p))).exists
  exact ⟨f, m, fun p => (l p).trans (mul_le_mul_of_nonneg_right k (C.nonneg p))⟩

variable (Y γ) in
def IsLimit (u : P × ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∃ v, Over Y (.id ℝ) v ∧ ∀ x, |u x - v x| ≤ ε * (γ x.1 + |x.2|)

namespace IsLimit

theorem congr (h : IsLimit Y γ u) (e : ∀ x, v x = u x) : IsLimit Y γ v := funext e ▸ h

theorem of_over (z : ∀ p, 0 ≤ γ p) (h : Over Y (.id ℝ) u) : IsLimit Y γ u := fun _ _ => ⟨u, h, fun x => by have := z x.1; rw [sub_self, abs_zero]; positivity⟩

theorem add (h : IsLimit Y γ u) (k : IsLimit Y γ v) : IsLimit Y γ (u + v) := fun _ p =>
  let ⟨a, h, l⟩ := h _ (half_pos p); let ⟨b, k, m⟩ := k _ (half_pos p)
  ⟨_, h.add k, fun x => by simp only [Pi.add_apply]; grw [add_sub_add_comm, abs_add_le, l, m]; linarith⟩

theorem sup (h : IsLimit Y γ u) (k : IsLimit Y γ v) : IsLimit Y γ (u ⊔ v) := fun _ p =>
  let ⟨_, h, l⟩ := h _ p; let ⟨_, k, m⟩ := k _ p
  ⟨_, h.sup k, fun x => (abs_max_sub_max_le_max ..).trans (max_le (l x) (m x))⟩

theorem limit (h : ∀ ε > (0 : ℝ), ∃ v, IsLimit Y γ v ∧ ∀ x, |u x - v x| ≤ ε * (γ x.1 + |x.2|)) : IsLimit Y γ u := fun _ p =>
  let ⟨a, h, l⟩ := h _ (half_pos p); let ⟨b, k, m⟩ := h _ (half_pos p)
  ⟨_, k, fun x => by grw [abs_sub_le _ (a x), l, m]; linarith⟩

theorem smul (z : ∀ p, 0 ≤ γ p) (h : IsLimit Y γ u) (p : 0 ≤ c) {m : ℝ} (one : 1 ≤ m) : IsLimit Y γ fun x => c * u (x.1, m * x.2) := fun ε _ => by
  obtain ⟨v, k, l⟩ := h (ε / ((c + 1) * m)) (by positivity)
  refine ⟨_, k.smul p m, fun x => ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg p]
  refine (mul_le_mul (lt_add_one c).le ((l (x.1, m * x.2)).trans (mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_left (z x.1) one) _) (by positivity)))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [abs_mul, abs_of_pos (one_pos.trans_le one)]; field_simp

open Filter Topology in
theorem convexOn (h : IsLimit Y γ u) (p) : ConvexOn ℝ univ fun υ => u (p, υ) := by
  choose v k l using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have t x : Tendsto (v · x) atTop (𝓝 (u x)) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun n => (abs_sub_comm ..).trans_le (l n x))
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (γ x.1 + |x.2|))
  exact ⟨convex_univ, fun _ x _ y a b pa pb e => le_of_tendsto_of_tendsto' (t _) (((t _).const_smul a).add ((t _).const_smul b)) fun n => ((k n).convexOn p).2 x y pa pb e⟩

variable (C : Closed Y γ) (h : IsLimit Y γ u)
include C h

theorem exists_ends : ∃ (ρ : ℝ → ℝ) (M : ℝ), (∀ c ≥ (0 : ℝ), ∀ υ, ρ (c * υ) = c * ρ υ) ∧ ∀ x, |u x - ρ x.2| ≤ M * γ x.1 + |x.2| := by
  obtain ⟨v, k, l⟩ := h 1 one_pos
  suffices ∃ (ρ : ℝ → ℝ) (M : ℝ), (∀ c ≥ (0 : ℝ), ∀ υ, ρ (c * υ) = c * ρ υ) ∧ ∀ x, |v x - ρ x.2| ≤ M * γ x.1 from
    let ⟨ρ, M, e, m⟩ := this; ⟨ρ, M + 1, e, fun x => by grw [abs_sub_le _ (v x), l, m]; linarith⟩
  clear l
  induction k with
  | term k m => exact ⟨(k * ·), (C.bound m).imp fun _ l => ⟨fun _ _ _ => by ring, fun x => by simpa using l x.1⟩⟩
  | sup _ _ a b =>
    obtain ⟨⟨ρ, M, e, l⟩, σ, N, f, m⟩ := And.intro a b
    exact ⟨ρ ⊔ σ, max M N, fun c p υ => by simp [e c p, f c p, mul_max_of_nonneg _ _ p], fun x =>
      (abs_max_sub_max_le_max ..).trans ((max_le_max (l x) (m x)).trans (max_mul_of_nonneg _ _ (C.nonneg _)).ge)⟩

theorem slice_mem [Nonempty P] (p : 0 < η) (steep : ∀ x, η * |x.2| + t * x.2 ≤ u x + M * γ x.1) : Near.Inverse.slice u t ∈ Y.Convex := by
  obtain ⟨ρ, B, e, top⟩ := h.exists_ends C
  have z : ρ 0 = 0 := by simpa using e 0 le_rfl 0
  refine C.of_small (M := 1 + 2 * (max M B + 1) / (η / 2)) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT (half_pos p)] with δ one small
  obtain ⟨v, k, l⟩ := h δ one.1
  have a q υ : η / 2 * |υ| ≤ u (q, υ) - t * υ + (max M B + 1) * γ q ∧ η / 2 * |υ| ≤ v (q, υ) - t * υ + (max M B + 1) * γ q := by
    have := C.nonneg q
    constructor <;> linarith [steep (q, υ), (abs_le.1 (l (q, υ))).2, mul_le_mul_of_nonneg_right (le_max_left M B) this, mul_le_mul_of_nonneg_right one.2.le this,
      mul_le_mul_of_nonneg_right small.2.le (abs_nonneg υ), mul_nonneg p.le (abs_nonneg υ)]
  have b q : u (q, 0) - t * 0 ≤ (max M B + 1) * γ q ∧ v (q, 0) - t * 0 ≤ (max M B + 1) * γ q := by
    have := C.nonneg q
    have x := (abs_le.1 (top (q, 0))).2; have y := (abs_le.1 (l (q, 0))).1
    simp only [z, abs_zero] at x y
    constructor <;> linarith [mul_le_mul_of_nonneg_right (le_max_right M B) this, mul_le_mul_of_nonneg_right one.2.le this]
  have low {υ x y : ℝ} (h : η / 2 * |υ| ≤ x + y) : -y ≤ x := by linarith [mul_nonneg p.le (abs_nonneg υ)]
  refine ⟨_, k.slice_mem (t := t) fun q => ⟨_, forall_mem_range.2 fun υ => low (a q υ).2⟩, fun q => ?_⟩
  rw [show δ * (1 + 2 * (max M B + 1) / (η / 2)) * γ q = δ * (γ q + 2 * ((max M B + 1) * γ q) / (η / 2)) by ring, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨iInf_le_add (half_pos p) one.1.le (a q · |>.2) (b q).2 (fun υ => low (a q υ).1) fun υ => by linarith [(abs_le.1 (l (q, υ))).2],
    iInf_le_add (half_pos p) one.1.le (a q · |>.1) (b q).1 (fun υ => low (a q υ).2) fun υ => by linarith [(abs_le.1 (l (q, υ))).1]⟩

theorem exists_whole [Nonempty P] : ∃ Q, Whole Y Q ∧ ∀ x, u x ≤ Q x ∧ Q x ≤ u x + 5 * |x.2| := by
  obtain ⟨ρ, M, e, l⟩ := h.exists_ends C
  have fin : {k : ℤ | ∀ υ, k * υ ≤ ρ υ + 2 * |υ|}.Finite := (finite_Icc ⌈-ρ (-1) - 2⌉ ⌊ρ 1 + 2⌋).subset fun k m =>
    ⟨Int.ceil_le.2 (by have := m (-1); simp at this; linarith), Int.le_floor.2 (by simpa using m 1)⟩
  let v (x : P × ℝ) := u x + 4 * |x.2|
  have lim : IsLimit Y γ v := (h.add (.of_over C.nonneg ((Over.term 4 (zero_mem _)).sup (.term (-4) (zero_mem _))))).congr fun x => by
    simp [v, abs_eq_max_neg, mul_max_of_nonneg]
  have steep k (m : k ∈ fin.toFinset) (x : P × ℝ) : 1 * |x.2| + k * x.2 ≤ v x + M * γ x.1 := by
    simp only [v]; linarith [fin.mem_toFinset.1 m x.2, (abs_le.1 (l x)).1]
  have key (x : P × ℝ) : ∃ k ∈ fin.toFinset, u x - |x.2| - k * x.2 ≤ Near.Inverse.slice v k x.1 := by
    obtain ⟨μ, m⟩ := exists_tangent (h.convexOn x.1) x.2
    have near (υ : ℝ) := abs_le.1 (show |(μ - ⌊μ⌋) * υ| ≤ |υ| from (abs_mul ..).trans_le (mul_le_of_le_one_left (abs_nonneg _)
      (Int.abs_fract.trans_le (Int.fract_lt_one μ).le)))
    refine ⟨⌊μ⌋, fin.mem_toFinset.2 fun υ => ?_, le_ciInf fun υ => by simp only [v]; linarith [m υ, (near υ).1, (near x.2).2, abs_nonneg υ]⟩
    have := nonpos_of_ray (a := μ * υ - ρ υ - |υ|) (b := M * γ x.1 + μ * x.2 - u x) fun c p => by
      have := (abs_le.1 (l (x.1, c * υ))).2
      simp only [e c p, abs_mul, abs_of_nonneg p] at this; linarith [m (c * υ)]
    linarith [(near υ).1]
  have ne : fin.toFinset.Nonempty := (key (Classical.arbitrary _)).imp fun _ => And.left
  refine ⟨_, Over.add (Finset.sup'_mem {Q | Whole Y Q} (fun _ h _ k => Over.sup h k) _ ne _ fun k m =>
    Over.term k (lim.slice_mem C one_pos (steep k m))) whole_abs, fun x => ?_⟩
  rw [Pi.add_apply, Finset.sup'_apply, ← sub_le_iff_le_add, ← le_sub_iff_add_le, Finset.le_sup'_iff, Finset.sup'_le_iff]
  refine ⟨(key x).imp fun k m => ⟨m.1, sub_le_iff_le_add.1 m.2⟩, fun k m => ?_⟩
  have : Near.Inverse.slice v k x.1 ≤ u x + 4 * |x.2| - k * x.2 :=
    ciInf_le (f := fun υ => v (x.1, υ) - k * υ) ⟨-(M * γ x.1), forall_mem_range.2 fun υ => by linarith [steep k m (x.1, υ), abs_nonneg υ]⟩ x.2
  simp only [Int.coe_castAddHom]; linarith

end IsLimit

end FormsAsCovers.Infinity.True.Inverse
