import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Plunnecke
import Gln.GaussianModel.AllRanks.Heights.Embeddings

noncomputable section
namespace FormsAsCovers.Powers.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Finset Filter Topology Real
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {φ : Scaling k} {H : Count.Sizes k} {d : ℕ} {ι : Type} [Finite ι] {X Y : Sys Ω}

structure Cells (k : SubField Ω) (d : ℕ) where
  rich : k.Rich
  e : ℕ
  E : ℕ+ → ℕ+ → Sys Ω
  isCell (q w : ℕ+) : IsCell k (E q w) (((4 * q) ^ e * w) ^ d)

namespace Cells
variable (𝒞 : Cells k d)

abbrev n (q w : ℕ+) : ℝ := ((4 * q) ^ 𝒞.e * w) ^ d

def cost (q w : ℕ+) : Cost k := excess (𝒞.E q w) 𝒞.rich (Λ := 2 * 𝒞.n q w) (by positivity)

theorem eq_corank_mul_hull_sub_for_cost {A : Ω.Sub Unit} (ne : A ≠ ⊤) (q w) : 𝒞.cost q w A = (1 - rk A) * ((sys ⊤ A * 𝒞.E q w).hull k (2 * 𝒞.n q w) - 𝒞.n q w) := by
  have c := 𝒞.isCell q w
  have o := (over_top (k := k)).2 ne
  have p := (Sys.over_sys.1 o).2.2
  rw [hull_mul_eq 𝒞.rich (by positivity) o c.over, c.hull (le_mul_of_one_le_left c.pos.le one_le_two), add_sub_cancel_left, Cost.sys_sys, top_inf_eq,
    ← Count.excess_top_eq_one_sub_rk, mul_div_cancel₀ _ p.ne', cost]

variable (φ H)

def Lipschitz : Class Ω where
  Mem A := ∃ C ≥ 0, ∀ q w, ∀ t > 0, 𝒞.cost q w (φ.emb t A) ≤ C * (𝒞.n q w * (t / w + (1 + t⁻¹) / q))
  top := ⟨0, le_rfl, fun q w t _ => by simp [(𝒞.cost q w).const k.top]⟩
  inf := fun ⟨C, p, h⟩ ⟨C', p', h'⟩ => ⟨C + C', by positivity, fun q w t z => by grw [Hom.map_inf, Cost.inf_le, h q w t z, h' q w t z, ← add_mul]⟩
  map := fun ⟨C, p, h⟩ => ⟨C, p, fun q w t z => by grw [Hom.map_map, Cost.map_le, h q w t z]⟩
  comap := fun ⟨C, p, h⟩ => ⟨C, p, fun q w t z => by grw [Hom.map_comap, Cost.comap_le, h q w t z]⟩

def Tame : Class Ω where
  Mem A := 𝒞.Lipschitz φ A ∧ ∀ h ∈ H, Bdl (h.emb A)
  top := ⟨Class.top _, fun _ _ => by simp⟩
  inf a b := ⟨Class.inf _ a.1 b.1, fun h m => by rw [h.emb.map_inf trivial trivial]; exact Bdl.inf (a.2 h m) (b.2 h m)⟩
  map a := ⟨Class.map _ a.1, fun h m => by rw [h.emb.map_map _ trivial]; exact Bdl.map (a.2 h m)⟩
  comap a := ⟨Class.comap _ a.1, fun h m => by rw [h.emb.map_comap _ trivial]; exact Bdl.comap (a.2 h m)⟩

def IsTame (X : Sys Ω) : Prop := ∃ A ≠ ⊤, 𝒞.Tame φ H A ∧ sys ⊤ A = X

variable {𝒞 φ H}

theorem tame_const {A : Ω.Sub ι} (c : k A) : 𝒞.Tame φ H A :=
  ⟨⟨0, le_rfl, fun q w t _ => by simp [φ.emb_const t c, (𝒞.cost q w).const c]⟩, fun h _ => (h.neutral c).1⟩

theorem tame_perm {A : Ω.Sub ι} (g) : 𝒞.Tame φ H A → 𝒞.Tame φ H (perm g A)
  | ⟨⟨C, p, l⟩, b⟩ => ⟨⟨C, p, by simpa only [SitedFieldEmbedding.map_perm, Cost.perm_eq]⟩, fun h m => by rw [h.emb.map_perm g trivial]; exact Invariant.bdl_perm g (b h m)⟩

theorem tame_flow (sc : ∀ h ∈ H, φ.Scales h) {A : Ω.Sub Unit} {s} (z : 0 < s) : 𝒞.Tame φ H A → 𝒞.Tame φ H (φ.emb s A)
  | ⟨⟨C, p, l⟩, b⟩ => by
    refine ⟨⟨C * (1 + s + s⁻¹), by positivity, fun q w t t0 => ?_⟩, fun h m =>
      (hasSize_zero.1 ((hasSize_of_scale z fun _ => sc h m A z).2 (.of_height_le₂ (b h m) le_rfl))).1⟩
    grw [← φ.emb_mul t0 z, l q w _ (mul_pos t0 z), mul_assoc C, mul_left_comm (1 + s + s⁻¹)]
    gcongr _ * (_ * ?_)
    rw [← sub_nonneg]; ring_nf; positivity

variable (𝒞 φ H) in
def field : SubField Ω := ⟨(𝒞.Tame φ H).closure, fun _ _ => isClosed_closure, fun g _ m => map_mem_closure (perm g).continuous m fun _ => tame_perm g⟩

theorem mem_field {A : Ω.Sub ι} (h : 𝒞.Tame φ H A) : 𝒞.field φ H A := subset_closure h

namespace IsTame

theorem «over» : 𝒞.IsTame φ H X → X.Over k ⊤ | ⟨_, ne, _, e⟩ => e ▸ over_top.2 ne
protected theorem one : 𝒞.IsTame φ H 1 := ⟨⊥, (over_top (k := k)).1 .one, Class.bot _, rfl⟩

protected theorem mul (x : 𝒞.IsTame φ H X) (y : 𝒞.IsTame φ H Y) : 𝒞.IsTame φ H (X * Y) := by
  have o := x.over.mul y.over
  obtain ⟨⟨A, -, a, rfl⟩, B, -, b, rfl⟩ := And.intro x y
  obtain ⟨g, S, on, off⟩ := exists_indep A B
  have e : sys ⊤ (A ⊔ perm g B) = sys ⊤ A * sys ⊤ B := by rw [← sys_perm g ⊤ B, sys_mul (by simp) on (by simp) off]; simp
  exact ⟨_, over_top.1 (e ▸ o), Class.sup _ a (tame_perm g b), e⟩

protected theorem pow (x : 𝒞.IsTame φ H X) : ∀ m : ℕ, 𝒞.IsTame φ H (X ^ m)
  | 0 => .one
  | m + 1 => pow_succ X m ▸ (x.pow m).mul x

protected theorem flow (sc : ∀ h ∈ H, φ.Scales h) {t} (z : 0 < t) : 𝒞.IsTame φ H X → 𝒞.IsTame φ H (φ.flow t X)
  | ⟨A, ne, a, e⟩ => ⟨φ.emb t A, by simpa using (φ.emb t).isometry.injective.ne ne, tame_flow sc z a, by simp [← e]⟩

theorem size : 𝒞.IsTame φ H X → ∃ s, H.Size X s | ⟨_, ne, a, e⟩ => by subst e; exact ⟨_, .of_ht (over_top.2 ne) a.2⟩

theorem relations (x : 𝒞.IsTame φ H X) : ∃ b ≥ 1, ∀ {α : Type} (s : Finset α) (t : α → ℝ) (D : ℝ), s.Nonempty → (∀ i ∈ s, t i ∈ Set.Icc 1 D) →
    HasRelations k (∏ i ∈ s, φ.flow (t i) X) (b * #s ^ (5 * (𝒞.e + 1) * d) * D ^ d) (b / #s) := by
  have o := x.over
  obtain ⟨A, ne, ⟨⟨C, C0, lip⟩, -⟩, rfl⟩ := x
  have ρ : 0 < 1 - rk A := Count.excess_top_eq_one_sub_rk A ▸ (Sys.over_sys.1 o).2.2
  obtain ⟨C, rfl⟩ : ∃ C', C = (1 - rk A) * C' := ⟨C / (1 - rk A), by field_simp⟩
  replace C0 := nonneg_of_mul_nonneg_right C0 ρ
  obtain ⟨B, hB⟩ : ∃ B, B = 39 + 96 * C := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by linarith
  have big : (1 : ℝ) ≤ (4 ^ 𝒞.e * 2) ^ d := mod_cast (by positivity : 0 < (4 ^ 𝒞.e * 2) ^ d)
  refine ⟨B * (4 ^ 𝒞.e * 2) ^ d, one_le_mul_of_one_le_of_one_le B1 big, fun s t D some mem => ?_⟩
  have D1 : 1 ≤ D := some.elim fun i m => (mem i m).1.trans (mem i m).2
  have s0 := some.card_pos
  have := some.to_subtype
  obtain ⟨q, hq⟩ : ∃ q : ℕ+, (q : ℝ) = #s ^ 5 := ⟨⟨#s ^ 5, by positivity⟩, by simp⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ+, (w : ℝ) = #s ^ 5 * ⌈D⌉₊ := ⟨⟨#s ^ 5 * ⌈D⌉₊, by positivity⟩, by simp⟩
  have n0 : 0 < 𝒞.n q w := (𝒞.isCell q w).pos
  have le : 𝒞.n q w ≤ (4 ^ 𝒞.e * 2) ^ d * #s ^ (5 * (𝒞.e + 1) * d) * D ^ d := by
    grw [n, hq, hw, Nat.ceil_le_two_mul (by linarith)]; rw [pow_mul, ← mul_pow, ← mul_pow]; exact le_of_eq (congrArg (· ^ d) (by ring))
  have hull := IsCell.hull_prod_le (n := 𝒞.n q w) (𝒞.isCell q w) 𝒞.rich (V := fun i : s => φ.flow (t i) (sys ⊤ A)) (a := (3 * C + 1) / q) (Λ := 𝒞.n q w * #s)
    (fun _ => φ.over_flow _ o) (fun ⟨i, m⟩ => by
      obtain ⟨t1, tD⟩ := mem i m
      have l := lip q w (t i) (by positivity)
      rw [𝒞.eq_corank_mul_hull_sub_for_cost (by simpa using (φ.emb (t i)).isometry.injective.ne ne), Emb.rk_eq, mul_assoc] at l
      replace l := le_of_mul_le_mul_left l ρ
      have : t i / w ≤ 1 / q := by grw [tD.trans (Nat.le_ceil D), hq, hw]; field_simp; rfl
      grw [this, inv_le_one_of_one_le₀ t1] at l
      rw [φ.flow_sys, show φ.emb (t i) (⊤ : Ω.Sub Unit) = ⊤ by simp]; linear_combination l + (by positivity : 0 < 𝒞.n q w / q)) (by positivity)
  rw [prod_coe_sort s fun i => φ.flow (t i) (sys ⊤ A), Fintype.card_coe, hq] at hull
  have p := Sys.Over.prod (s := s) fun i _ => φ.over_flow (t i) o
  generalize ∏ i ∈ s, φ.flow (t i) (sys ⊤ A) = P, 𝒞.n q w = N at *
  have P0 := p.pos
  obtain ⟨K, sub, lt⟩ := exists_sub p (by positivity) (mul_lt_mul_of_pos_left (c := N * B) (hull.trans_lt (by field_simp; linarith)) P0)
  have less : K.size ≤ P.size := by obtain ⟨_, _, _, -, l, rfl, rfl⟩ := sub; simpa using rk_mono l
  have K0 := K.rank_nonneg
  refine HasRelations.mono (ν := B * N) (ε := B / #s) ⟨K, sub, by linarith [(by positivity : 0 ≤ N * #s * K.rank)], ?_⟩ (by grw [le]; linarith) (by grw [← big, mul_one])
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact le_of_mul_le_mul_left (by linarith) n0

theorem grows (x : 𝒞.IsTame φ H X) : φ.Grows ((5 * 𝒞.e + 7) * d) X := by
  obtain ⟨b, b1, h⟩ := x.relations
  have R := log_nonneg ((one_le_div x.over.pos).2 X.rank_le_size)
  have b0 := log_nonneg b1
  refine ⟨|ent k 1| + (1 + log b + b * log (X.size / X.rank)), fun s t D D1 card mem => ?_⟩
  have D0 := log_nonneg D1
  obtain rfl | some := s.eq_empty_or_nonempty
  · exact le_add_of_nonneg_of_le (by positivity) (le_add_of_le_of_nonneg (le_abs_self _) (by positivity))
  have s1 : (1 : ℝ) ≤ #s := mod_cast some.card_pos
  have o (t) := Sys.Over.prod (s := s) fun i _ => φ.over_flow ((t : _ → ℝ) i) x.over
  have l := (h s (D * t ·) (D ^ 2) some fun i m => ⟨(inv_le_iff_one_le_mul₀' (by positivity)).1 (mem i m).1, by grw [(mem i m).2, sq]⟩).ent_le (o _)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b1 (one_le_pow₀ s1)) (one_le_pow₀ (one_le_pow₀ D1)))
  rw [φ.rank_prod_flow, φ.size_prod_flow, ← div_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at l
  simp only [log_pow, ← mul_assoc (b / _), div_mul_cancel₀ b (one_pos.trans_le s1).ne'] at l
  rw [← φ.ent_flow D (o t), map_prod, prod_congr rfl fun i m => φ.flow_flow (by positivity) (lt_of_lt_of_le (by positivity) (mem i m).1) X]
  grw [l, card]; push_cast; linarith [abs_nonneg (ent k 1)]

theorem dimOver (x : 𝒞.IsTame φ H X) {q : ℝ} (q1 : 1 < q) : φ.DimOver k X q d := fun ε p => by
  obtain ⟨b, b1, h⟩ := x.relations
  refine Eventually.frequently ?_
  filter_upwards [eventually_ne_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat b).eventually_le_const p,
    tendsto_natCast_atTop_atTop.eventually (((isLittleO_pow_exp_pos_mul_atTop (5 * (𝒞.e + 1) * d) p).const_mul_left b).bound one_pos)] with a ne small few
  refine (h (range a) (q ^ ·) (q ^ a) (by simpa) fun i m => ⟨one_le_pow₀ q1.le, pow_le_pow_right₀ q1.le (mem_range.1 m).le⟩).mono ?_ (by simpa)
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), one_mul] at few
  grw [card_range, few]
  rw [← exp_log (x := (q ^ a) ^ d) (by positivity), ← exp_add, log_pow, log_pow]; gcongr 1; linarith

end IsTame

variable (dense : 𝒞.field φ H = ⊤)
include dense

theorem dense_tame : Dense {A : Ω.Sub ι | 𝒞.Tame φ H A} := fun A => dense.ge (X := A) trivial

theorem dimLe : φ.DimLe d := Scaling.dimLe_of_dense 𝒞.rich d.cast_nonneg (dense_tame dense) fun A a ne _ => IsTame.dimOver ⟨A, ne, a, rfl⟩

theorem upLow (sc : ∀ h ∈ H, φ.Scales h) (low : ∃ C : ℕ, ∃ᶠ t : ℝ in atTop, ∃ V, 𝒞.IsTame φ H V ∧ H.Size V (C * t) ∧ H.Gains d C V t) :
    H.UpLow d (𝒞.IsTame φ H) := by
  refine ⟨.mul, fun {A ε} ne e => ?_, ⟨2, fun N t tame two x => ((dimLe dense).up (𝒯 := 𝒞.IsTame φ H) sc .one .mul (fun _ z => .flow sc z) tame two x).imp
    fun O h => ⟨h.1, h.2.1, by linarith [h.2.2]⟩⟩, low⟩
  obtain ⟨B, b, l, ne⟩ := ((mem_closure_iff_frequently.1 (dense_tame dense A)).and_eventually (Eventually.and (Metric.ball_mem_nhds _ e) (eventually_ne_nhds ne))).exists
  have x : 𝒞.IsTame φ H (sys ⊤ B) := ⟨B, ne, b, rfl⟩
  exact ⟨B, _, l, x, x.size.choose_spec⟩

end Cells
end FormsAsCovers.Powers.Cover
