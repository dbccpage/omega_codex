import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.Annihilators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.RowCornerMeasure

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Main Fibres Joint
open Short (Rig Pick cone_congr polarisationWithoutLines)
open Grand.Limit (Divisors IsConvex)

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X} {mid : P → P} {H : (convex P).Convex}

section
variable {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} {U : P → ℝ} (first : IsFirst R.along.toProduct U H) (mem : ∀ e, Line.pole R.along.υ e ∈ Deg H)

def IsFirst.eighth : Line.Levels R.along.lines (polarisationWithoutLines R H) H := first.levels mem ((8⁻¹ : ℝ) • (convex P).polar H)
  ((IsConvex.const_mul (c := 16⁻¹) H.2 (by simp)).congr fun q => show _ = 8⁻¹ * H.1 q - 16⁻¹ * H.1 q by ring) (smul_le_smul_of_nonneg_right (by norm_num) first.large.nonneg)

theorem IsFirst.isEighth : Slow.IsEighthOfPolarisation R.map.base H R.along.toLined ((first.eighth mem).fits.mid (first.eighth mem).h) where
  nef := ⟨Divisors.smul_mem (by simp) (polarisationWithoutLines R H).2, (first.slow.choose_spec.middle.const_mul (c := 8⁻¹) (by simp)).congr fun q =>
    show 8⁻¹ * (2 * H.1 q - H.1 (Short.middle R.along.toProduct q)) = 4⁻¹ * H.1 q - 8⁻¹ * H.1 (Short.middle R.along.toProduct q) by ring⟩
  low := smul_le_smul_of_nonneg_left first.least (show (0 : ℝ) ≤ 8⁻¹ by simp)
  high := let ⟨c, z, near⟩ := ((eventually_ge_atTop 0).and (Global.eventually_near R.along.toProduct H.2)).exists
    ⟨c / 8, by positivity, fun q => show 8⁻¹ * H.1 q ≤ 8⁻¹ * H.1 (Global.middle R.along.toProduct q) + c / 8 * Global.tips R.along.toProduct q by linarith [le_of_abs_le (near q)]⟩
  ends := cone_congr (Short.ends_mem R) (funext fun _ => Finset.sum_apply ..)
  large := first.large

theorem IsFirst.isLarge : Diagonal.IsLarge ((first.eighth mem).fits.mid (first.eighth mem).h).1 :=
  let ⟨c, z, l⟩ := first.large
  ⟨c * 8, by positivity, fun p => le_of_eq_of_le (by simp [R.along.major, R.along.fst_pair, R.along.υ_pair])
    ((l (R.along.pair p 0)).trans_eq (show c * H.1 (R.along.pair p 0) = c * 8 * (8⁻¹ * H.1 (R.along.pair p 0)) by ring))⟩

end

namespace Cuts
set_option maxHeartbeats 800000
variable {s : ℚ} {ρ : Rig w s} {φ : Grand.Exponent (Graph.base G.n)} {guides : Finset (Option ℝ)} (x : Far.Steady.FlatGeometry ι X₀ turn mid ρ φ guides) {pick : Pick w}
  {W : Global.Walls x.R.along.toProduct (ρ.lineTestList pick)} (walls : AreTrue x.R W)

theorem B_mem (l) : B x l ∈ x.R.map.base.cone := add_mem (size_mem x) (add_mem (O_mem x) (sum_parts x l _))

def off (l : ℕ) : P → ℝ := ∑ i, (cut x l i)⁻

omit [Divisors P] in
theorem sub_sum_mem {J : Type} [Fintype J] {K : PointedCone ℝ (P → ℝ)} {a b} {u v : J → P → ℝ} (ha : a ∈ K) (hb : b ∈ K) (h : ∀ i, u i ∈ K) : a + (b + ∑ i, (u i + v i)) - ∑ i, v i ∈ K := by
  rw [Finset.sum_add_distrib, add_sub_assoc, add_sub_assoc, add_sub_cancel_right]; exact add_mem ha (add_mem hb (sum_mem fun i _ => h i))

set_option backward.isDefEq.respectTransparency true in
theorem off_mem (l) : off x l ∈ x.R.map.base.cone ∧ B x l - off x l ∈ x.R.map.base.cone := by
  unfold B off
  exact ⟨sum_mem fun i _ => (parts_mem x l i).2, sub_sum_mem (u := fun i => (cut x l i)⁺) (v := fun i => (cut x l i)⁻) (size_mem x) (O_mem x) fun i => (parts_mem x l i).1⟩

theorem core_le (l) : (x.T.core x.S.blank.ord l)⁻ ≤ off x l := fun p => by
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => x.S.blank.ord (x.T.cut l i) p
  rw [Pi.negPart_apply, Far.Steady.Strip.core, Finset.inf'_apply, e, off, Finset.sum_apply]
  exact Finset.single_le_sum (f := fun i => (cut x l i)⁻ p) (fun _ _ => le_sup_right) (Finset.mem_univ i)

theorem D₀_middle (l j) : D₀ x l j ∘ Global.middle x.R.along.toProduct = (cut x l (.inl false))⁻ + off x l := funext fun p => by
  simp [End.poles, End.lowAnnihilatorOrders, End.tips_middle, ord_middle x, off, cut, Far.Steady.Strip.cut, -Fintype.sum_sum_type]

structure IsAdmissibleTwist (l : ℕ) (b : P → ℝ) (S : ℝ) (u : P → ℝ) : Prop where
  mem : u ∈ x.R.map.base.cone
  le : u ≤ S • (ρ.b.z + off x l)
  less : (3 * S) • b - u ∈ x.R.map.base.cone

variable {x} {l j r : ℕ} {γ t S S' y : ℝ} {V Z D b u v : P → ℝ}

theorem IsAdmissibleTwist.add (h : IsAdmissibleTwist x l b S u) (k : IsAdmissibleTwist x l b S' v) : IsAdmissibleTwist x l b (S + S') (u + v) :=
  ⟨add_mem h.1 k.1, (add_le_add h.2 k.2).trans (add_smul ..).ge, cone_congr (add_mem h.3 k.3)⟩

variable (x) in
theorem fast_mem : ρ.b.z ∈ x.R.map.base.cone := ρ.eq.1 ▸ (IsLevel.fast (R := x.R) (s := s)).mem w.grid.first.1

include walls in
theorem exists_tame : ∃ c ≥ (1 : ℕ), ∀ ⦃l j r γ t V H Z D b⦄, Chosen x.R W (B x l) (D₀ x l j) V r γ t H Z D b → 1 ≤ t →
    ∀ p, ((8 * t)⁻¹ • W.Z + D) (Global.middle x.R.along.toProduct p) ∈ Set.Icc 0 (c * (ρ.b.z p + (x.T.core x.S.blank.ord l)⁻ p)) := by
  obtain ⟨c, tame⟩ := x.tame (Z := W.Z ∘ Global.middle x.R.along.toProduct) walls.low
  refine ⟨⌈(c : ℝ)⌉₊ + Fintype.card (Option (Bool ⊕ x.T.J)), le_add_left Fintype.card_pos, fun l j r γ t V H Z D b h one p => ?_⟩
  obtain ⟨mD, a, ⟨-, a1⟩, eD⟩ := h.extra
  have z0 : 0 ≤ ρ.b.z p := (x.R.mem_cone.1 (fast_mem x)).2 p
  have v := End.poles_middle (f := x.R.along.toProduct) (T := x.T) (ord := x.S.blank.ord) (j := l) (l := j * Real.exp s / 2) p
  rw [show (x.T.core x.S.blank.ord l)⁻ (Global.middle x.R.along.toProduct p) = (x.T.core x.S.blank.ord l)⁻ p by
    simp only [Pi.negPart_apply, Far.Steady.Strip.core, Finset.inf'_apply, ord_middle x]] at v
  refine ⟨add_nonneg (smul_nonneg (by positivity) W.nonneg.2) (x.R.mem_cone.1 mD).2 (Global.middle x.R.along.toProduct p), ?_⟩
  rw [Nat.cast_add, add_mul, eD]
  exact add_le_add ((mul_le_of_le_one_left (W.nonneg.2 _) (inv_le_one_of_one_le₀ (by linarith only [one]))).trans ((tame p).trans
      (mul_le_mul (Nat.le_ceil _) (add_le_add le_rfl (End.core_mono l.zero_le p)) (add_nonneg z0 le_sup_right) (Nat.cast_nonneg _))))
    ((mul_le_of_le_one_left (End.poles_nonneg (by positivity) _) a1).trans (v.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left z0) (Nat.cast_nonneg _))))

variable (h : Chosen x.R W (B x l) (D₀ x l j) V r γ t H Z D b)
include h

theorem long_mem : b ∈ x.R.map.base.cone := cone_congr (add_mem h.long (add_mem (B_mem x l) (fast_mem x)))

theorem above_long (pos : 0 ≤ γ) : Z - (γ • ∑ i, |x.R.along.υ i| + b) ∈ x.R.map.base.cone ∧ Z - b ∈ x.R.map.base.cone := by
  obtain ⟨_, _, -, -, mA, above⟩ := h.above
  rw [show Global.tips x.R.along.toProduct = ∑ i, |x.R.along.υ i| from funext fun p => (Finset.sum_apply p _ (|x.R.along.υ ·|)).symm] at above
  have k := add_mem (add_mem above (ρ.mem_cone x.serves)) (add_mem h.extra.1 mA)
  exact ⟨cone_congr k, cone_congr (add_mem k (x.R.map.base.cone.smul_mem pos (Short.ends_mem x.R)))⟩

theorem IsAdmissibleTwist.mono (k : IsAdmissibleTwist x l b S u) (le : S ≤ S') : IsAdmissibleTwist x l b S' u :=
  ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_right le (x.R.mem_cone.1 (add_mem (fast_mem x) (off_mem x l).1)).2),
    cone_congr (add_mem k.3 (x.R.map.base.cone.smul_mem (mul_nonneg zero_le_three (sub_nonneg.2 le)) (long_mem h)))⟩

theorem isAdmissibleTwist_top (pos : 0 ≤ S) : IsAdmissibleTwist x l b S (S • (ρ.b.z + off x l)) := ⟨x.R.map.base.cone.smul_mem pos (add_mem (fast_mem x) (off_mem x l).1), le_rfl,
  cone_congr (x.R.map.base.cone.smul_mem pos (add_mem (add_mem h.long (off_mem x l).2) (add_mem (long_mem h) (long_mem h))))⟩

include walls in
theorem isAdmissibleTwist_low (card : w.spare.length + w.l.length = Fintype.card ι) (one : 1 ≤ t) (pos : 0 ≤ y) {c : ℝ} (c1 : 1 ≤ c)
    (tame : ∀ p, ((8 * t)⁻¹ • W.Z + D) (Global.middle x.R.along.toProduct p) ∈ Set.Icc 0 (c * (ρ.b.z p + (x.T.core x.S.blank.ord l)⁻ p))) :
    IsAdmissibleTwist x l b (y * c) (y • ((8 * t)⁻¹ • W.Z + D) ∘ Global.middle x.R.along.toProduct) := by
  obtain ⟨⟨-, a, ⟨a0, a1⟩, rfl⟩, comes, rest⟩ := And.intro h.extra walls.comes
  rw [(ρ.length_lineTestList pick).trans card] at rest
  have top := isAdmissibleTwist_top h (mul_nonneg pos (zero_le_one.trans c1)); have cone {u} (m : u ∈ x.R.map.base.cone) := x.R.mem_cone.1 m
  have le : y • ((8 * t)⁻¹ • W.Z + a • D₀ x l j) ∘ Global.middle x.R.along.toProduct ≤ (y * c) • (ρ.b.z + off x l) := fun p => (mul_le_mul_of_nonneg_left ((tame p).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (core_le x l p)) (zero_le_one.trans c1))) pos).trans (mul_assoc ..).ge
  have eq : ((8 * t)⁻¹ • W.Z + a • D₀ x l j) ∘ Global.middle x.R.along.toProduct = (8 * t)⁻¹ • W.Z ∘ Global.middle x.R.along.toProduct + a • ((cut x l (.inl false))⁻ + off x l) :=
    D₀_middle x l j ▸ rfl
  have other : off x l - (cut x l (.inl false))⁻ ∈ x.R.map.base.cone := by
    classical
    exact cone_congr (sum_mem fun i _ => (parts_mem x l i).2) (Finset.sum_erase_eq_sub (Finset.mem_univ _))
  refine ⟨x.R.mem_cone.2 ⟨eq ▸ ((comes.smul (by positivity)).add ((cone (add_mem (parts_mem x l _).2 (off_mem x l).1)).1.smul a0.le)).smul pos, smul_nonneg pos (tame · |>.1)⟩, le,
    x.R.mem_cone.2 ⟨?_, (cone top.less).2.trans (sub_le_sub_left le _)⟩⟩
  have under := add_mem (add_mem h.long (off_mem x l).2) (fast_mem x)
  exact Short.comes_congr (((((cone h.walls).1.add rest).add (comes.smul (sub_nonneg.2 (inv_le_one_of_one_le₀ (show 1 ≤ 8 * t by linarith only [one]))))).add
    (((cone (add_mem (add_mem under under) other)).1.add ((cone (add_mem (parts_mem x l (.inl false)).2 (off_mem x l).1)).1.smul (sub_nonneg.2 a1))).add
      ((cone (long_mem h)).1.smul (mul_nonneg zero_le_three (sub_nonneg.2 c1))))).smul pos) (by
    rw [eq]; ext; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]; ring)

end Cuts
end FormsAsCovers.Summit.Far.Long
