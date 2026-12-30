import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.RealPolytopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.SiuInequality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume
import Gln.GaussianModel.FormsAsCovers.Sheaf.Growth.UniformBound

namespace FormsAsCovers.Summit.Model
open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Filter Topology Finset

variable {P P' ι : Type} [Divisors P] [Divisors P'] {d d' k : ℕ} {X : Model P d} {X' : Model P' d'} {A B U Z a b f s u v : P → ℝ} {c t : ℝ} {π : (P → ℝ) → P' → ℝ}

@[local fun_prop] theorem convex_add (a : IsConvex A) (b : IsConvex B) : IsConvex (A + B) := a.add b

@[local fun_prop] theorem convex_natCast (n : ℕ) (a : IsConvex A) : IsConvex ((n : ℝ) • A) := a.const_mul n.cast_nonneg

theorem vol_add_unit (a : IsConvex A) (m : u ∈ units P) : X.vol (A + u) = X.vol A :=
  have c := a.add (.of_unit m)
  le_antisymm ((Effective.of_convex (.of_unit (by simpa))).vol_le c a) ((Effective.of_convex (.of_unit (by simpa))).vol_le a c)

theorem isBig_chart (n : ℕ) : X.IsBig ((X.chart n).H ∘ X.val n) :=
  ⟨X.isConvex (X.chart n).polytope, fun _ => let ⟨_, z, l⟩ := (X.chart n).absorbs 0; nonneg_of_mul_nonneg_right (by simpa using l _) z,
    (X.chart n).variety.vol_pos.trans_eq (X.vol_eq (X.chart n).polytope)⟩

variable (X s) in
structure IsSegment : Prop where
  nonneg : 0 ≤ s
  ends : ∃ u ∈ X.charted, ∃ v ∈ X.charted, u ⊔ v = s

theorem isSegment_abs (h : u ∈ X.charted) : X.IsSegment |u| := ⟨abs_nonneg u, _, h, _, neg_mem h, rfl⟩

theorem isSegment_pos (h : u ∈ X.charted) : X.IsSegment (u ⊔ 0) := ⟨le_sup_right, _, h, _, zero_mem _, rfl⟩

namespace IsSegment
variable (h : X.IsSegment s)
include h

theorem convex : IsConvex s := let ⟨_, a, _, b, e⟩ := h.ends; e ▸ Divisors.sup_mem (Divisors.unit_mem (charted_le a)) (Divisors.unit_mem (charted_le b))

theorem areShapes : X.AreShapes fun _ : ι => s := let ⟨_, a, _, b, e⟩ := h.ends; e ▸ .sup (.unit a) (.unit b)

theorem smul (z : 0 ≤ c) : X.IsSegment (c • s) := let ⟨_, a, _, b, e⟩ := h.ends
  ⟨smul_nonneg z h.1, _, Submodule.smul_mem _ c a, _, Submodule.smul_mem _ c b, e ▸ funext fun _ => (mul_max_of_nonneg _ _ z).symm⟩

theorem pull {ρ : P' → P} (f : X.Hom X' (· ∘ ρ)) : X'.IsSegment (s ∘ ρ) :=
  let ⟨_, a, _, b, e⟩ := h.ends; ⟨fun _ => h.1 _, _, f.mem_charted a, _, f.mem_charted b, e ▸ rfl⟩

theorem vol_eq (a : IsConvex A) (j : ℕ) : X.vol (A + (j : ℝ) • s) = X.vol A + j * (X.vol (A + s) - X.vol A) := by
  obtain ⟨u, mu, v, mv, rfl⟩ := h.ends
  obtain ⟨φ, l⟩ : ∃ φ : ∀ n, X.E n, ∀ᶠ n : ℕ in atTop, ∀ p, |X.val n p (φ n) - (u - v) p| ≤ 1 / (n + 1) * majorant p := by
    refine Filter.skolem.1 ((eventually_isShape (sub_mem mu mv)).mono fun n k => (?_ : ∃ φ, ∀ p, |X.val n p φ - (u - v) p| ≤ 1 / (n + 1) * majorant p))
    obtain ⟨s, ne, one, l⟩ := k (1 / (n + 1)) (by positivity)
    obtain ⟨φ, rfl⟩ := card_eq_one.1 (one.antisymm ne.card_pos)
    exact ⟨φ, by simpa [abs_sub_comm] using l⟩
  have near : X.Near ((u - v) ⊔ 0) fun n => Toric.seg (φ n) := Near.sup ⟨.of_unit (charted_le (sub_mem mu mv)), fun _ => isPolytope_unit _, fun ε z =>
    Nat.hyperfilter_le_atTop ((l.and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z)).mono fun n k p =>
      (k.1 p).trans (mul_le_mul k.2 (X.le_weak p) (majorant_pos p).le z.le))⟩ .zero
  obtain ⟨Q, q⟩ := X.exists_near a
  have lim (j : ℕ) : Tendsto (fun n => (X.chart n).variety.vol (Q n + j • Toric.seg (φ n))) late (𝓝 (X.vol (A + (j : ℝ) • (u ⊔ v)))) := by
    have k := q.add (near.smul (t := fun _ => j) (by simp) tendsto_const_nhds)
    convert k.tendsto using 2
    · simp [Nat.cast_smul_eq_nsmul]
    rw [← vol_add_unit k.convex (Submodule.smul_mem _ (j : ℝ) (charted_le mv)), add_assoc, Rat.cast_natCast, ← smul_add, sup_add, sub_add_cancel, zero_add]
  have one := lim 1
  simp only [Nat.cast_one, one_smul] at one
  exact tendsto_nhds_unique (lim j) ((q.tendsto.add ((one.sub q.tendsto).const_mul _)).congr fun n => (FormsAsCovers.Sheaf.Growth.vol_nsmul_seg _ (q.polytope n) ..).symm)

theorem vol_le (a : IsConvex A) (one : 1 ≤ t) : X.vol (A + t • s) ≤ 2 * t * X.vol (A + s) := by
  have c := h.convex
  grw [Free.vol_mono X (D := A + t • s) (D' := A + (⌈t⌉₊ : ℝ) • s) (a.add (c.const_mul (by positivity))) (by fun_prop)
    (add_le_add_right (smul_le_smul_of_nonneg_right (Nat.le_ceil t) h.1) _), h.vol_eq a]
  nlinarith [Free.vol_nonneg X a, Free.vol_nonneg X (convex_add a c), Nat.le_ceil t, Nat.ceil_lt_add_one (zero_le_one.trans one)]

theorem bilinear (k : X.IsSegment b) (a : IsConvex A) : ∃ τ : ℝ, ∀ x y : ℕ, X.vol (A + (x : ℝ) • s + (y : ℝ) • b) =
    X.vol A + x * (X.vol (A + s) - X.vol A) + y * (X.vol (A + b) - X.vol A) + x * y * τ := by
  have := h.convex; have := k.convex
  refine ⟨X.vol (A + b + s) - X.vol (A + b) - X.vol (A + s) + X.vol A, fun x y => ?_⟩
  rw [k.vol_eq (by fun_prop), add_right_comm A, h.vol_eq a, h.vol_eq (by fun_prop)]; ring

theorem le_vol (a : IsConvex A) : 0 ≤ X.vol (A + s) - X.vol A := sub_nonneg.2 (Free.vol_mono X a (a.add h.convex) (le_add_of_nonneg_right h.1))

end IsSegment

theorem vol_box_le {s : ι → P → ℝ} (h : ∀ j, X.IsSegment (s j)) {t : ι → ℝ} (one : ∀ j, 1 ≤ t j) (S : Finset ι) (a : IsConvex A) :
    X.vol (A + ∑ j ∈ S, t j • s j) ≤ (∏ j ∈ S, 2 * t j) * X.vol (A + ∑ j ∈ S, s j) := by
  have z j := zero_le_one.trans (one j)
  induction S using Finset.cons_induction generalizing A with
  | empty => simp
  | cons j S _ ih =>
  have := z j
  rw [sum_cons, sum_cons, prod_cons, ← add_assoc, ← add_assoc, add_right_comm]
  grw [(h j).vol_le (convex_add a ((convex P).Convex.sum_mem fun j _ => ((h j).smul (z j)).convex)) (one j), add_right_comm, ih (convex_add a (h j).convex), mul_assoc (2 * t j)]

variable (X k Z) in
def Spans : Prop := ∃ U, IsConvex U ∧ ∃ c > (0 : ℝ), ∀ N : ℕ, c * N ^ k ≤ X.vol (U + (N : ℝ) • Z)

theorem Spans.exists (big : X.IsBig U) (z : IsConvex Z) : X.Spans k Z → ∃ c > (0 : ℝ), ∀ N : ℕ, c * N ^ k ≤ X.vol (U + (N : ℝ) • Z) := by
  rintro ⟨A, a, c, pos, le⟩
  obtain ⟨t, eff, p, one⟩ := ((big.eventually_smul a).and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨t ^ d * c, by positivity, fun N => ?_⟩
  have x := convex_natCast N z
  grw [mul_assoc, le, ← X.vol_smul (convex_add a x) p.le]
  exact ((eff.add (.of_convex (Divisors.smul_mem (sub_nonneg.2 one.le) x))).mono (le_of_eq (by module))).vol_le ((a.add x).const_mul p.le) (big.convex.add x)

theorem Spans.box [Fintype ι] {s : ι → P → ℝ} (span : X.Spans (Fintype.card ι) (∑ j, s j)) (h : ∀ j, X.IsSegment (s j)) (big : X.IsBig U) :
    ∃ c > 0, ∀ t : ι → ℝ, (∀ j, 0 < t j) → c * ∏ j, t j ≤ X.vol (U + ∑ j, t j • s j) := by
  obtain ⟨c, pos, le⟩ := span.exists big ((convex P).Convex.sum_mem fun j _ => (h j).convex)
  refine ⟨c / 2 ^ Fintype.card ι, by positivity, fun t z => ?_⟩
  obtain ⟨N, p, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop (t j))).exists
  have := vol_box_le (fun j => (h j).smul (z j).le) (fun j => (one_le_div (z j)).2 (l j)) univ big.convex
  simp only [smul_smul, div_mul_cancel₀ _ (z _).ne', ← smul_sum, prod_mul_distrib, prod_div_distrib, prod_const, card_univ] at this
  have q := prod_pos (s := univ) fun j _ => z j
  grw [(le_div_iff₀ (by positivity)).2 ((le N).trans this)]
  exact le_of_eq (by field_simp)

theorem Spans.line (z : IsConvex Z) : X.Spans k Z → X.line.Spans (k + 1) (Z ∘ Prod.fst + Near.Line.pt) := fun ⟨U, u, c, pos, le⟩ =>
  ⟨U ∘ Prod.fst, Line.isConvex_fst u, c, pos, fun N => by
    grw [pow_succ, ← mul_assoc, le, mul_comm, ← X.vol_line_pt (by fun_prop) N.cast_nonneg, smul_add, ← add_assoc]; rfl⟩

variable (X Z v) in
def Covers : Prop := ∃ C : ℕ, ∀ ⦃U⦄, X.IsBig U → X.Effective (U + (C : ℝ) • Z - v)

theorem Effective.natCast (h : X.Effective v) (n : ℕ) : X.Effective ((n : ℝ) • v) := by
  simpa [Nat.cast_smul_eq_nsmul] using Effective.sum (s := range n) fun _ _ => h

namespace Covers

theorem of_le (z : 0 ≤ Z) (m : u ∈ units P) (l : v ≤ u + c • Z) : X.Covers Z v := ⟨⌈c⌉₊, fun U big => (Effective.of_convex (.of_unit (neg_mem m))).mono fun p => by
  have := l p; have := big.nonneg p; have := mul_le_mul_of_nonneg_right (Nat.le_ceil c) (z p); dsimp at *; linarith⟩

theorem mono (h : X.Covers Z v) (l : u ≤ v) : X.Covers Z u := h.imp fun _ k _ big => (k big).mono (sub_le_sub_left l _)

theorem add : X.Covers Z u → X.Covers Z v → X.Covers Z (u + v) := fun ⟨C, h⟩ ⟨C', k⟩ =>
  ⟨C + C', fun _ big => ((h (big.smul one_half_pos)).add (k (big.smul one_half_pos))).mono (le_of_eq (by module))⟩

theorem scale (z : 0 ≤ Z) (p : 0 ≤ v) : X.Covers Z v → ∃ C : ℕ, ∀ ⦃U⦄, X.IsBig U → ∀ N ≥ (1 : ℝ), X.Effective (U + (C * N) • Z - N • v) := fun ⟨C, h⟩ =>
  ⟨2 * C, fun U big N one => by
    have pos : (0 : ℝ) < ⌈N⌉₊ := by positivity
    refine ((h (big.smul (inv_pos.2 pos))).natCast ⌈N⌉₊).mono ?_
    rw [smul_sub, smul_add, smul_inv_smul₀ pos.ne', smul_smul]
    gcongr _ + ?_ • _ - ?_ • _
    exacts [by push_cast; nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans one), C.cast_nonneg (α := ℝ)], Nat.le_ceil N]⟩

theorem trans : X.Covers A v → X.Covers Z A → X.Covers Z v := fun ⟨C, h⟩ ⟨C', k⟩ => ⟨C * C', fun U big =>
  have small := big.smul (c := (C + 1)⁻¹) (by positivity)
  ((h small).add ((k small).natCast C)).mono (le_of_eq (by match_scalars <;> field_simp <;> ring))⟩

theorem negligible (z : 0 ≤ Z) : X.Covers Z v → X.Negligible Z v := fun ⟨C, h⟩ _ big =>
  (eventually_ge_atTop (C : ℝ)).mono fun _ _ => (h big).mono (by gcongr)

theorem pull (h : X.Covers Z v) (f : X.Hom X' π) : X'.Covers (π Z) (π v) := h.imp fun C k U big => by
  obtain ⟨t, x, p⟩ := ((big.eventually_smul (f.isPull.convex X.isConvex_first)).and eventually_mem_nhdsWithin).exists
  refine (x.add ((k (X.isBig_first.smul p)).pull f)).mono (le_of_eq ?_)
  change U - t • f.isPull.linear _ + f.isPull.linear _ = U + (C : ℝ) • f.isPull.linear _ - f.isPull.linear _
  simp only [map_sub, map_add, map_smul]; abel

end Covers

theorem Spans.covers (span : X.Spans k Z) (z : IsConvex Z) (cv : IsConvex v) (big : X.IsBig U) (le : ∀ᶠ N : ℕ in atTop, X.vol (U + (N : ℝ) • (Z + v)) ≤ t * N ^ k) :
    X.Covers Z v := by
  obtain ⟨c, pos, ge⟩ := span.exists big z
  obtain ⟨C, one, lt⟩ := ((eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (t / c))).exists
  have u := big.convex
  refine ⟨C, fun W large => ?_⟩
  obtain ⟨N, p, le, eff⟩ := ((eventually_gt_atTop 0).and (le.and ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually
    (large.eventually_smul (convex_natCast C u))))).exists
  have a : IsConvex (U + (N : ℝ) • Z) := by fun_prop
  have b : IsConvex ((C : ℝ)⁻¹ • (N : ℝ) • v) := (convex_natCast N cv).const_mul (by simp)
  have r : 0 < (C / N : ℝ) := by positivity
  refine (eff.add (.sub (Divisors.smul_mem r.le a) (Divisors.smul_mem r.le b) ?_)).mono (le_of_eq (by dsimp; match_scalars <;> field_simp; ring))
  have := vol_add_smul_le (X := X) a (convex_natCast N cv) (t := (C : ℚ)⁻¹) (by simp) (Nat.cast_inv_le_one C)
  rw [← smul_add, X.vol_smul (convex_add a b) r.le, X.vol_smul a r.le, mul_left_comm]
  push_cast at this
  gcongr _ * ?_
  grw [this, add_assoc, ← smul_add, le, two_mul, add_lt_add_iff_left, ← ge, ← mul_assoc]
  gcongr
  rwa [inv_mul_lt_iff₀ (by positivity), ← div_lt_iff₀ pos]

theorem Negligible.vol_le (h : X.Negligible Z v) (z : IsConvex Z) (cv : IsConvex v) (big : X.IsBig U) :
    ∀ᶠ N : ℕ in atTop, X.vol (U + (N : ℝ) • Z + v) ≤ 2 ^ d * X.vol (U + (N : ℝ) • Z) := (tendsto_natCast_atTop_atTop.eventually (h big)).mono fun N k => by
  have a := convex_add big.convex (convex_natCast N z)
  rw [← X.vol_smul a zero_le_two]
  exact (k.mono (le_of_eq (by module))).vol_le (a.add cv) (a.const_mul zero_le_two)

variable (hf : X.IsSegment f) (ha : X.IsSegment a) (span : X.Spans 2 (f + a))
include hf ha span

theorem Spans.pair (big : X.IsBig U) : ∃ c > (0 : ℝ), ∀ x > (0 : ℝ), ∀ y > (0 : ℝ), c * (x * y) ≤ X.vol (U + x • f + y • a) :=
  (Spans.box (s := ![f, a]) (by simpa) (Fin.forall_fin_two.2 ⟨hf, ha⟩) big).imp fun _ => .imp_right fun l x p y q => by
    simpa [add_assoc] using l ![x, y] (Fin.forall_fin_two.2 ⟨p, q⟩)

theorem Spans.not_negligible : ¬X.Negligible f a := fun h => by
  have big := X.isBig_first
  obtain ⟨c, pos, le⟩ := span.pair hf ha big
  obtain ⟨y, p, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop pos).eventually_gt_atTop (2 ^ d * (2 * X.vol (X.first + f))))).exists
  obtain ⟨N, one, l⟩ := ((eventually_ge_atTop 1).and ((h.smul hf.1 ha.1 y).vol_le hf.convex (ha.smul p.le).convex big)).exists
  grw [← le N (by positivity) y p, hf.vol_le big.convex (mod_cast one)] at l
  have := mul_lt_mul_of_pos_left lt (show (0 : ℝ) < N by positivity)
  dsimp at this; linarith

theorem Spans.of_not_negligible (hb : X.IsSegment b) (h : ¬X.Negligible f b) : X.Spans 2 (f + b) := by
  contrapose h
  intro U big
  obtain ⟨τ, e⟩ := hf.bilinear hb big.convex
  have flat : τ ≤ 0 := not_lt.1 fun z => h ⟨U, big.convex, τ, z, fun N => by
    rw [smul_add, ← add_assoc, e]
    linarith [big.pos, mul_nonneg N.cast_nonneg (hf.le_vol big.convex), mul_nonneg N.cast_nonneg (hb.le_vol big.convex)]⟩
  have half := big.smul one_half_pos
  obtain ⟨⟨c, pos, le⟩, y, eff, p⟩ := And.intro (span.pair hf ha half) ((half.eventually_smul ha.convex).and eventually_mem_nhdsWithin).exists
  obtain ⟨N, z, lt⟩ := ((eventually_gt_atTop 0).and (((tendsto_natCast_atTop_atTop.atTop_mul_const p).const_mul_atTop pos).eventually_gt_atTop (X.vol (U + b)))).exists
  have x := convex_natCast N hf.convex
  have more := lt.trans_le ((le N (by positivity) y p).trans ((eff.mono (le_of_eq (by module))).vol_le
    (convex_add (convex_add half.convex x) (ha.smul p.le).convex) (convex_add big.convex x)))
  have siu_theorem := Effective.sub (X := X) (convex_add big.convex x) hb.convex <| by
    have a := e N 0; have b := e N 1
    simp only [Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, add_zero] at a b
    linarith [big.pos, mul_nonpos_of_nonneg_of_nonpos N.cast_nonneg flat]
  exact (eventually_ge_atTop (N : ℝ)).mono fun _ _ => siu_theorem.mono (by have := hf.1; gcongr)

theorem Spans.exists_le (hb : X.IsSegment b) (h : X.Negligible (f + a) b) : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, X.vol (X.first + (N : ℝ) • (f + a + b)) ≤ C * N ^ 2 := by
  have u := X.isConvex_first; have z := convex_add hf.convex ha.convex
  have quad {A} (c : IsConvex A) : ∃ τ C : ℝ, ∀ N ≥ (1 : ℕ), τ * N ^ 2 ≤ X.vol (A + (N : ℝ) • (f + a)) ∧ X.vol (A + (N : ℝ) • (f + a)) ≤ τ * N ^ 2 + C * N := by
    obtain ⟨τ, e⟩ := hf.bilinear ha c
    refine ⟨τ, X.vol (A + f) + X.vol (A + a), fun N one => ?_⟩
    rw [smul_add, ← add_assoc, e]; rify at one
    constructor <;> nlinarith [Free.vol_nonneg X c, hf.le_vol c, ha.le_vol c]
  obtain ⟨⟨τ, C, x⟩, τ', C', y⟩ := And.intro (quad u) (quad (convex_add u hb.convex))
  have e (N j : ℕ) := add_right_comm X.first _ b ▸ hb.vol_eq (convex_add u (convex_natCast N z)) j
  have flat : τ' ≤ τ := not_lt.1 fun lt => by
    obtain ⟨j, big⟩ := exists_nat_gt (2 ^ d * τ / (τ' - τ))
    rw [div_lt_iff₀ (sub_pos.2 lt), ← sub_pos] at big
    obtain ⟨N, one, l, late⟩ := ((eventually_ge_atTop 1).and (((h.smul (add_nonneg hf.1 ha.1) hb.1 j).vol_le z (convex_natCast j hb.convex) X.isBig_first).and
      ((tendsto_natCast_atTop_atTop.const_mul_atTop big).eventually_gt_atTop ((2 ^ d + j) * C)))).exists
    linarith [e N j, Free.vol_nonneg X (convex_add u (convex_natCast N z)), mul_le_mul_of_nonneg_left (y N one).1 j.cast_nonneg,
      mul_le_mul_of_nonneg_left (x N one).2 (show (0 : ℝ) ≤ 2 ^ d + j by positivity), mul_lt_mul_of_pos_left late (show (0 : ℝ) < N by positivity)]
  refine ⟨τ + C' + |C|, (eventually_ge_atTop 1).mono fun N one => ?_⟩
  obtain ⟨⟨lo, hi⟩, -, top⟩ := And.intro (x N one) (y N one)
  grw [flat] at top
  rw [smul_add, ← add_assoc, e]
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub top lo) N.cast_nonneg, mul_le_mul (le_abs_self C) (le_self_pow₀ (Nat.one_le_cast.2 one) two_ne_zero) N.cast_nonneg (abs_nonneg C)]

end FormsAsCovers.Summit.Model
