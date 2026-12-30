import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.SiuInequality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main

namespace FormsAsCovers.Summit.Model
open Grand Grand.Limit Filter Topology
open FormsAsCovers.Graph (IsDivisor)

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {A U Z v w : P → ℝ} {S S' : ℕ → P → ℝ}

theorem IsBig.eventually_near (large : X.IsBig U) (a : IsConvex A) : ∀ᶠ ε in 𝓝[>] 0, ∀ V, IsConvex V → (∀ p, |V p - A p| ≤ ε * X.weak p) →
    X.Effective (U - (V - A)⁺) ∧ X.Effective (U - (A - V)⁺) := by
  obtain ⟨U, big, rfl⟩ : ∃ W, X.IsBig W ∧ (d + 1) • W = U :=
    ⟨_, large.smul (c := (d + 1 : ℕ)⁻¹) (by positivity), by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)]⟩
  have pos := big.pos
  obtain ⟨δ, z, h⟩ := X.vol_near (Divisors.add_mem a big.convex) (X.vol U / 3) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT z] with ε m V v l
  replace l p := (l p).trans (mul_le_mul_of_nonneg_right m.2.le (X.weak_pos p).le)
  have x := abs_le.1 (h (V ⊔ A + U) ((v.max a).add big.convex) fun p => by have := l p; dsimp; grind)
  have y := abs_le.1 (h (V + U) (v.add big.convex) (by simpa using l))
  exact ⟨.of_vol v a big.convex (by linarith), .of_vol a v big.convex (by rw [sup_comm]; linarith)⟩

theorem IsBig.eventually_smul (big : X.IsBig U) (a : IsConvex A) : ∀ᶠ t : ℝ in 𝓝[>] 0, X.Effective (U - t • A) := by
  obtain ⟨⟨ε, h, z⟩, M, pos, le⟩ := And.intro ((big.eventually_near (A := 0) .zero).and eventually_mem_nhdsWithin).exists (X.exists_le_weak a)
  filter_upwards [Ioo_mem_nhdsGT (div_pos z pos)] with t ⟨p, l⟩
  refine (h (t • A) (a.const_mul p.le) fun q => ?_).1.mono (sub_le_sub_left (by simpa using le_posPart _) _)
  have := X.weak_pos q
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, abs_mul, abs_of_pos p]
  grw [le, ← mul_assoc, (lt_div_iff₀ pos).1 l]

variable (X) in
def Negligible (Z v : P → ℝ) : Prop := ∀ ⦃U⦄, X.IsBig U → ∀ᶠ N : ℝ in atTop, X.Effective (U + N • Z - v)

namespace Negligible

theorem mono (h : X.Negligible Z v) (l : w ≤ v) : X.Negligible Z w := fun _ big => (h big).mono fun _ k => k.mono (sub_le_sub_left l _)

theorem of_le {c : ℝ} (z : 0 ≤ Z) (h : X.Effective (c • Z - v)) : X.Negligible Z v := fun _ big => (eventually_ge_atTop c).mono fun _ l =>
  h.mono (sub_le_sub_right (le_add_of_nonneg_of_le big.nonneg (smul_le_smul_of_nonneg_right l z)) _)

theorem zero (z : 0 ≤ Z) : X.Negligible Z 0 := of_le (c := 0) z (.of_nonneg (by simp))

theorem add (h : X.Negligible Z v) (k : X.Negligible Z w) : X.Negligible Z (v + w) := fun _ big =>
  have half := big.smul one_half_pos
  ((tendsto_id.atTop_div_const two_pos).eventually ((h half).and (k half))).mono fun _ x => (x.1.add x.2).mono (le_of_eq (by dsimp; module))

theorem smul (h : X.Negligible Z v) (z : 0 ≤ Z) (p : 0 ≤ v) (c : ℝ) : X.Negligible Z (c • v) :=
  have all (n : ℕ) : X.Negligible Z (n • v) := n.rec (by simpa using zero z) fun n ih => succ_nsmul v n ▸ ih.add h
  (all ⌈c⌉₊).mono (Nat.cast_smul_eq_nsmul ℝ _ v ▸ smul_le_smul_of_nonneg_right (Nat.le_ceil c) p)

theorem trans (h : X.Negligible A v) (k : X.Negligible Z A) (a : 0 ≤ A) (z : 0 ≤ Z) : X.Negligible Z v := fun _ big =>
  have half := big.smul one_half_pos
  let ⟨c, x⟩ := (h half).exists
  (k.smul z a c half).mono fun _ y => (x.add y).mono (le_of_eq (by module))

theorem pull {X' : Model P' d'} {π} (h : X.Negligible Z v) (f : X.Hom X' π) : X'.Negligible (π Z) (π v) := fun U big => by
  obtain ⟨t, x, p⟩ := ((big.eventually_smul (f.isPull.convex X.isConvex_first)).and eventually_mem_nhdsWithin).exists
  refine (h (X.isBig_first.smul p)).mono fun N y => (x.add (y.pull f)).mono (le_of_eq ?_)
  change U - t • f.isPull.linear _ + f.isPull.linear _ = U + N • f.isPull.linear _ - f.isPull.linear _
  simp only [map_sub, map_add, map_smul]; abel

theorem scale (h : X.Negligible Z v) (big : X.IsBig U) {θ : ℝ} (p : 0 < θ) : ∀ᶠ N : ℝ in atTop, X.Effective (θ • (U + N • Z) - v) :=
  ((tendsto_id.const_mul_atTop p).eventually (h (big.smul p))).mono fun _ k => k.mono (le_of_eq (by dsimp; module))

end Negligible

variable (X S) in
def Exhausts : Prop := ∀ ⦃δ : ℝ⦄ ⦃u U⦄, 0 < δ → IsDivisor u → u ≤ δ • X.weak → X.IsBig U → ∀ᶠ k in atTop, X.Effective (U - (u - δ • S k)⁺)

theorem Exhausts.mono (h : X.Exhausts S) (l : S ≤ S') : X.Exhausts S' := fun _ _ _ p div le big => (h p div le big).mono fun k x =>
  x.mono (sub_le_sub_left (posPart_mono (sub_le_sub_left (smul_le_smul_of_nonneg_left (l k) p.le) _)) _)

theorem exhausts_of_gap {Q : (P → ℝ) → Prop} (poly : ∀ {K}, Q K → IsConvex K) (dense : ∀ {A}, IsConvex A → ∀ ε > 0, ∃ K, Q K ∧ ∀ p, |K p - A p| ≤ ε * X.weak p)
    (cv : ∀ k, IsConvex (S k)) (mono : Monotone S)
    (gap : ∀ {V B U}, Q V → Q B → Q U → V ≤ B + X.weak → ∀ ε > 0, ∃ k, X.vol (V ⊔ (B + S k) + U) < X.vol (B + S k + U) + ε) : X.Exhausts ((2 : ℝ) • S) := by
  rintro δ u U pos ⟨B, dom⟩ le big
  have approx {A r} (a : IsConvex A) (z : 0 < r) {e : (P → ℝ) → Prop} (h : ∀ᶠ ε in 𝓝[>] 0, ∀ V, IsConvex V → (∀ p, |V p - A p| ≤ ε * X.weak p) → e V) {η} (q : 0 < η) :
      ∃ K, Q K ∧ e (r • K) ∧ ∀ p, |r * K p - A p| ≤ η * X.weak p := by
    obtain ⟨ε, h, x, y⟩ := (h.and (Ioo_mem_nhdsGT q)).exists
    obtain ⟨K, k, l⟩ := dense (a.const_mul (inv_pos.2 z).le) (ε / r) (by positivity)
    replace l p : |r * K p - A p| ≤ ε * X.weak p := by
      rw [← mul_inv_cancel_left₀ z.ne' (A p), ← mul_sub, abs_mul, abs_of_pos z]; grw [l]; exact le_of_eq (by field_simp)
    exact ⟨K, k, h _ ((poly k).const_mul z.le) l, fun p => (l p).trans (mul_le_mul_of_nonneg_right y.le (X.weak_pos p).le)⟩
  replace big := big.smul (c := 4⁻¹) (by norm_num)
  have r : 0 < 2 * δ := by positivity
  obtain ⟨η, z, near⟩ := X.vol_near big.convex _ (half_pos big.pos)
  obtain ⟨V, v, ⟨-, x⟩, lV⟩ := approx dom.1 r (big.eventually_near dom.1) (half_pos pos)
  obtain ⟨K, k, ⟨y, -⟩, lK⟩ := approx dom.convex r (big.eventually_near dom.convex) (half_pos pos)
  obtain ⟨W, w, ⟨e, -⟩, lW⟩ := approx (r := (d + 1) * (2 * δ)) big.convex (by positivity) (big.eventually_near big.convex) z
  have wide : 0 < X.vol W := by
    have := neg_le_of_abs_le (near (((d + 1) * (2 * δ)) • W) ((poly w).const_mul (by positivity)) lW)
    rw [X.vol_smul (poly w) (by positivity)] at this
    exact pos_of_mul_pos_right (a := ((d + 1) * (2 * δ)) ^ d) (by linarith [big.pos]) (by positivity)
  obtain ⟨j, lt⟩ := gap v k w (fun p => le_of_mul_le_mul_left (by have := le p; dsimp at *; linarith [abs_le.1 (lV p), abs_le.1 (lK p)]) r) _ wide
  have b : IsConvex (K + S j) := (poly k).add (cv j)
  have siu_theorem := Effective.of_vol (X := X) (A := (2 * δ) • V) (B := (2 * δ) • (K + S j)) (U := (2 * δ) • W) ((poly v).const_mul r.le) (b.const_mul r.le) ((poly w).const_mul r.le) <| by
    rw [show (2 * δ) • V ⊔ (2 * δ) • (K + S j) = (2 * δ) • (V ⊔ (K + S j)) from funext fun _ => (mul_max_of_nonneg _ _ r.le).symm, ← smul_add, ← smul_add,
      X.vol_smul (Divisors.add_mem (Divisors.sup_mem (poly v) b) (poly w)) r.le, X.vol_smul (Divisors.add_mem b (poly w)) r.le, X.vol_smul (poly w) r.le, ← mul_add]
    gcongr
  refine (eventually_ge_atTop j).mono fun i l => (((x.add y).add e).add siu_theorem).mono fun p => ?_
  have := mul_le_mul_of_nonneg_left (mono l p) pos.le
  simp only [Pi.posPart_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have key {a b c e : ℝ} (l : e ≤ a + b + c) : e⁺ ≤ a⁺ + b⁺ + c⁺ := sup_le (by linarith [le_posPart a, le_posPart b, le_posPart c]) (by positivity)
  have := key (a := B p + u p - 2 * δ * V p) (b := 2 * δ * K p - B p) (c := 2 * δ * V p - 2 * δ * (K p + S j p)) (e := u p - δ * (2 * S i p)) (by linarith only [this])
  rw [nsmul_eq_mul, Nat.cast_succ]; linarith only [this, le_posPart ((d + 1) * (2 * δ) * W p - 4⁻¹ * U p)]

open Line in
theorem Exhausts.line (h : X.Exhausts S) : X.line.Exhausts fun k x => 2 * S k x.1 + 3 * majorant x := by
  rintro δ u U pos ⟨B, dom⟩ le big
  obtain ⟨ι, _, _, A, s, cv, net⟩ := exists_net dom.1 _ (half_pos pos)
  let B' (x : P × ℝ) := B x + 2 * δ * |x.2|
  have c : IsConvex B' := dom.convex.add (.const_mul (((isConvex_snd 1).max (isConvex_snd (-1))).congr fun x => by simp [abs_eq_max_neg]) (by positivity))
  have low (i p υ) : A i p + s i * υ + δ / 2 * |υ| ≤ B' (p, υ) + 2 * δ * X.weak p := by
    have := net.le i (p, υ); have := le (p, υ)
    simp only [majorant_eq, Pi.smul_apply, line_weak, smul_eq_mul, B'] at *
    linarith [mul_le_mul_of_nonneg_left (X.le_weak p) pos.le, mul_pos pos (X.weak_pos p)]
  have inside (i) : s i ∈ Set.Ioo (lo B') (hi B') := by
    obtain ⟨p⟩ := Divisors.nonempty P
    obtain ⟨M, l⟩ := Divisors.exists_le (cv i)
    have := (HasEnds.of_le (u := fun x => A i x.1 + s i * x.2 + δ / 2 * |x.2|) (a := s i - δ / 2) (b := s i + δ / 2) (isConvex_majorant.const_mul (abs_nonneg M)) (by linarith)
      fun x => le_of_eq_of_le (congrArg abs (by
        obtain z | z := le_total 0 x.2
        · rw [abs_of_nonneg z, max_eq_right (by nlinarith)]; ring
        · rw [abs_of_nonpos z, max_eq_left (by nlinarith)]; ring)) ((l x.1).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (majorant_pos _).le))).compare
      (hasEnds c) (p := p) (δ := 0) (c := 2 * δ * X.weak p) (by simpa using low i p)
    constructor <;> linarith
  have bdd (i p υ) : A i p - 2 * δ * X.weak p ≤ B' (p, υ) - s i * υ := by linarith [low i p υ, mul_nonneg pos.le (abs_nonneg υ)]
  obtain ⟨t, x, z⟩ := ((big.eventually_smul ((isConvex_fst X.isConvex_first).const_mul (Fintype.card ι).cast_nonneg)).and eventually_mem_nhdsWithin).exists
  filter_upwards [eventually_all.2 fun i => h (δ := 2 * δ) (by positivity) ((cv i).isDivisor.sub (isConvex_slice c (inside i)).isDivisor)
    (fun p => sub_le_comm.1 (le_ciInf (bdd i p))) (X.isBig_first.smul z)] with k y
  refine (x.add (.sum (s := .univ) fun i _ => (y i).pull X.toLine)).mono fun ⟨p, υ⟩ => ?_
  obtain ⟨i, ge⟩ := net.ge (p, υ)
  have top : slice B' (s i) p ≤ B (p, υ) + 2 * δ * |υ| - s i * υ := ciInf_le ⟨_, Set.forall_mem_range.2 (bdd i p)⟩ υ
  have := (posPart_mono (a := u (p, υ) - δ * (2 * S k p + 3 * majorant (p, υ))) (by
    rw [majorant_eq] at ge ⊢; dsimp at ge ⊢; linarith [mul_pos pos (majorant_pos p), mul_nonneg pos.le (abs_nonneg υ)])).trans
      (Finset.single_le_sum (f := fun i => (A i p - slice B' (s i) p - 2 * δ * S k p)⁺) (fun _ _ => posPart_nonneg _) (Finset.mem_univ i))
  simp [Finset.sum_sub_distrib]
  linarith

variable (X Z) in
def HasTheta : Prop := ∃ (C : ℝ) (θ b : ℕ → P → ℝ), 0 ≤ C ∧ (∀ k, θ k ∈ units P ∧ 0 ≤ θ k + C • majorant ∧ 0 ≤ b k ∧ X.Negligible Z (b k)) ∧
  X.Exhausts fun k => θ k + C • majorant + b k

theorem HasTheta.line (z : 0 ≤ Z) : X.HasTheta Z → X.line.HasTheta (Z ∘ Prod.fst) := by
  rintro ⟨C, θ, b, pos, h, e⟩
  refine ⟨2 * C + 3, fun k => ((2 : ℝ) • θ k) ∘ Prod.fst, fun k => ((2 : ℝ) • b k) ∘ Prod.fst, by positivity, fun k => ?_, e.line.mono fun k x => ?_⟩ <;>
    obtain ⟨unit, p, q, neg⟩ := h k
  · refine ⟨Submodule.mem_sup_left ⟨_, Submodule.smul_mem _ 2 unit, rfl⟩, fun x => ?_, fun x => mul_nonneg zero_le_two (q x.1), (neg.smul z q 2).pull X.toLine⟩
    have := p x.1
    dsimp at *; rw [Line.majorant_eq]; nlinarith [abs_nonneg x.2, majorant_pos x.1]
  dsimp; rw [Line.majorant_eq]; nlinarith [abs_nonneg x.2]

theorem HasTheta.trans (k : X.Negligible Z A) (a : 0 ≤ A) (z : 0 ≤ Z) : X.HasTheta A → X.HasTheta Z :=
  fun ⟨C, θ, b, p, h, e⟩ => ⟨C, θ, b, p, fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.1, (h j).2.2.2.trans k a z⟩, e⟩

theorem HasTheta.exists (h : X.HasTheta Z) (eff : 0 ≤ Z) : ∃ C > (0 : ℝ), ∃ D : ℕ → P → ℝ, (∀ k, 0 ≤ D k ∧ D k - C • majorant ∈ units P) ∧
    ∀ ⦃δ θ : ℝ⦄ ⦃u v U⦄, 0 < δ → 0 < θ → IsDivisor u → IsDivisor v → 0 ≤ v → X.Negligible Z v → u ≤ δ • X.weak + v → X.IsBig U →
      ∀ᶠ k in atTop, ∀ᶠ N : ℝ in atTop, X.Effective (θ • (U + N • Z) - (u - δ • D k)⁺) := by
  obtain ⟨C, θ, b, pos, h, e⟩ := h
  refine ⟨C + 1, by positivity, fun k => θ k + (C + 1) • majorant, fun k => ⟨fun p => ?_, by simpa using (h k).1⟩, fun δ t u v U z q du dv pv neg le big => ?_⟩
  · have := (h k).2.1 p; dsimp at *; linarith [majorant_pos p]
  filter_upwards [e z (du.sub dv) (sub_le_iff_le_add.2 le) (big.smul (half_pos q))] with k x
  refine (((h k).2.2.2.add neg).smul eff (add_nonneg (h k).2.2.1 pv) (δ + 1) |>.scale (big.smul one_half_pos) q).mono fun N y => (x.add y).mono fun p => ?_
  have x : 0 ≤ b k p := (h k).2.2.1 p
  have y : 0 ≤ v p := pv p
  have : (u p - δ * (θ k p + (C + 1) * majorant p))⁺ ≤ (u p - v p - δ * (θ k p + C * majorant p + b k p))⁺ + (δ + 1) * (b k p + v p) :=
    sup_le (by grw [← le_posPart]; linarith [mul_nonneg z.le y, mul_pos z (majorant_pos p)]) (by positivity)
  simp only [Pi.posPart_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

end FormsAsCovers.Summit.Model
