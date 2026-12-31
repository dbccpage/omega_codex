import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.BoundReduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.LargeRings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.PolytopeVolumeRatio
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.PolarisationChange

noncomputable section

namespace FormsAsCovers.Summit.Far.WingBlurStep

open Filter Topology Set Main Summit.Boundary Joint Transport Layers
open Layers.Family (singleCutConstant one_le_singleCutConstant)
open Fibres (FactorWithLines polars polars_mem)
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open Long (Plain fixedFactorDivisors deep_smaller deep_mono)

variable {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex}

section

variable {l : Filter I} {t : I → Test H} {D D' : I → Set (P → ℝ)} {h : I → Deg H} {a : ℝ} (big : X.IsBig H) (am : ∀ i, IsAmple (X.self.all.rich H) (h i))
include big am

theorem deep_layers {u : P → ℝ} {n : I → ℝ} {x : ℝ} (k : Transport.Deep X l t (fun i => insert (n i • x • u) (D i)) h a) (a0 : 0 ≤ a) (x0 : 0 < x) (u0 : 0 ≤ u)
    (pos : ∀ i, 0 < n i) (small : ∀ i, AreSmall X.self (D i) (slight d • h i)) (dom : ∀ i, (convex P).Dominates ((slight d / 2) • (h i).1) (n i • u)) :
    Transport.Deep X l t (fun i => insert (n i • u) (D i)) h (singleCutConstant d * a) := by
  have s0 := slight_pos d
  let F : Family X := ⟨l, n, pos, fun _ => H, h, fun _ => big, am, .zmultiples u, by
    rintro _ ⟨m, rfl⟩
    exact ⟨m⁺, funext fun p => by simp [posPart_def, max_mul_of_nonneg _ _ (u0 p)]⟩, by
    rintro _ ⟨m, rfl⟩
    refine ⟨(|(m : ℝ)| + 1) * (slight d / 2), by positivity, fun i => ?_⟩
    obtain ⟨p, q⟩ : 0 ≤ (|(m : ℝ)| + 1 + m) / 2 ∧ 0 ≤ (|(m : ℝ)| + 1 - m) / 2 := by constructor <;> linarith [le_abs_self (m : ℝ), neg_abs_le (m : ℝ)]
    exact ⟨convex_of (convex_add (convex_smul (dom i).1 p) (convex_smul (dom i).2 q)), convex_of (convex_add (convex_smul (dom i).1 q) (convex_smul (dom i).2 p))⟩⟩
  simpa only [Family.Deep, one_smul] using Long.deep_multiple (F := F) (t := t) (U := u) (x := 1) small ⟨x, x0, by rwa [posPart_eq_self.2 u0]⟩ a0 (AddSubgroup.mem_zmultiples u)
    ⟨u0, le_posPart u⟩ one_pos (by rwa [one_smul])

end

variable {G : Given} {C : Choices G} (w : FactorWithLines C.pr C.total X) (s : ℝ) (k : List (((P → C.T.P × ℝ) × ℂ) × Bool))

def probe (H : (convex P).Convex) (N : ℝ) : Test H := N ^ ((spare w s).length + (raw s k).length) • Prime.exact d (placeClassProfile w s) (raw s k) (spare w s) H

structure Weighs (U₀ : P → ℝ) (U Z : Deg H) : Prop where
  ample : ∃ c > (0 : ℝ), IsConvex (U.1 - c • H.1)
  low : majorant ≤ U.1
  round : IsConvex (U.1 - majorant)
  fixed : IsConvex (U.1 - U₀)
  top : ∀ u ∈ fixedFactorDivisors w s, IsConvex (exp (s ^ 2) • U.1 - u)
  plain : Plain w s Z.1
  cvx : IsConvex Z.1
  walls : ∀ u ∈ Short.walls w s, IsConvex (Z.1 - u)
  pencils : ∃ κ > (0 : ℝ), κ • pencils w ≤ Z.1

variable (d) in
def slack : ℝ := max (Fibres.Polytope.smallRankExponent d + 1) (2 / slight d)

theorem boundary_margin_pos : 0 < slack d := lt_max_of_lt_left (by positivity)

def HasEdge (X' : Summit.Model P d) (U₀ : P → ℝ) (H : (convex P).Convex) : Prop := ∀ Δ ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ ⦃I : Type⦄ ⦃l : Filter I⦄
  [l.IsCountablyGenerated] ⦃N : I → ℝ⦄ ⦃U Z W : Deg H⦄ ⦃u⦄, (∀ i, 0 < N i) → Tendsto N l atTop → Weighs w s U₀ U Z → u ∈ Icc 0 (core w s (spare w s) j)⁺ →
    (convex P).Dominates (δ • Z.1) u → IsConvex W.1 → 0 ≤ W.1 →
      Transport.Deep X' l (fun i => probe w s k H (N i)) (fun i => {W.1, N i • u}) (fun i => Δ • (U + N i • Z) + slack d • W) ε

variable {w s k} {U₀ : P → ℝ} {U U' Z : Deg H}

namespace Weighs

variable (h : Weighs w s U₀ U Z)
include h

omit [NeZero d] in
theorem more (c : IsConvex (U'.1 - U.1)) (le : U.1 ≤ U'.1) : Weighs w s U₀ U' Z := { h with
  ample := h.ample.imp fun _ => .imp_right fun k => convex_of (convex_add c k), low := h.low.trans le, round := convex_of (convex_add c h.round)
  fixed := convex_of (convex_add c h.fixed), top u m := convex_of (convex_add (convex_smul c (exp_pos (s ^ 2)).le) (h.top u m)) }

omit [NeZero d] in
theorem nef : IsConvex U.1 := convex_of (convex_add h.round Divisors.majorant_mem)

omit [NeZero d] in
theorem isFixed (big : X.IsBig H) (maj : X.IsBig majorant) : Long.IsFixed X H ⟨U.1, h.nef⟩ :=
  ⟨big, ⟨h.nef, maj.2.trans h.low, maj.3.trans_le (Summit.Free.vol_mono X maj.1 h.nef h.low)⟩,
    ⟨1, convex_of (v := (1 : ℝ) • U.1 + _) (convex_add h.nef maj.1), convex_of (v := (1 : ℝ) • U.1 - _) h.round⟩, U.2, h.ample, h.low⟩

theorem nonneg : 0 ≤ Z.1 := let ⟨_, z, l⟩ := h.pencils; (smul_nonneg z.le ((w.grid.segment w.i).1.trans (Basic.le_pencils w w.i))).trans l

omit [NeZero d] in
theorem heavy {S : Scale X} (e : S.U.1 = U.1) (count : S.l.IsCountablyGenerated) (low : S.B.1 ∈ X.lows (Joint.pencils w))
    (c : IsConvex (S.B.1 - Z.1)) : IsSaturatedBaseScale w s S :=
  have all (u) (m) : IsConvex (S.B.1 - u) := convex_of (convex_add c (h.walls u m))
  Long.isHeavy_of_isConvex (e ▸ h.top) count low (fun _ m => all _ (List.mem_append_left _ (List.mem_map_of_mem m))) fun _ m => all _ (List.mem_append_right _ (List.mem_map_of_mem m))

end Weighs

omit [NeZero d] in
theorem isSmall {u} {h : Deg H} (z : 0 ≤ u) (dom : (convex P).Dominates h.1 u) : 0 ≤ u ∧ ∃ g : Deg H, g.1 = u ∧ Dom (X.self.all.rich H) h g :=
  have c : IsConvex h.1 := convex_of (convex_smul (convex_add dom.1 dom.2) one_half_pos.le)
  ⟨z, ⟨u, Fibres.deg_le (H := ⟨_, c⟩) h.2 ⟨1, by rwa [one_smul]⟩⟩, rfl, dom⟩

set_option maxHeartbeats 1600000 in
theorem exists_hasEdge (sound : IsSound w) (five : Short.HasFive w) (maj : X.IsBig majorant) :
    ∃ U₀, IsConvex U₀ ∧ ∀ (s : ℚ) k, k.map Prod.fst = w.l → ∀ᶠ H in polars P, X.IsBig H.1 → HasEdge w s k X U₀ H := by
  obtain ⟨⟨U₀, c₀, five⟩, δ₀, p₀, J, J1, A, A0, enlarge⟩ := And.intro five (Spare.exists_enlarge X)
  refine ⟨U₀, c₀, fun s k eq => ?_⟩
  obtain ⟨b, full⟩ := Long.isBounded (s := s) sound eq
  let Φ (n j : ℕ) (S : Scale X) := IsConvex (S.U.1 - U₀) → IsSaturatedBaseScale w s S → ∀ c : Short.Pick w,
    S.fits.family.HasDeepNormOnLayer (test w s (raw s c.k) (spare w s) S) (fun _ => {majorant}) (core w s (spare w s) j) (1 / (n + 1))
  have each (n j) (h : ∀ᶠ S in scales X (pencils w), Φ n j S) : ∀ᶠ H in polars P, ∃ base : AddSubgroup (P → ℝ), (∀ u ∈ base, u⁺ ∈ base) ∧ ∃ B ∈ X.lows (pencils w),
      B ∈ Deg H ∧ (∀ u ∈ base, ∃ x > (0 : ℝ), (convex P).Dominates (x • B) u) ∧ ∀ S : Scale X, S.H = H → S.base = base → Φ n j S :=
    let ⟨base, a, B, b, c, h⟩ := exists_scales ((w.grid.segment w.i).1.trans (Basic.le_pencils w w.i)) h
    (h.and (polars_mem (Tests.Space.mem_div (Y := convex P) b.1))).mono fun _ h => ⟨base, a, B, b, h.2, c, h.1⟩
  filter_upwards [full, eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun j => eventually_imp_distrib_left.2 (each n j)]
    with H full each big Δ ⟨Δ0, Δ1⟩ ε ε0
  obtain ⟨c, frames⟩ := Transport.exists_frames (d := d) (J / Δ)
  have c0 := one_pos.trans_le frames.1; have t1 := one_le_singleCutConstant d; have k0 := cost_twist_constant_pos d (J / Δ); have s0 := slight_pos d; have g0 := boundary_margin_pos (d := d)
  obtain ⟨n, tiny⟩ := exists_nat_one_div_lt (show 0 < ε / (singleCutConstant d * (c * cost d (J / Δ) * (A * singleCutConstant d))) by positivity)
  obtain ⟨η, ⟨η0, l₁⟩, ⟨-, l₂⟩, -, l₃⟩ := (Eventually.and (Ioc_mem_nhdsGT p₀) (.and (Ioc_mem_nhdsGT (inv_pos.2 c0)) (Ioc_mem_nhdsGT (half_pos s0)))).exists
  filter_upwards [five s _ (Nat.one_div_pos_of_nat (n := n))] with j five
  obtain ⟨base, closed, B, low, mB, sub, on⟩ := each n j five
  filter_upwards [Ioc_mem_nhdsGT (mul_pos η0 Δ0)] with δ ⟨_, le⟩ I l count N U Z W u pos top h ⟨u0, inside⟩ dom cW W0
  obtain ⟨M, size, M1⟩ := ((eventually_size W).and (eventually_gt_atTop 0)).exists
  obtain ⟨y, ⟨y0, y₁⟩, -, y₂⟩ := (Eventually.and (Ioc_mem_nhdsGT (inv_pos.2 M1)) (Ioc_mem_nhdsGT (mul_pos η0 g0))).exists
  have wide := h.more (U' := U + (slack d / Δ) • W) (convex_of (convex_smul cW (div_pos g0 Δ0).le)) (le_add_of_nonneg_right (smul_nonneg (div_pos g0 Δ0).le W0))
  obtain ⟨p, hp⟩ : ∃ p, p = fun i => Δ • (U + N i • Z) + slack d • W := ⟨_, rfl⟩
  have cZ (i) := convex_smul h.cvx (pos i).le
  have am (i) : IsAmple (X.self.all.rich H) (p i) := hp ▸ ((IsAmple.add (h := U) (by exact h.ample) (cZ i)).smul Δ0).add (convex_smul cW g0.le)
  have fixed (i) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (l : y ≤ x * slack d) : (convex P).Dominates (x • (p i).1) (y • W.1) :=
    have rest := convex_smul (convex_add h.nef (cZ i)) (mul_nonneg x0 Δ0.le)
    hp ▸ ⟨convex_of (convex_add rest (convex_smul cW (x := x * slack d + y) (by positivity))), convex_of (convex_add rest (convex_smul cW (sub_nonneg.2 l)))⟩
  have up {i x q z} (k : (convex P).Dominates (η • (p i).1) z) (l : η ≤ x) (c : IsConvex (q - (p i).1)) : (convex P).Dominates (x • q) z :=
    k.mono (convex_of (convex_add (convex_smul c (η0.le.trans l)) (convex_smul (u := (p i).1) (am i).nef (sub_nonneg.2 l))))
  have deep (i) : (convex P).Dominates (η • (p i).1) (N i • u) :=
    have rest := convex_add (convex_smul (cZ i) (sub_nonneg.2 le)) (convex_smul (convex_add (convex_smul h.nef Δ0.le) (convex_smul cW g0.le)) η0.le)
    hp ▸ ⟨convex_of (convex_add rest (convex_smul dom.1 (pos i).le)), convex_of (convex_add rest (convex_smul dom.2 (pos i).le))⟩
  have small {i x} {q : Deg H} (l : η ≤ x) (c : IsConvex (q.1 - (p i).1)) {z : ℝ} (m : z ∈ Icc 0 1) : AreSmall X.self {N i • z • u, y • W.1} (x • q) :=
    have k := up (deep i) l c
    have ⟨a, b⟩ : 0 ≤ (1 + z) / 2 ∧ 0 ≤ (1 - z) / 2 := by constructor <;> linarith [m.1, m.2]
    forall_mem_insert.2 ⟨isSmall (smul_nonneg (pos i).le (smul_nonneg m.1 u0)) ⟨convex_of (convex_add (convex_smul k.1 a) (convex_smul k.2 b)),
      convex_of (convex_add (convex_smul k.1 b) (convex_smul k.2 a))⟩, forall_mem_singleton.2 (isSmall (smul_nonneg y0.le W0) (up (fixed i η0.le y0.le y₂) l c))⟩
  have both {i x} {q : Deg H} l c := one_smul ℝ u ▸ @small i x q l c 1 ⟨zero_le_one, le_rfl⟩
  have l₄ := l₃.trans (half_le_self s0.le)
  have lZ := h.plain.mem sound h.nonneg
  have new := wide.isFixed big maj
  let S : Scale X := ⟨l, N, pos, top, H, _, ⟨B, low.1⟩, big, new.big, new.maj, new.deg, new.ample, mB, low.2.1, base, closed _, sub _⟩
  obtain ⟨κ, κ0, pseudo⟩ : ∃ κ > (0 : ℝ), X.Pseudo (Z.1 - κ • B) := by
    obtain ⟨⟨x, x0, k⟩, κ, κ0, legs⟩ := And.intro low.2.2 h.pencils
    refine ⟨κ / (x + 1), by positivity, (k.smul (by positivity : 0 ≤ κ / (x + 1))).mono ((smul_sub ..).trans_le (sub_le_sub_right ?_ _))⟩
    exact le_of_eq_of_le (by module) ((smul_le_smul_of_nonneg_left legs (by positivity : 0 ≤ x / (x + 1))).trans
      (smul_le_of_le_one_left h.nonneg (div_le_one_of_le₀ (by simp) (by positivity))))
  let q (i) : Deg H := U + (slack d / Δ) • W + N i • Z
  have same (i) : q i = Δ⁻¹ • p i := by simp only [q, hp]; match_scalars <;> field_simp
  have above (i) : IsConvex ((q i).1 - (p i).1) := same i ▸ convex_of (convex_smul (u := (p i).1) (am i).nef (sub_nonneg.2 ((one_le_inv₀ Δ0).2 Δ1)))
  have key := enlarge (l := l) (H := fun _ => H) (t := fun i => probe w s k H (N i)) (D := fun i => {N i • u, y • W.1}) (p := q) (a := singleCutConstant d * (1 / (n + 1))) (b := b)
    (e := fun i => (N i * κ) • ⟨B, mB⟩) ((full (Long.bare S new ⟨_, h.cvx⟩ Z.2 h.nonneg) rfl wide.low (wide.heavy rfl count lZ (convex_self _))).mono fun i k =>
      have z := (mul_pos (pos i) κ0).le; ⟨big, k, both l₁ (above i), convex_smul low.1 z, smul_nonneg z low.2.1,
        ((pseudo.smul (pos i).le).add (.of_nonneg new.big.2)).mono (le_of_eq (by simp only [q]; push_cast; module))⟩) (by positivity)
    (eventually_mem_nhdsWithin.mono fun ν (ν0 : 0 < ν) => by
      have z := mul_pos ν0 κ0
      let T := Long.enlargedScale S new ⟨_, h.cvx⟩ Z.2 h.nonneg z
      have e (i) : (T.fits.family.h i).1 = (q i).1 + (N i * (ν * κ)) • B := show _ + N i • (Z.1 + (ν * κ) • B) = _ by simp only [q, T]; push_cast; module
      have more (i) : IsConvex ((T.fits.family.h i).1 - (p i).1) := e i ▸ convex_of (convex_add (above i) (convex_smul low.1 (mul_pos (pos i) z).le))
      rw [show q + ν • _ = T.fits.family.h from funext fun i => Subtype.ext (by rw [e]; simp only [Pi.add_apply, Pi.smul_apply]; push_cast; module)]
      obtain ⟨x, x0, on⟩ := on T rfl rfl wide.fixed (wide.heavy rfl count (add_mem lZ ((X.lows _).smul_mem z.le low))
        (convex_of (convex_smul low.1 z.le) (add_sub_cancel_left ..))) ⟨k, eq⟩
      have x1 := lt_min x0 one_pos
      exact deep_layers (H := H) big T.fits.family.ample (deep_smaller (H := H) big T.fits.family.ample on (fun i => small l₄ (more i) ⟨x1.le, min_le_right ..⟩) fun i =>
        forall_mem_insert.2 ⟨⟨_, .inl rfl, smul_le_smul_of_nonneg_left (smul_le_smul (min_le_left ..) inside x1.le (posPart_nonneg _)) (pos i).le⟩,
          forall_mem_singleton.2 ⟨_, .inr rfl, (smul_le_smul_of_nonneg_right y₁ W0).trans ((inv_smul_le_iff_of_pos M1).2 size)⟩⟩) (by positivity) x1 u0 pos
        (fun i z m => both l₄ (more i) z (.inr m)) fun i => up (deep i) l₃ (more i))
  simp only [same, smul_smul, ← div_eq_mul_inv] at key
  replace key := Short.deep_shorter (H := fun _ => H) key (J1.trans (le_div_self (by positivity) Δ0 Δ1)) frames (fun _ => big) am (fun _ => both l₂ (convex_self _)) (by positivity)
  replace key := deep_layers (n := 1) (u := W.1) (D := fun i => {N i • u}) big am (by simpa only [Pi.one_apply, one_smul, pair_comm (y • W.1)] using key) (by positivity) y0 W0
    (fun _ => one_pos) (fun i z m => both l₄ (convex_self _) z (.inl m)) fun i => fixed i (half_pos s0).le zero_le_one (by grw [slack, ← le_max_right]; field_simp; rfl)
  simp only [Pi.one_apply, one_smul, hp] at key
  exact deep_mono key (by linarith only [(lt_div_iff₀' (by positivity)).1 tiny])

variable (w) in
def HasNorms (X' : Summit.Model P d) : Prop := ∃ U₀, IsConvex U₀ ∧ ∀ (s : ℚ) k, k.map Prod.fst = w.l → ∃ b > 0, ∀ᶠ H in polars P, majorant ≤ H.1 → HasEdge w s k X' U₀ H ∧
  ∀ ⦃I : Type⦄ ⦃l : Filter I⦄ [l.IsCountablyGenerated] ⦃N : I → ℝ⦄ ⦃U Z : Deg H⦄, (∀ i, 0 < N i) → Tendsto N l atTop → Weighs w s U₀ U Z →
    Transport.Deep X' l (fun i => probe w s k H (N i)) (fun _ => ∅) (U + N · • Z) b ∧
      ∀ᶠ i in l, ∀ ⦃Y : X'.Over⦄ ⦃E : Y.Cx H⦄, IsThick E → |value (probe w s k H (N i)) E| ≤ b * size (U + N i • Z) E

theorem hasNorms (sound : IsSound w) (five : Short.HasFive w) : HasNorms w X := by
  have maj := Summit.Near.isBig_majorant X
  refine (exists_hasEdge sound five maj).imp fun U₀ => .imp_right fun edge s k eq => ?_
  obtain ⟨b, full⟩ := Long.isBounded (s := s) sound eq
  refine ⟨max b 1, by positivity, ((edge s k eq).and full).mono fun H ⟨edge, full⟩ le => ?_⟩
  have big : X.IsBig H.1 := ⟨H.2, maj.2.trans le, maj.3.trans_le (Summit.Free.vol_mono X maj.1 H.2 le)⟩
  refine ⟨edge big, fun I l count N U Z pos top h => ?_⟩
  have new := h.isFixed big maj
  let S : Scale X := ⟨l, N, pos, top, H, _, ⟨_, h.cvx⟩, big, new.big, new.maj, new.deg, new.ample, Z.2, h.nonneg, ⊥, by simp +contextual,
    fun {u} (e : u = 0) => ⟨1, one_pos, e ▸ ⟨convex_of h.cvx, convex_of h.cvx⟩⟩⟩
  suffices crude : ∀ᶠ i in l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, IsThick E → |value (probe w s k H (N i)) E| ≤ max b 1 * size (U + N i • Z) E from
    ⟨Short.deep_of_weight (.of_forall (S.fits.family.ample · |>.nef)) (by positivity) fun ω _ ε z => crude.mono fun i crude Y E m _ fine mod =>
      (crude fine.thick).trans (mul_le_mul (le_add_of_nonneg_right z.le) mod.size (size_nonneg ..) (by positivity)), crude⟩
  refine (full S rfl h.low (h.heavy rfl count (h.plain.mem sound h.nonneg) (convex_self _))).mono fun i full Y E thick => ?_
  refine (full.le (squeeze_zero' (.of_forall fun _ => loss_nonneg ..) (eventually_nhdsWithin_of_forall fun θ (z : 0 < θ) => loss_le_thin (U := injective Y H)
    ⟨_, _, Y.all.one (smul_nonneg z.le full.nonneg), isUnit_one, rfl⟩ (Tests.Filtration.of_mem ..)) (thick.tendsto full.ample.nef))).trans ?_
  exact mul_le_mul_of_nonneg_right le_sup_left (size_nonneg ..)

end FormsAsCovers.Summit.Far.WingBlurStep
