import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.GoodTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.PolarisationChain
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.StableDegrees
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.HeightBoundsTranslates

noncomputable section

namespace FormsAsCovers.Summit.Far.WingBlurStep

open Filter Topology Set Main Summit.Boundary Joint Transport
open Fibres (FactorWithLines polars polars_mem)
open Real (exp exp_pos)
open Grand (resGL)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Cover.Model (Special)
open Long (Plain fixedFactorDivisors)
open Robustness Robustness.Hodge Robustness.InteriorAlongRays Polytopes

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X X₀ X₁ X₂ : Summit.Model P d} {G : Given} {C : Choices G} (w : FactorWithLines C.pr C.total X) (A R : P → ℝ)

structure PlainScaleHypotheses (s : ℝ) (U₀ : P → ℝ) (m : ℝ) (S : Boundary.Scale X) : Prop where
  fixed : IsConvex (S.U.1 - U₀)
  size : S.U.1 ∈ Icc majorant (m • majorant)
  heavy : IsSaturatedBaseScale w s S
  plain : Plain w s S.B
  base : ∃ κ > (0 : ℝ), κ • (lower w + C.fast ∘ w.σ) ≤ S.B.1 ∧ IsConvex (S.B.1 - κ • (lower w + C.fast ∘ w.σ)) ∧ κ • pencils w ≤ S.B.1

variable (X₁ X₂) in
def Thins (β : Bool) : Prop := ∃ U₀, IsConvex U₀ ∧ ∃ 𝓡 : Set (P → P), 𝓡.Countable ∧ (∀ ρ ∈ 𝓡, Exact.Pulls ρ) ∧ ∀ m, ∃ c ≥ 1, ∀ (s : ℚ) k, k.map Prod.fst = w.l → ∀ᶠ H in polars P,
  majorant ≤ H.1 → (∀ ρ ∈ 𝓡, H.1 ∘ ρ ∈ Deg H) → ∀ S : Boundary.Scale X, S.H = H → PlainScaleHypotheses w s U₀ m S → ∀ᶠ j in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ r, (β → r = root) → ∀ l ≥ 1, ∃ l' ≥ 1,
    ∀ ⦃g : Deg S.H⦄ ⦃D u⦄, Plain w s g.1 → 0 ≤ g.1 → Cuts w s j δ (S.B.1 + g.1) D u → ∀ x ∈ Ioc (0 : ℝ) 1, ∀ a ≥ 1,
      letI Φ (X : Summit.Model P d) (y : ℝ) r l a := ∀ᶠ i in S.l, Bound X (test w s (raw s k) (spare w s) S i) ((S.N i • ·) '' D) (⟨S.U, S.deg⟩ + S.N i • (⟨S.B, S.mem⟩ + g))
        (y • A + (cond β 1 x • R + (x * S.N i) • (S.B.1 + g.1))) r l a
      Φ X₁ 1 root l' a → Φ X₂ x r l (c * a)

structure Splits : Prop where
  own : IsConvex A ∧ 0 ≤ A
  rest : IsConvex R ∧ 0 ≤ R
  eq : majorant = A + R + ((Five.coords w).map abs).sum

variable {w A R} (sound : IsSound w)

theorem Splits.symm (h : Splits w A R) : Splits w R A := ⟨h.2, h.1, add_comm A R ▸ h.3⟩

theorem plain_ends (s) : Plain w s ((Five.coords w).map abs).sum ∧ 0 ≤ ((Five.coords w).map abs).sum :=
  ⟨by simpa only [Long.tips_eq, inv_smul_smul₀ (exp_pos s).ne'] using (Plain.tips (w := w) (s := s)).smul (inv_pos.2 (exp_pos s)).le,
    List.sum_nonneg (List.forall_mem_map.2 fun _ _ => abs_nonneg _)⟩

theorem PlainScaleHypotheses.mono {s U U' m S} (h : PlainScaleHypotheses w s (U + U') m S) (c : IsConvex U') : PlainScaleHypotheses w s U m S := { h with fixed := convex_of (convex_add h.fixed c) }

theorem PlainScaleHypotheses.covers {s U m S} (h : PlainScaleHypotheses w s U m S) (k : Splits w A R) : ∃ n ≥ (0 : ℝ), IsConvex (A + R + n • S.B.1 - majorant) ∧ majorant ≤ A + R + n • S.B.1 := by
  obtain ⟨κ, z, le, c, -⟩ := h.base
  rw [k.eq]
  exact ⟨_, (inv_pos.2 z).le, convex_of (convex_add (convex_smul c (inv_pos.2 z).le) (convex_add (w.lifting.pulls (C.T.innerBase C.target.square.full).convex)
    (v := C.fast ∘ w.σ) w.grid.first.convex)) (by rw [smul_sub, inv_smul_smul₀ z.ne', lower]; module), add_le_add le_rfl (le_trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left fun _ => (C.T.innerBase _).nonneg _) w.grid.first.1) ((le_inv_smul_iff_of_pos z).2 le))⟩

include sound

theorem PlainScaleHypotheses.weighs {s U₀ m U} {S : Boundary.Scale X} {g : Deg S.H} (apt : PlainScaleHypotheses w s U₀ m S) (round : IsConvex (S.U.1 - majorant)) (plain : Plain w s g.1) (g0 : 0 ≤ g.1) (c : IsConvex (S.U.1 - U)) :
    Weighs w s U ⟨_, S.deg⟩ (⟨_, S.mem⟩ + g) :=
  have cg := (plain.low sound).1
  ⟨S.ample, apt.size.1, round, c, Long.isConvex_sub_of_isHeavy apt.heavy, apt.plain.add plain, convex_add S.B.2 cg,
    fun u m => convex_of (convex_add ((List.forall_mem_append (p := fun u => IsConvex (S.B.1 - u))).2 ⟨List.forall_mem_map.2 (apt.heavy.factor · · |>.2),
      List.forall_mem_map.2 apt.heavy.line⟩ u m) cg) (sub_add_eq_add_sub ..).symm, apt.base.imp fun _ => .imp_right fun h => le_add_of_le_of_nonneg h.2.2 g0⟩

set_option maxHeartbeats 1600000 in
theorem Turned.thins {α : Type} [Finite α] {turn : (α → Special G.n) → P → P} (T : Turned w turn) (ι : Special G.n →* α → Special G.n)
    (some : ∀ i, (∀ g, ι g i = g) ∨ ∀ g, ι g i = 1) {Λ : Subgroup (Special G.n)} [Countable Λ] (slow : HasNorms w X₀) (mid : HasNorms w X₁) (fast : HasNorms w X₂)
    (maps : ∀ g ∈ Λ, Receives X₀ X₁ (turn (ι g))) {pr} {B₁ B₂ : C.T.counted.Atlas} (f₁ : B₁.model.Hom X₁ (· ∘ pr)) (f : B₂.model.Hom X₂ (· ∘ pr))
    (split : Splits w (majorant ∘ pr) R) (low : ∃ M ≥ (0 : ℝ), legs (C.pr · |>.chain) ∘ pr ≤ M • lower w)
    {bases : Set (P → ℝ)} (all : ∀ ⦃s u⦄, Plain w s u → (∃ a > (0 : ℝ), lower w ≤ a • u) → u ∈ bases) {Θ}
    (step : Step (X₁ := X₁) X₂ { WingBlurStep.factor X₁ w Λ pr (turn ∘ ι) Θ (slack d) with bases }
      ((𝓝 1 ⊓ 𝓟 {g | ∀ i, g i ∈ Λ}).map turn) (majorant ∘ pr) R (lower w)) (flag) : Thins X₁ X₂ w (majorant ∘ pr) R flag := by
  obtain ⟨⟨U₃, c₃, mid⟩, ⟨U₁, c₁, fast⟩, L, L0, low⟩ := And.intro mid (And.intro fast low)
  obtain ⟨⟨U₂, c₂, good⟩, M, M0, near⟩ := And.intro (T.exists_good sound Λ ι some slow maps pr Θ all) (C.T.exists_low (IsConvex.isDivisor Divisors.majorant_mem))
  have maj : IsConvex (majorant (P := P)) := Divisors.majorant_mem
  have real := Total.isShtukas C.T B₂
  refine ⟨_, convex_add (convex_add (convex_add c₁ c₂) c₃) maj, turn ∘ ι '' Λ, Set.Countable.image ‹_› _, forall_mem_image.2 fun g _ => T.pulls (ι g), fun m => ?_⟩
  obtain ⟨c, c1, K, K1, step⟩ := step m
  refine (exists_chain real Θ f (Total.isShtukas C.T B₁) f₁ (m := |m| + 1) (G := slack d) M0 (by simpa [Function.comp_def] using! near.self_of_nhds 1 (by simp) 1 zero_le_one) le_sup_left
    (by positivity) K1 c1).imp fun _ => .imp_right fun chain s k eq => ?_
  obtain ⟨⟨b, b0, good⟩, ⟨_, -, mid⟩, _, -, fast⟩ := And.intro (good s k eq) (And.intro (mid s k eq) (fast s k eq))
  obtain ⟨ε, ε0, η, η0, step⟩ := step b b0
  obtain ⟨θ, θ0, chain⟩ := chain η η0
  obtain ⟨β, mem, sub, good⟩ := good ε ε0
  obtain ⟨j, step, chain⟩ := ((step β mem θ θ0).and_eventually chain).exists
  have has {u : P → ℝ} (c : IsConvex u) := polars_mem (Tests.Space.mem_div (Y := convex P) c)
  have cQ : IsConvex (Θ.Q (C.pr · |>.chain) j) := (Θ.isHull real.units j).convex
  filter_upwards [T.eventually_finite (s := s) sound Λ eq, step, good, mid, fast, has (f.isPull.convex cQ), has maj, has split.own.1, has split.rest.1, eventually_countable_forall.2 fun k =>
    has (Divisors.sup_mem (f.isPull.convex (show IsConvex (Θ.div (C.pr · |>.chain) j k) from Θ.div_eq _ j k ▸ cQ.add (.of_unit (real.units.unit _)))) (convex P).Convex.zero_mem)]
  rintro H finite step good mid fast mQ mM mA mR deg large stable S rfl apt
  have := apt.heavy.1
  replace stable := forall_mem_image.1 stable
  obtain ⟨κ, κ0, above, dom, pencil⟩ := apt.base
  replace above : lower w ≤ κ⁻¹ • S.B.1 := le_of_add_le_of_nonneg_left ((le_inv_smul_iff_of_pos κ0).2 above) w.grid.first.1
  have U0 := S.big.2
  have exceeds {Z} (l : S.B.1 ≤ Z) : ∃ a > (0 : ℝ), lower w ≤ a • Z := ⟨_, inv_pos.2 κ0, above.trans (smul_le_smul_of_nonneg_left l (inv_pos.2 κ0).le)⟩
  have leg {Z} (c : IsConvex (Z - S.B.1)) : ∃ L : ℝ, IsConvex (L • Z - C.fast ∘ w.σ) := ⟨κ⁻¹, convex_of (convex_add (convex_smul (convex_add dom c) (inv_pos.2 κ0).le)
    (convex_add (w.lifting.pulls (C.T.innerBase C.target.square.full).convex) ((plain_ends (w := w) 0).1.low sound).1)) (by rw [lower]; match_scalars <;> field_simp <;> ring)⟩
  have less : 𝓝 1 ⊓ 𝓟 {g : α → Special G.n | ∀ i, g i ∈ Λ} ≤ .pi fun _ => comap (resGL G.n ·.toGL) (𝓝 1) ⊓ 𝓟 Λ := le_pi.2 fun i =>
    .inf (tendsto_comap_iff.2 (Total.tendsto_resGL.comp ((continuous_apply i).tendsto 1))) (tendsto_principal_principal.2 fun _ m => m i)
  have round : IsConvex (S.U.1 - majorant) := convex_of (convex_add (convex_add apt.fixed c₃) (convex_add c₁ c₂))
  let F : Factor X₁ := { WingBlurStep.factor X₁ w Λ pr (turn ∘ ι) Θ (slack d) with bases }; let t := test w s (raw s k) (spare w s) S
  let E : Fixed d S.H := ⟨S.l, t, S.N, S.lim, ⟨_, S.deg⟩, ⟨_, S.mem⟩, slack d, le_sup_left, ⟨large, mM⟩, fun _ => ⟨S.ample, U0⟩, {X₁, X₂}, ⟨S.B.2, S.nonneg⟩, fun Δ Z D =>
    Plain w s Z.1 ∧ F.IsGood (whole S t D) ⟨_, S.deg⟩ Z β b Δ ε ∧ ∃ z : S.I → Deg S.H, (∀ i, (z i).1 ∈ D i) ∧ F.IsGood (whole S t fun i => {(z i).1}) ⟨_, S.deg⟩ Z β b Δ ε⟩
  obtain ⟨y, y0, step⟩ := step large (fun ρ i => by
    obtain ⟨g, m, rfl⟩ := sub i
    obtain ⟨x, one, c⟩ := (eventually_above (X := X) (V := (convex P).polar S.H) (ExactTestTheory.ample_polar (Y := X.self)) ⟨_, stable (Λ.inv_mem m)⟩).exists
    exact ⟨stable m, x⁻¹, by positivity, ((T.pulls (ι g) c).const_mul (by positivity : 0 ≤ x⁻¹)).congr fun p => by
      change x⁻¹ * (x * S.H.1 (turn (ι g) p) - S.H.1 (turn (ι g⁻¹) (turn (ι g) p))) = S.H.1 (turn (ι g) p) - x⁻¹ * S.H.1 p
      rw [map_inv, T.inv]; field_simp⟩) E.big (U := E.U) S.ample apt.size
        (convex_of (convex_add round ((plain_ends (w := w) 0).1.low sound).1) (by simp only [E, split.eq]; module)) κ κ0
  let V : Deg S.H := ⟨_, mQ⟩ + y • E.U + ⟨_, mR⟩
  have key := chain (S := E) ⟨⟨_, mA⟩, ⟨_, mR⟩, split.own, split.rest, apt.covers split⟩ (V := V) (β := flag) rfl (.inl rfl) (.inr rfl) rfl
    (fun _ => .of_le S.nonneg (.of_nonneg (sub_nonneg.2 (low.trans ((smul_le_smul_of_nonneg_left above L0).trans (mul_smul ..).ge))))) deg round
    (le_of_le_of_eq (add_le_add (apt.size.2.trans (smul_le_smul_of_nonneg_right (le_abs_self m) (majorant_pos · |>.le)))
      ((le_add_of_le_of_nonneg (le_add_of_nonneg_left split.own.2) (plain_ends 0).2).trans split.eq.ge)) (by module)) y0 rfl
    (((step (V := V) rfl).and self_mem_nhdsWithin).mono fun Δ ⟨h, pos⟩ r l one => by
      obtain ⟨l', one', h⟩ := h r (4 * l) (by linarith only [one])
      refine ⟨l', one', fun e a a1 holds => ?_⟩
      simp only [Sides.Holds, Sides.HoldsOn, mul_smul (2⁻¹ : ℝ), mul_smul K, ← smul_add] at holds ⊢
      refine ((h (all e.good.1 (exceeds e.more.2)) (((le_inv_smul_iff_of_pos κ0).1 above).trans e.more.2) (whole S t e.D) e.good.2.1
        (fun X' _ v ν c am large z le => Exists.imp (fun _ => .imp_right fun h ε z => (h ε z).imp fun _ => .imp_left (less ·)) <| finite S rfl X' apt.heavy e.more.1 (leg e.more.1) am large
          e.nonneg z (le.mono fun _ => (mul_le_mul_of_nonneg_left (le_whole S _) z.le).trans))
        e.good.2.2 (.of_forall fun i => small_mono ((e.small i).2 X₂) (convex_of (convex_smul e.cvx (mul_nonneg (le_of_lt pos) (sub_nonneg.2 (le_whole S i))))
          (by simp only [E]; push_cast; module)))
        e.x e.mem.1 _ (e.scale_mem flag) a a1 (Eventually.mono holds fun i b v u l => b v u (le_trans (add_le_add le_rfl (add_le_add le_rfl
          (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_whole S _) e.mem.1.le) e.nonneg))) (by rwa [Case.scale, Bool.cond_true, one_smul])))).and (S.lim.eventually_ge_atTop 2⁻¹)).mono
            fun i ⟨b, late⟩ => b.mono (by positivity) Nat.one_le_ofNat ?_
      simp only [smul_add]
      exact add_le_add (le_smul_of_one_le_left (smul_nonneg e.mem.1.le split.own.2) Nat.one_le_ofNat) (add_le_add (le_smul_of_one_le_left
        (smul_nonneg (e.mem.1.le.trans (e.scale_mem flag).1) split.rest.2) Nat.one_le_ofNat) ((smul_le_smul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (show (⌈2 * S.N i⌉₊ : ℝ) ≤ 4 * S.N i by linarith only [Nat.ceil_le_two_mul (a := 2 * S.N i) (by linarith only [late])])
            e.mem.1.le).trans (mul_left_comm ..).le) e.nonneg).trans (mul_smul ..).le)))
  obtain ⟨Δ, key, Δ0⟩ := (Eventually.and key (Ioc_mem_nhdsGT one_pos)).exists
  filter_upwards [good large stable S rfl apt.heavy Δ Δ0.1, (mid large).1 Δ Δ0 Δ Δ0.1, (fast large).1 Δ Δ0 Δ Δ0.1] with j good mid edge
  filter_upwards [good, mid, edge, Ioc_mem_nhdsGT Δ0.1] with δ good mid edge tiny r _ l one
  refine (key r l one).imp fun l' => .imp_right fun key g D u plain g0 cuts x mem => ?_
  have cg := (plain.low sound).1
  have more : IsConvex ((E.B + g).1 - S.B.1) := convex_of cg (add_sub_cancel_left ..)
  have weighs {U} := apt.weighs sound (U := U) round plain g0
  replace good {D} := good (D := D) (u := u) (weighs (convex_of (convex_add (convex_add apt.fixed c₃) (convex_add c₁ maj)))) more (leg more) (exceeds (le_add_of_nonneg_right g0))
  obtain ⟨u0, plus, minus⟩ := cuts.small u cuts.mem
  obtain ⟨-, u, rfl, -⟩ := isSmall (X := X) (h := δ • (E.B + g)) u0 ⟨plus, (minus.low sound).1⟩
  exact key ⟨E.B + g, ⟨more, le_add_of_nonneg_right g0⟩, fun i => (S.N i • ·) '' D,
    fun i => ⟨cuts.finite.image _, fun _ => cuts.areSmall (Z := E.B + g) sound (convex_add S.B.2 cg) (S.pos i).le (mul_le_mul_of_nonneg_right tiny.2 (S.pos i).le)⟩,
    fun _ m W c z => Robustness.Fine.deep_comp (H := fun _ => S.H) (t := t) (D := fun i => {W.1, S.N i • u.1}) (p := fun i => Δ • (E.U + S.N i • (E.B + g)) + slack d • W) (by
      obtain rfl | rfl := m
      exacts [mid S.pos S.lim (weighs (convex_of (convex_add (convex_add apt.fixed c₁) (convex_add c₂ maj)))) ⟨u0, cuts.le⟩ ⟨plus, (minus.low sound).1⟩ c z,
        edge S.pos S.lim (weighs (convex_of (convex_add (convex_add apt.fixed c₃) (convex_add c₂ maj)))) ⟨u0, cuts.le⟩ ⟨plus, (minus.low sound).1⟩ c z])
      tendsto_id fun _ => insert_subset_insert (singleton_subset_iff.2 ⟨u, cuts.mem, rfl⟩),
    ⟨apt.plain.add plain, good cuts, (S.N · • u), fun _ => ⟨u, cuts.mem, rfl⟩, by
      simpa only [image_singleton] using! good (D := {u.1}) ⟨toFinite _, forall_mem_singleton.2 ⟨u0, plus, minus⟩, rfl, cuts.le,
        forall_mem_singleton.2 (cuts.below _ cuts.mem)⟩⟩, x, mem⟩

set_option maxHeartbeats 1600000 in
theorem hasBlurs (split : Splits w A R) (low : (C.T.innerBase C.target.square.full).size ∘ w.σ ∈ X.lows (pencils w)) (first : Thins X X₁ w R A true)
    (second : Thins X₁ X₂ w A R false) (f : X.Hom X₂ id) (fast : HasNorms w X₂) : Long.HasSmoothings w X₂ := by
  obtain ⟨⟨U₁, c₁, 𝓡, few, pulls, first⟩, U₂, c₂, 𝓢, few', pulls', second⟩ := And.intro first second
  obtain ⟨U₃, c₃, fast⟩ := fast
  refine ⟨⟨f⟩, 1, _, convex_add (convex_add c₁ c₂) (convex_add c₃ Divisors.majorant_mem), fun m => ?_⟩
  obtain ⟨⟨c, c1, first⟩, c', c1', second⟩ := And.intro (first m) (second m)
  filter_upwards [(eventually_ge_atTop (c' * c)).ratCast_atTop] with s late k eq
  obtain ⟨b, b0, fast⟩ := fast s k eq
  have maj := Summit.Near.isBig_majorant X
  refine ⟨lower w + C.fast ∘ w.σ, add_nonneg (add_nonneg low.2.1 (plain_ends 0).2) w.grid.first.1, ((Plain.base low).add (plain_ends _).1).add Plain.legs.1,
    ((frequently_stable (few.union few') fun ρ m => m.elim (pulls ρ) (pulls' ρ)).and_eventually (fast.and ((first s k eq).and (second s k eq)))).mono
      fun H ⟨⟨large, stable⟩, fast, first, second⟩ => ⟨large, fun S e fixed size heavy plain base => ?_⟩⟩
  subst e
  have apt : PlainScaleHypotheses w s (U₁ + U₂) m S := .mono ⟨fixed, size, heavy, plain, base⟩ (convex_add c₃ maj.1)
  obtain ⟨j, first, second⟩ := ((first large (stable · <| .inl ·) S rfl (apt.mono c₂)).and (second large (stable · <| .inr ·) S rfl ((add_comm U₁ U₂ ▸ apt).mono c₁))).exists
  obtain ⟨δ, first, second, δ0, δ1⟩ := (first.and (second.and (Ioc_mem_nhdsGT one_pos))).exists
  have := heavy.1
  have crude := ((fast large).2 S.pos S.lim (apt.weighs sound (g := 0) (convex_of (convex_add (convex_add fixed c₃) (convex_add c₁ c₂))) .zero le_rfl
    (convex_of (convex_add (convex_add fixed maj.1) (convex_add c₁ c₂))))).2
  rw [add_zero] at crude
  refine ⟨j, ⟨⟨f⟩, Long.isBig_of_le X₂ large, b, b0, crude⟩, δ, δ0, fun ω lim => ?_⟩
  obtain ⟨r, l, l1, concave⟩ := exists_concave lim (add_pos one_pos (cost_twist_constant_pos d 1))
  obtain ⟨l₁, one, second⟩ := second r nofun l l1
  obtain ⟨l₂, one, first⟩ := first root (fun _ => rfl) l₁ one
  obtain ⟨⟨l₃, -, bound⟩, n, n0, -, covers⟩ := And.intro (exists_bound (H := S.H) d root one (le_add_of_nonneg_left (abs_nonneg m))) (apt.covers split)
  refine ⟨(l₃ * √·), by simpa using root.lim.const_mul l₃, fun g pg g0 x mem D fin small ⟨u, i, le⟩ below a a1 caps => ?_⟩
  have cuts : Cuts w s j δ (S.B.1 + g.1) D u := ⟨fin, small, i, le.trans (smul_le_of_le_one_left (posPart_nonneg _) δ1),
    fun u m => (below u m).trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right g0) δ0.le)⟩
  have cZ := convex_add S.B.2 (Plain.low pg sound).1
  have am {N : ℝ} (z : 0 ≤ N) : IsAmple (X.self.all.rich S.H) (⟨S.U, S.deg⟩ + N • (⟨S.B, S.mem⟩ + g) : Deg S.H) := IsAmple.add (by exact S.ample) (convex_smul cZ z)
  specialize first pg g0 cuts x mem a a1 ((caps.and ((S.lim.const_mul_atTop mem.1).eventually_ge_atTop n)).mono fun i ⟨caps, late⟩ =>
    bound (by simpa only [one_mul] using caps : Long.Caps X _ _ (⟨S.U, S.deg⟩ + S.N i • (⟨S.B, S.mem⟩ + g)) (⟨S.U, S.deg⟩ + (x * S.N i) • (⟨S.B, S.mem⟩ + g)) _ _)
      ⟨am (n0.trans late), convex_of (convex_smul cZ (mul_nonneg (sub_nonneg.2 mem.2) (S.pos i).le))⟩ (le_of_le_of_eq (add_le_add (size.2.trans (smul_le_smul' (le_abs_self m)
        (covers.trans (add_le_add le_rfl (smul_le_smul' late (le_add_of_nonneg_right g0) (n0.trans late) S.nonneg))) (abs_nonneg m) maj.2))
        (le_add_of_nonneg_left (add_nonneg split.own.2 split.rest.2))) (by simp only [Bool.cond_true]; push_cast; module)))
  specialize second pg g0 cuts x mem _ (one_le_mul_of_one_le_of_one_le c1 a1) (by simpa only [add_left_comm (x • R)] using! first)
  filter_upwards [second] with i bound
  rw [one_mul]
  have under := Long.isUnder_smul (X := X₂) (am (S.pos i).le) mem
  refine Long.Caps.mono (fun Y E m fine firm _ => bound _ under (le_trans ?_ (le_smul_of_one_le_left
    (smul_nonneg mem.1.le (add_nonneg S.big.2 (smul_nonneg (S.pos i).le (add_nonneg S.nonneg g0)))) l1)) fine ⟨firm.1, firm.2, fun θ k => ?_⟩ trivial) le_rfl
      (by rw [pow_one, ← mul_assoc]; gcongr)
  · exact le_of_eq_of_le (by simp only [Bool.cond_false]; push_cast; module) (smul_le_smul_of_nonneg_left
      (add_le_add (le_of_add_le_of_nonneg_left (split.eq.ge.trans size.1) (plain_ends 0).2) le_rfl) mem.1.le)
  have := cost_twist_constant_pos d 1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (concave θ k) firm.1.le)
  rw [mul_min_of_nonneg _ _ firm.1.le]
  exact le_min (firm.3 θ k) ((Long.thin_le_size under.top under ⟨k.1.le, k.2⟩).trans (by grw [firm.2, mul_comm]))

omit sound in
theorem thins_zero : Thins X X w 0 A true := ⟨0, .zero, ∅, countable_empty, nofun, fun _ => ⟨1, le_rfl, fun _ _ _ => .of_forall fun _ _ _ _ _ _ => .of_forall fun _ =>
  .of_forall fun _ _ e l one => ⟨l, one, fun _ _ _ _ _ _ _ _ _ _ => by simp [e rfl]⟩⟩⟩

end FormsAsCovers.Summit.Far.WingBlurStep
