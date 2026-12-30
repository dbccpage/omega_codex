import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SecondCover.InteriorTameness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SecondCover.Plateau
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.TwoRanks

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Covers

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite GaussianFoundations.Galois
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open Middle (Legs)
open Diagonal (flatGroundFieldEmbedding)
open Robustness.Inner (Slight)
open Summit.Products.Rough (HasLengths)
open scoped ENNReal Grand.Volume NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k K : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε κ δ a x y : ℝ}

namespace RayWindowData
open Setting
variable {A : Setting E H c T k 𝓣 ε} (V : RayWindowData κ A) (j : Bool) {q : E.I × ℕ} {D : Deg H} {v u o Z z α : E.I × ℕ → Deg H}

theorem thin_of_le [NeZero d] {R : Type} [Ring R] [BigLength R] [Algebra ℚ R] {F : (X.self.all.axes H).Mod R} {g p : Deg H} (cg : Cvx g) (cv : Cvx p) (le : Cvx (g - p))
    (h : Tendsto (Hodge.thinOf g · F) (𝓝[>] 0) (𝓝 0)) : Tendsto (Hodge.thinOf p · F) (𝓝[>] 0) (𝓝 0) := by
  have := Transport.cost_twist_constant_pos d 1; have dom : Dom (X.self.all.rich H) g p := ⟨cg.add cv, le⟩
  refine squeeze_zero' (.of_forall fun _ => Transport.thin_nonneg ..) ?_ (mul_zero (cost d 1 * (1 + cost d 1)) ▸ h.const_mul _)
  filter_upwards [Ioc_mem_nhdsGT one_half_pos] with θ m
  grw [Hodge.thinOf, Transport.thin_le (A := X.self.all.rich H) (K := 1) cg (by rwa [one_smul]), Hodge.thin_le_thinOf cg (dom.smul m.1.le) m.2, mul_assoc]

set_option maxHeartbeats 1600000 in
theorem shape [NeZero d] {Y Y' : X.Over} {g : Degrees X H} {𝒵} {M : Bool → Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)} {n : ℕ} {J γ p}
    (S : Presented g c (c.step d) 𝒵 R Y') (w : Window g c.T) {C E} (k : S.Complex J j C E) (cv : Cvx p) (le : Cvx (g.p - p)) (pos : 0 ≤ p.1) (long : n ≤ c.K) :
    Diagonal.SheafComparison.Shape p n (2 * c.η) ((S.upper.read J γ).sp ((S.lower j).read J γ)) E.obj.chi := by
  obtain ⟨⟨_, u, v, near⟩, f, same⟩ := And.intro k.span (S.upper.exists_renumbered (S.lower j) J γ)
  obtain ⟨K0, d0⟩ := And.intro c.K0 (d.cast_nonneg (α := ℝ))
  have η0 := c.η0.le
  have win {t} (m : t ∈ Finset.Icc 1 n) : (S.cover J j w).InNefDegreeRange 0 c.K (t • p) := ⟨(cv.smul t.cast_nonneg).nef,
    ((le.smul t.cast_nonneg).add (g.cp.smul (sub_nonneg.2 ((Nat.cast_le.2 (Finset.mem_Icc.1 m).2).trans long)))).nef⟩
  replace near {t} (m) := near _ (w.cvx (win (t := t) m).cvx.1) (win m).cvx.2
  obtain ⟨x, x0⟩ := exists_error (A := S.upper.ground J) (fun _ => S.upper.ne_top _ ⊥) (inf_le_left (b := S.lattice J)) (inf_le_left (a := (S.lower j).ground J) (b := S.kernel J j))
  obtain ⟨y, y0⟩ := exists_error (S.finite J) (inf_le_right (a := S.upper.ground J)) (inf_le_right (a := (S.lower j).ground J) (b := S.kernel J j))
  have thick : Diagonal.SheafComparison.Thick p E := .of_thin (U := Transport.injective X.self H) (fun _ z => ⟨_, 1, X.self.all.one (smul_nonneg z.le pos), isUnit_one, rfl⟩)
    (thin_of_le g.cp cv le <| squeeze_zero' (.of_forall fun _ => Transport.thin_nonneg ..) (mem_of_superset (Ioc_mem_nhdsGT one_pos) k.thin) (tendsto_modulus c.lim d c.s))
  refine ((Values.shape_moved (m := Values.renumber X γ) (η := 2 * c.η) ⟨E, thick, rfl, ?_, fun t m => (k.regular ((In.of (win m).cvx.1 (win m).cvx.2).mono g.cp (by nlinarith))).trans_le
    (by positivity)⟩ (fun _ _ => rfl) pos).close (.hom f le_rfl fun _ _ => same _)).mono le_rfl (zero_add _).le
  refine (((Diagonal.SheafComparison.Close.hom x le_rfl fun t m => (x0 _ ?_ ?_).le).symm.trans (.hom y le_rfl fun t m => (y0 _ ?_ ?_).le)).trans
    (.trans (.symm (.hom u η0 fun _ m => le_of_add_le_of_nonneg_left (near m) (isoError_nonneg _))) (.hom v η0 fun _ m => le_of_add_le_of_nonneg_right (near m) (isoError_nonneg _)))).mono le_rfl (by linarith)
  all_goals simp only [Sub.row_inf, Part.ground, Level.rows_eq (win m), inf_idem]

variable (X) [NeZero d] (r : ℕ)

set_option maxHeartbeats 1600000 in
theorem eventually_agree : ∀ᶠ K : ℕ in atTop, ∃ Λ : ℝ, ∀ {N far k c T 𝓣 ε H κ} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {V : RayWindowData κ A} {o Z j δ a x y v u z t b b' am} {σ τ σ' τ' : A.Rank},
    V.IsReady j K δ a x v u o Z z → y ∈ Set.Icc 0 (δ / 6) → Values.Governs (H := fun _ => H) (h := v) r E.T.𝒰 am (fun q => {(z q).1}) t b σ τ →
    Values.Governs (H := fun _ => H) r E.T.𝒰 am (fun q => {(z q).1}) t b' σ' τ' → letI M q := (A.top (V.aim o a y) q).sp (A.bot V.W j a (V.aim o a y) q)
    |σ M - σ' M| ≤ Λ * δ ∧ ∃ s, ∀ᶠ q in E.T.𝒰, ∀ t ∈ Finset.Icc 1 r, len ((M q).obj (t • v q)) ≤ s := by
  obtain ⟨m, C, both⟩ := exists_agree X r
  filter_upwards [eventually_ge_atTop (m + r + 4 + Inner.room d 1)] with K long
  obtain ⟨⟨Λ, Λ0, s, eased⟩, L, size⟩ := And.intro (exists_eventually_isNearlyRegularMod K X) (exists_bound (𝔠 := 𝔠) X K (by omega))
  refine ⟨C * Λ, fun {_ _ _ c _ _ _ H κ E A V o Z j δ a x y v u z t b b' am σ τ σ' τ'} ready my g g' => ?_⟩
  have ray := ready.aimed my; have inner := ready.inner A.still
  replace size := size ready my
  generalize V.aim o a y = α at ray size ⊢
  have small := ray.small
  let U q := (((A.S q).lower j).twist (α q + a • (V.W q).e)).sup (((A.S q).lower j).twist (α q))
  replace eased := eased (n := (m + r + 1 : ℕ)) ray inner (fun _ => V.areRows j) (by norm_cast; omega) (by norm_cast; omega) ready.wide
  have quot := (ray.dom.and ready.eventually_ray_mem).mono fun q k => have cv := cvx (am q); (A.S q).isQuotient (n := m) (α := α q) (Z := U q) j (V.W q) (fun _ => le_sup_right) (ready.mem q)
    ((ready.below k.2.1).mono (A.g q).cp (small.trans (by norm_num))) (ready.large q).nonneg cv (In.mono k.1.1 cv (small.trans (by norm_num))) (k.2.2.mono cv (small.trans (by norm_num)))
  have bed (k) := size.mono fun q size => (A.S q).oddBed (n := m) (h := v q) (b := m • v q + (α q - (A.g q).h)) (B := bound c d (extent c d K κ L) (m + m)) renumbers k
    fun t i => ENNReal.toReal_le_of_le_ofReal bound_nonneg (by
      rw [← add_assoc, ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul]; exact (Rk_site freeCoverPerm _ ⊥).ge.trans (size (add_le_add i.2 (le_refl (m : ℝ)))))
  have := both (flatGroundFieldEmbedding <| A.Y' ·) (A.top α) (A.bot V.W j a α) (A.killed j α) (fun q => (U q).read _ _) (A.S · |>.sheaf)
    (fun q => (A.S q).frame.part.grounds sectionSites freeCoverPerm (U q) (α q - (A.g q).h)) (fun _ => Part.isFinite _) (fun _ => Part.read_sup ..) g g' (mul_pos Λ0 inner.pos) eased quot (⟨_, bed ·⟩)
  exact ⟨this.1.trans_eq (mul_assoc ..).symm, s, this.2⟩

set_option maxHeartbeats 1600000 in
theorem exists_value : ∃ Λ : ℝ, ∀ {N far k c T 𝓣 ε H κ} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {V : RayWindowData κ A} {o Z j K δ a x v u z t b} {σ τ : A.Rank} {Y : E.I × ℕ → X.Over}
    {F : ∀ q, (Y q).Cx H}, V.IsReady j K δ a x v u o Z z → r + d ≤ K → Values.Governs (H := fun _ => H) r E.T.𝒰 V.ample (fun q => {(z q).1}) t b σ τ →
    (∀ q g, In (c.range d) (A.g q).p g → Summit.Model.dim (A.M q j) g = (F q).obj.chi g) →
    ∀ᶠ q in E.T.𝒰, |σ (fun q => ((A.S q).upper.read sectionSites freeCoverPerm).sp (((A.S q).lower j).read _ _)) - t q (F q).obj.chi| ≤ b * (Λ * c.η) := by
  refine ⟨2 + 4 * (2 ^ (d + 1) * (d + 2)), fun {_ _ _ c _ _ _ H κ E A V o Z j K δ a x v u z t b σ τ Y F} h long g same => ?_⟩
  obtain ⟨vol, _, complex⟩ := And.intro V.vol (eventually_complex X).exists
  choose Q spec using fun q => complex (A.S q).toLevel sectionSites j
  have shape (q) := shape (γ := freeCoverPerm) (n := K + 1) j (A.S q) (V.W q) (spec q) (V.cp q) (V.le q) (V.large q).nonneg (mod_cast h.long)
  have η0 := c.η0
  have K0 := c.K0
  have bed (q) (vol : X.vol (A.g q).p ≤ κ * X.vol (A.g q).u) : Values.HasFreeCover (𝕋 := flatGroundFieldEmbedding (A.Y' q)) r (V.p q) (c.m * κ * (2 * (r + 1) + 1) ^ d)
      (((A.S q).upper.read sectionSites freeCoverPerm).sp (((A.S q).lower j).read _ _)) := by
    obtain ⟨⟨Γ, ι, -, free, of, dim, -⟩, p, onto⟩ := And.intro ((A.S q).isLaid.exists_free renumbers (A.S q).closed (A.g q).big.nonneg)
      (exists_onto (((A.S q).lower j).read sectionSites freeCoverPerm) (A.S q).upper.isFinite)
    exact ⟨Γ, _, ι, p, free, of, fun x m => have z := zero_le_one.trans m.1
      (dim _).trans ((A.S q).upper_len (V.W q) vol ((V.cp q).smul z) (((V.le q).smul z).add ((A.g q).cp.smul (sub_nonneg.2 m.2))).congr r.cast_nonneg), onto⟩
  refine (g.shape (η := (2 + 4 * (2 ^ (d + 1) * (d + 2))) * c.η) (by positivity) ((vol.and h.eventually_ray_mem).mono fun q k => ⟨bed q k.1,
    ⟨(V.ample q).axes, inferInstance, IsAmple.axes_h _, fun t i => ((shape q).irregularity_le_of_same_axes _ (IsAmple.axes_h _) i.1 (by have := i.2; omega)).trans (by linarith only [η0])⟩,
    fun y e => Subtype.ext e ▸ subquotient_act_eq_zero (Part.isFinite _) (h.mem q).2
      ((A.S q).upper_le j (V.W q) (h.mem q).1 (h.mem q).2 ((h.below k.2.1).mono (A.g q).cp (h.small.2.trans (by norm_num))))⟩)).mono fun q k => ?_
  rw [← show (Q q).obj.chi = (F q).obj.chi from congrArg DFunLike.coe (Transport.polyFun_ext_range (p := Grand.GradedComplexes.hilbert (Q q)) (q := Grand.GradedComplexes.hilbert (F q))
    (((A.g q).ap X.self).smul (show 0 < c.range d by positivity)) fun g m => ((spec q).chi m).trans (same q g m))]
  exact k ((shape q).mono (by omega) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) η0.le))

variable {X r V j} in
theorem IsReady.isRooted (h : V.IsReady j K δ a x v u o Z z) {w : E.I × ℕ → Deg H} (le : ∀ q, Cvx (2 • w q) ∧ Cvx ((A.g q).p - 2 • w q))
    (good : ∀ᶠ q in E.T.𝒰, IsAmple (X.self.all.rich H) (w q) ∧ (∃ x > (0 : ℝ), x • H.1 ≤ (w q).1) ∧ Dom (X.self.all.rich H) (w q) (z q)) :
    letI C := V.covers j fun q => ⟨_, le q⟩; Values.IsRooted (H := fun _ => H) (𝕋 := (flatGroundFieldEmbedding <| A.Y' ·)) E.T.𝒰 w z fun q => (C q).Γ.sp (C q).Rel :=
  ⟨_, (good.and (V.vol.and h.eventually_ray_mem)).mono fun q k => ⟨k.1.1, k.1.2.1, (h.mem q).2, k.1.2.2,
    (A.S q).rooted j (V.W q) k.2.1 renumbers (cvx k.1.1) ((le q).2.add (cvx k.1.1)).congr, subquotient_act_eq_zero (Part.isFinite _) (h.mem q).2 fun D =>
      ((A.S q).upper_le j (V.W q) (h.mem q).1 (h.mem q).2 ((h.below k.2.2.1).mono (A.g q).cp (h.small.2.trans (by norm_num))) _).trans_eq (congrArg _ (add_right_comm ..))⟩⟩

set_option maxHeartbeats 1600000 in
theorem exists_rank : ∃ N₀ > 0, ∀ᶠ K : ℕ in atTop, ∃ Λ Λ' : ℝ, ∀ {N far k c T 𝓣 ε H κ} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {V : RayWindowData κ A} {o Z j δ a x y v u z b b' b'' am}
    {t t' : E.I × ℕ → Transport.Test H} {σ τ : A.Rank} {Y : E.I × ℕ → X.Over} {F : ∀ q, (Y q).Cx H}, V.IsReady j K δ a x v u o Z z → y ∈ Set.Icc 0 (δ / 6) →
    (∀ ξ, ∃ u', Robustness.Whole.Data.Feeds E.T.𝒰 (V.covers j ξ) (fun q => {(z q).1}) N₀ K δ x t t' v u u') →
    (∀ᶠ q in E.T.𝒰, Diagonal.SheafComparison.HasNorm X (t q) (V.p q) b ∧ Diagonal.SheafComparison.HasNorm X (t' q) (v q) b') →
    Values.Governs (H := fun _ => H) (h := v) r E.T.𝒰 am (fun q => {(z q).1}) t' b'' σ τ → (∀ q g, In (c.range d) (A.g q).p g → Summit.Model.dim (A.M q j) g = (F q).obj.chi g) →
    letI M q := (A.top (V.aim o a y) q).sp (A.bot V.W j a (V.aim o a y) q)
    (∀ᶠ q in E.T.𝒰, |σ M - t q (F q).obj.chi| ≤ Λ * δ + Λ' * (1 + b) * c.η) ∧ ∃ s, ∀ᶠ q in E.T.𝒰, ∀ t ∈ Finset.Icc 1 r, len ((M q).obj (t • v q)) ≤ s := by
  refine (Fine.exists_core X).imp fun N₀ => .imp_right fun core => ?_
  obtain ⟨m, core, le⟩ := (core.and (eventually_ge_atTop r)).exists
  obtain ⟨Λ', value⟩ := exists_value (𝔠 := 𝔠) X m
  filter_upwards [core, eventually_agree (𝔠 := 𝔠) X m, eventually_ge_atTop (m + d)] with K ⟨Λ₂, core⟩ ⟨Λ₁, agree⟩ long
  refine ⟨Λ₁ + Λ₂, m * Λ', fun {_ _ _ c _ _ _ H κ E A V o Z j δ a x y v u z b b' b'' am t t' σ τ Y F} h my feeds norm g same => ?_⟩
  obtain ⟨⟨k, one, fixed⟩, δ0, _⟩ := And.intro h.fixed (And.intro (h.inner A.still).pos h.small.2)
  obtain ⟨θ, θ0, eθ⟩ : ∃ θ > 0, θ * k = δ / 4 := ⟨δ / 4 / k, by positivity, by field_simp⟩
  have lθ := (le_mul_of_one_le_right θ0.le one).trans_eq eθ
  obtain ⟨w, ew⟩ : ∃ w : E.I × ℕ → Deg H, ∀ q, w q = (θ / 2) • (V.p q) + (δ / 16) • Z q := ⟨_, fun _ => rfl⟩
  have base (q) := (h.base q).1.1.smul (x := δ / 16) (by positivity)
  have ample (q) : IsAmple (X.self.all.rich H) (w q) := ew q ▸ ((V.ample q).smul (half_pos θ0)).add (base q).nef
  have under (q) {l : ℝ} (lo : δ ≤ l) : Cvx (2 • w q) ∧ Cvx (l • (V.p q) - 2 • w q) := ⟨((cvx (ample q)).add (cvx (ample q))).congr,
    (((V.cp q).smul (x := l - θ - δ / 8) (by linarith)).add ((h.base q).2.2.smul (x := δ / 8) (by positivity))).congr (by rw [ew]; module)⟩
  have fits (q) : Cvx (2 • w q) ∧ Cvx ((A.g q).p - 2 • w q) := (under q (l := 1) (by linarith)).imp_right fun k => (k.add (V.le q)).congr
  let ξ : A.Twists := fun q => ⟨_, fits q⟩
  have eq (q D) : D + (V.aim o a y q - (θ • (V.p q) + (δ / 8) • Z q)) + 2 • w q = D + V.aim o a y q := by rw [ew]; module
  obtain ⟨_, feeds⟩ := feeds ξ
  obtain ⟨σ₁, _, σ₂, _, g₁, g₂, near⟩ := core (fun q => V.trueCover j ξ q) (β := fun q => -(2 • w q)) (A := A.top (V.aim o a y))
    (R := A.bot V.W j a (V.aim o a y)) (A' := fun q => (A.S q).upper.read _ _) (R' := fun q => ((A.S q).lower j).read _ _)
    (h.twisted ξ (θ := θ) (e := δ / 8) (y := y) θ0.le (by positivity) one (by linarith only [h.le my, eθ, δ0]) fixed) (h.inner ξ) h.wide h.small.1 (A.g · |>.big)
    (h.isRooted fits (h.little.mono fun q l => ⟨ample q, let ⟨x, x0, l⟩ := (V.large q).exists_below (H := H); ⟨θ / 2 * x, by positivity, by
      rw [ew, mul_smul]; exact le_add_of_le_of_nonneg (smul_le_smul_of_nonneg_left l (half_pos θ0).le) (smul_nonneg (by positivity) (h.base q).1.2)⟩,
      ((Transport.Dom.zero ((V.ample q).smul (half_pos θ0)).nef).add l).congr (ew q).symm⟩))
    ⟨⌈2 / θ⌉₊, .of_forall fun q => (((cvx (ample q)).smul (sub_nonneg.2 (Nat.le_ceil (2 / θ)))).add ((base q).smul (x := 2 / θ) (by positivity))).congr (b := ⌈2 / θ⌉₊ • w q - (V.p q))
      (by rw [ew]; match_scalars <;> field_simp <;> ring)⟩ feeds
    ((norm.and h.eventually_ray_mem).mono fun q k => ⟨⟨(V.large q).exists_below, k.2.1, k.1.1⟩, ⟨(h.large q).exists_below, k.2.2, k.1.2⟩, (In.of (under q le_rfl).1 (under q le_rfl).2).neg⟩)
    (fun _ => Part.isFinite _) (fun q D cv => ⟨A.top_eq V.W j ξ (eq q D) cv, A.bot_eq V.W j ξ (eq q D)⟩)
    fun q D => ⟨congrArg (site freeCoverPerm <| (A.S q).upper.row ·) (neg_add_cancel_right D (2 • w q)).symm,
      congrArg (site freeCoverPerm <| ((A.S q).lower j).row ·) (neg_add_cancel_right D (2 • w q)).symm⟩
  obtain ⟨first, s, size⟩ := agree h my (g.mono le) g₁
  exact ⟨(value h long g₂ same).mono fun q last => ((abs_sub_le ..).trans (add_le_add ((abs_sub_le ..).trans (add_le_add first near)) last)).trans_eq (by ring),
    s, size.mono fun _ k t i => k t (Finset.Icc_subset_Icc_right le i)⟩

set_option maxHeartbeats 1600000 in
theorem exists_shown (N₁ r : ℕ) {R : ℕ} (R0 : 0 < R) : ∃ N₀ > 0, ∀ᶠ K : ℕ in atTop, ∃ (Λ' L : ℝ) (s : ℝ≥0), ∀ᶠ Λ : ℝ≥0 in atTop, ∀ {N far k c T 𝓣 ε H κ} {E : Middle.Scene 𝔠 X N far}
    {A : Setting E H c T k 𝓣 ε} {V : RayWindowData κ A} {o Z j a x y u z b b' b'' ρ ξ v} {δ : ℝ≥0} {C : Robustness.Whole.Charts X} (e : Turning X C.model H ρ) {p : E.I × ℕ → Deg H} {am}
    {t : E.I × ℕ → Transport.Test H} {Y : E.I × ℕ → X.Over} {F : ∀ q, (Y q).Cx H}, letI 𝕋 q := Values.slowCopier (flatGroundFieldEmbedding (A.Y' q)) C; ∀ {σ : Bool → Values.Ground (fun _ => H) 𝕋 → ℝ},
    Values.IsTurn e.shift → (∃ x ≥ (1 : ℝ), H.1 ∘ ρ ≤ x • H.1) → V.IsReady j K δ a x (e.deg <| p ·) u o Z z → y ∈ Set.Icc 0 (δ / 6 : ℝ) →
    (∀ ξ, ∃ u', Robustness.Whole.Data.Feeds E.T.𝒰 (V.covers j ξ) (fun q => {(z q).1}) N₀ K δ x t (ExactTestTheory.moved ρ <| t ·) (e.deg <| p ·) u u') →
    (∀ᶠ q in E.T.𝒰, Diagonal.SheafComparison.HasNorm X (t q) (V.p q) b ∧ Diagonal.SheafComparison.HasNorm X (ExactTestTheory.moved ρ (t q)) (e.deg (p q)) b') →
    Values.Governs (H := fun _ => H) (𝕋 := 𝕋) (h := p) N₁ E.T.𝒰 am (fun q => {(z q).1}) t b'' (σ true) (σ false) →
    (∀ q g, In (c.range d) (A.g q).p g → Summit.Model.dim (A.M q j) g = (F q).obj.chi g) → Tendsto (fun q => t q (F q).obj.chi) E.T.𝒰 (𝓝 v) →
    (∀ᶠ q in E.T.𝒰, 0 ≤ (p q).1 ∧ (z q).1 ∘ ρ = z q) → Λ' * (1 + b) * c.η ≤ δ → ξ ∈ Set.Ioc 0 (δ : ℝ) → deepModuleThinness d (c.range d) c.ω c.s ξ ≤ δ →
    Slight E.T.𝒰 (V.covers j A.still) (fun q => ξ • ((e.deg (p q)).1 - (V.p q).1) - x • (V.W q).e.1) →
    ∀ l ⦃θ⦄ ⦃δ' : ℝ≥0⦄, θ ∈ Set.Icc 0 16⁻¹ → ((1 + 64 * θ) ^ d - 1) * bound c d (extent c d K κ L) (2 * (r + R : ℕ) + 2) ≤ δ' →
      IsShown E.T.𝒰 𝕋 am (fun q => {(z q).1}) σ l R r θ ξ (bound c d (extent c d K κ L) (d + 2)) s v δ' (Λ * δ) (bound c d (extent c d K κ L) · |>.toNNReal)
        fun q => (e.side (A.top (V.aim o a y) q) (A.bot V.W j a (V.aim o a y) q) :) := by
  obtain ⟨m, l₁, l₂⟩ := ((eventually_ge_atTop (N₁ + ((d + 2) * (d + 1 + 2) + (d + 1)))).and (eventually_ge_atTop (N₁ * (Hodge.flawCostConstant d (d + 1) + 1)))).exists
  refine (exists_rank (𝔠 := 𝔠) X m).imp fun N₀ => .imp_right fun rank => (rank.and (eventually_tame (𝔠 := 𝔠) X (r + R))).mono fun K ⟨⟨Λ₁, Λ', rank⟩, Λ₂, _, s, L, tame⟩ => ⟨Λ', L, s.toNNReal, ?_⟩
  filter_upwards [eventually_ge_atTop Λ₂, eventually_ge_atTop (Λ₁ + 1).toNNReal] with Λ le le'
  intro _ _ _ c _ _ _ H κ E A V o Z j a x y u z b b' b'' ρ ξ v δ C e p am t Y F σ turn top h my feeds norm g same lim fixed tiny mξ thin under l θ δ' mθ jump
  replace tame := tame e am turn top h my mξ thin under
  replace le := mul_le_mul_left le δ
  have long : (r : ℝ) ≤ (r + R : ℕ) := Nat.cast_le.2 le_self_add
  have key {t b'' σ τ v} (feeds : ∀ ξ, ∃ u', Robustness.Whole.Data.Feeds E.T.𝒰 (V.covers j ξ) (fun q => {(z q).1}) N₀ K δ x t (ExactTestTheory.moved ρ <| t ·) (e.deg <| p ·) u u')
      (norm : ∀ᶠ q in E.T.𝒰, Diagonal.SheafComparison.HasNorm X (t q) (V.p q) b ∧ Diagonal.SheafComparison.HasNorm X (ExactTestTheory.moved ρ (t q)) (e.deg (p q)) b')
      (g : Values.Governs (H := fun _ => H) (𝕋 := fun q => Values.slowCopier (flatGroundFieldEmbedding (A.Y' q)) C) N₁ E.T.𝒰 am (fun q => {(z q).1}) t b'' σ τ)
      (lim : Tendsto (fun q => t q (F q).obj.chi) E.T.𝒰 (𝓝 v)) : letI B q := e.side (A.top (V.aim o a y) q) (A.bot V.W j a (V.aim o a y) q)
      |σ (fun q => (B q).G.sp (B q).N) - v| ≤ (Λ * δ : ℝ≥0) := by
    obtain ⟨near, s, size⟩ := rank (t := t) (t' := (ExactTestTheory.moved ρ <| t ·)) (b := b) (b' := b') h my feeds norm (g.res (𝕋 := (flatGroundFieldEmbedding <| A.Y' ·)) turn (fun _ => e.same)
      (fixed.mono fun q k => ⟨k.1, top, forall_eq.2 ⟨(h.mem q).2, k.2⟩⟩) l₁ l₂) same
    refine le_of_eq_of_le (congrArg (|· - v|) (e.rank_eq (𝕋 := (flatGroundFieldEmbedding <| A.Y' ·)) g.1 (fun _ => Part.isFinite _)
      (size.mono fun _ k t i => k t (Finset.Icc_subset_Icc_right (le_self_add.trans l₁) i)))) ((le_of_tendsto (lim.const_sub _).abs near).trans ?_)
    exact (add_le_add le_rfl tiny).trans ((add_one_mul ..).ge.trans (mul_le_mul_of_nonneg_right (Real.toNNReal_le_iff_le_coe.1 le') δ.2))
  refine ⟨fun q => ⟨fun _ => Part.isFinite (J := sectionSites) ((A.S q).frame.part.twist _) _, inf_le_left⟩, (tame.and (fixed.and h.eventually_ray_mem)).mono fun q ⟨k, fix, slim⟩ => ?_, fun t => tame.mono fun _ k => k.1 t,
    tame.mono fun _ ⟨_, k, _⟩ => ⟨fun t i => (k.regularDefectLe t ⟨i.1, i.2.trans long⟩).trans le, fun t i => (k.len t ⟨i.1, le_add_right i.2⟩).trans (Real.le_coe_toNNReal s),
      fun _ _ lo i hi => (k.dense lo i (hi.trans (add_le_add long le_rfl))).imp (·.trans (ENNReal.coe_le_coe.2 le)) (·.trans (ENNReal.coe_le_coe.2 le))⟩,
    Bool.rec (key (t := -t) (fun ξ => (feeds ξ).imp fun _ => feeds_neg) (norm.mono fun _ k => ⟨hasNorm_neg k.1, hasNorm_neg k.2⟩) (governs_neg g) lim.neg) (key feeds norm g lim)⟩
  have k := k.2.2 (𝒟 := {(z q).1}) (l := l) ⟨R0, le_add_self⟩ mθ jump fun w i => Subtype.ext i ▸
    ⟨Subtype.ext fix.2, (h.mem q).1, (h.mem q).2, (h.below slim.1).mono (A.g q).cp (h.small.2.trans (by norm_num))⟩
  exact ⟨k.1, k.2, fun t i => k.jump t ⟨i.1, by linarith only [i.2, long]⟩, k.bed, k.dies.imp fun _ => .imp_right (.imp_right (·.trans (ENNReal.coe_le_coe.2 le)))⟩

end RayWindowData

end FormsAsCovers.Summit.Robustness.Covers
