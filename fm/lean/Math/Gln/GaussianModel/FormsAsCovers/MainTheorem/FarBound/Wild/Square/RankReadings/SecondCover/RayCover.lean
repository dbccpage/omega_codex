import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.RowsPreserved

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

theorem cvx_zero_sub_of_dom {D : Deg H} (h : Dom (X.self.all.rich H) 0 D) : Cvx (0 - D) := h.2

abbrev narrow (C : Inner.Cover X) {v : Deg C.H} (am : IsAmple C.A v) (up : 0 ≤ v.1) (edge : Cvx (v - C.e)) : Inner.Cover X :=
  { C with p := v, q := v, ample := am, nonneg := up, e_le := edge, q_le := (sub_self v).symm ▸ zero_mem _ }

theorem narrow_fits {C : Inner.Cover X} {v am up edge} (h : C.Fits K δ) (le : Cvx (C.p - v))
    (flaw : ∀ D, (narrow C (v := v) am up edge).InNefDegreeRange 0 K D → C.InNefDegreeRange 0 K D → Ranks.koszulHomologyLength₃ am.axes (C.Γ.sp C.Rel) D ≤ δ) : (narrow C am up edge).Fits K δ := by
  have dom {x D} (h : Dom C.A (x • v) D) (z : (0 : ℝ) ≤ x) : Dom C.A (x • C.p) D := h.mono (le.smul z).nef
  have win {x D} (h : (narrow C am up edge).InNefDegreeRange 0 x D) (z : 0 ≤ x := by positivity) : C.InNefDegreeRange 0 x D := ⟨h.cvx.1.nef, (h.cvx.2.add (le.smul z)).nef⟩
  exact ⟨fun D m => h.le (win m), fun D D' x m m' z l k => h.step (win m) (win m') z l (dom k z.le), fun B D D' le m m' am =>
    (h.later le (win m) (win m') am).imp_right fun f _ z l k => f z l (dom k z.le), fun D m => flaw D m (win m)⟩

set_option maxHeartbeats 800000 in
theorem fits_narrow {Y Y' : X.Over} {g : Degrees X H} {𝒵 n J γ j w ξ v} {M : Bool → Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)} {S : Level g c ε 𝒵 R Y'.flat n (26 * c.range d) c.ω}
    (am : IsAmple (X.self.all.rich H) v) (up : 0 ≤ v.1) (edge : Cvx (v - (w : Window g c.T).e)) (le : Cvx (g.p - v)) (h : (S.trueCover J γ j w ξ).cover.Fits K δ) (long : K + d + 5 ≤ c.K)
    (k : (narrow (twistCover (S.cover J j w) ξ.2.1) am up edge).Fits K δ) : (narrow (S.trueCover J γ j w ξ).cover am up edge).Fits K δ := by
  refine narrow_fits h le fun D m win => le_of_eq_of_le ?_ (k.flaw ⟨m.1, m.2⟩)
  have fin : ((S.upper.twist ξ.1).ground J).IsFinite := fun _ => S.upper.ne_top _ ⊥
  refine (koszulDefect_site_eq _ (C := ((S.lower j).twist ξ.1).ground J) (β := 0) γ fin (fun _ => reading_fn_eq_siteEnd J γ _) (fun _ => by rw [add_zero]; rfl) fun _ => by rw [add_zero]; rfl).trans ?_
  rw [add_zero]
  refine koszulHomologyLength_congr_rows _ (fun _ => S.finite J _) fin fun k l => ?_
  have : (k : ℝ) < d + 2 := mod_cast l
  have e := Level.rows_eq (Level.mem_interval_twist J ((win.add (Inner.Cover.InNefDegreeRange.smul (w := 0) (k := 1) (D := v) ⟨(cvx am).nef, le.nef⟩ k.cast_nonneg)).mono (by simp) le_rfl))
  rw [Nat.cast_smul_eq_nsmul] at e
  rw [IsAmple.axes_h]; exact ⟨e.1, congrArg _ e.2⟩

theorem Shows.kernel_one {V : Type} {Y : X.Over} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {M : Y.Mod H} {a v h η Γ Ker Δ r} (S : Shows M h η ρ Γ Ker Δ)
    (am : IsAmple (Y.all.rich H) a) (plain : IsPlain M) (cv : Cvx v) (pos : 0 ≤ v.1) (thin : Summit.Model.dim M (a + h) ≤ Summit.Model.reach M (a + h) (a + h + v) 1 + r) : Rk (Γ a ⊓ Ker (a + v)) (Ker a) ≤ .ofReal r := by
  have := plain.space (a + h)
  let f := (mul M (a + h) (a + v + h) 1).hom
  refine (Rk.triangle _ ((S.e.val a).range ⊓ Ker (a + v)) _).trans (add_le_of_nonpos_of_le ((Rk.inf_inf ..).trans (add_nonpos (Rk.le_closure_iff.1 (S.top am).le).le (Rk.self _).le)) ?_)
  rw [← Rk.comap_comap, S.comap am plain, ← Rk.map_bot]
  refine (Rk.mono_left (Submodule.map_le_iff_le_comap (q := f.ker) |>.2 fun ξ m => ?_)).trans ?_
  · change mul M (a + h) (a + v + h) 1 (S.φ.app a ξ) = 0
    rw [← mul_twist]
    refine (map_mul_apply S.φ ξ).symm.trans ((S.comap (am.add cv.nef) plain).le ?_)
    rwa [Submodule.mem_comap, S.e.comm (mem_step (Y.all.one pos) a), map_one, map_one]
  have sum := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := f.ker)) bot_le)
  rw [ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _), ← Rk.map_bot, Submodule.map_top] at sum
  have le : (Rk ⊤ ⊥).toReal ≤ (Rk f.range ⊥).toReal + r := thin.trans_eq (congrArg (Summit.Model.reach M (a + h) · 1 + r) (add_right_comm a h v))
  exact (ENNReal.ofReal_toReal (Rk.ne_top f.ker ⊥)).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem image_le_add {F V : Type} [OpField F] [AddCommGroup V] [Module Fᵐᵒᵖ V] (G G' R R' : Submodule Fᵐᵒᵖ V) : Rk G R ≤ Rk G R' + (Rk G G' + Rk (G' ⊓ R') R) :=
  (Rk.triangle _ (G ⊓ R') _).trans (add_le_add (Rk.self_inf ..).le ((Rk.triangle _ (G' ⊓ R') _).trans (add_le_add ((Rk.inf_inf ..).trans (by simp)) le_rfl)))

theorem rows_mono (C : Inner.Cover X) (A : Sub (C.Y.all.deg C.H) C.φ) {a b : Deg C.H} (l : a.1 ≤ b.1) : A.row a ≤ A.row b := fun v m => by
  simpa [C.eq, value_of (F := C.Y.all) (g := b - a) (C.Y.all.one (sub_nonneg.2 l))] using A.stable (of_mem (b - a) 1) m

variable (X K) in
theorem exists_grows : ∃ Λ > (0 : ℝ), ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {η} {e : InteriorAlongRays.Degs C}, Inner.IsCover 𝒰 C (K + 1) η → (∀ i, Cvx (e i) ∧ Cvx ((C i).p - e i)) →
    Slight 𝒰 C (fun i => -(e i).1) → ∀ᶠ i in 𝒰, ∀ D, ∀ v ∈ Set.Icc (0 : ℝ) 1, (C i).InNefDegreeRange 0 K D → Rk ((C i).Γ.row D) ((C i).Γ.row (D + v • e i)) ≤ .ofReal ((Λ + 1) * η) := by
  refine (Inner.exists_nested X (K + 1)).imp fun Λ ⟨z, nested⟩ => ⟨z, fun {ι 𝒰 C η e} h cv edge => ?_⟩
  obtain ⟨θ, steady, θ0, θ1⟩ := (h.steady.and (Ioc_mem_nhdsGT one_pos)).exists
  have _ (i) : Nonempty {D // (C i).InNefDegreeRange 0 K D} := ⟨0, Cvx.zero.nef, ((cvx (C i).ample).smul K.cast_nonneg).nef⟩
  suffices ∀ᶠ i in 𝒰, ∀ x : {D // (C i).InNefDegreeRange 0 K D} × unitInterval, Rk ((C i).Γ.row x.1) ((C i).Γ.row (x.1 + x.2.1 • e i)) ≤ .ofReal ((Λ + 1) * η) from
    this.mono fun _ k D v m w => k (⟨D, w⟩, ⟨v, m⟩)
  by_contra no
  obtain ⟨x, bad⟩ := Filter.skolem.1 ((Ultrafilter.eventually_not.2 no).mono fun _ => not_forall.1)
  have win (i) : (C i).InNefDegreeRange θ (K + 1 : ℕ) ((x i).1.1 + θ • (C i).q) := ((x i).1.2.add ((C i).mem_interval_q.smul θ0.le)).mono (by simp) (by simpa)
  have step (i) := (cv i).1.smul (x i).2.2.1
  obtain ⟨i, bad, steady, near, -⟩ := (bad.and (steady.and (nested (D := fun i => (x i).1.1 + θ • (C i).q) (D' := fun i => (x i).1.1 + θ • (C i).q + (x i).2.1 • e i) h θ0
    (.of_forall fun i => ⟨win i, (win i).nef θ0.le, Cvx.add ((win i).nef θ0.le) (step i)⟩) (.of_nonpos (by simp))
    ((edge.sup (.of_nonpos (.of_forall fun _ => le_refl 0))).le fun i p => by
      dsimp; obtain l | l := le_total 0 ((e i).1 p)
      exacts [le_max_of_le_right (by nlinarith [(x i).2.2.1]), le_max_of_le_left (by nlinarith [(x i).2.2.2])])))).exists
  rw [add_right_comm] at near
  rw [add_one_mul, ENNReal.ofReal_add (mul_pos z h.pos).le h.pos.le] at bad
  exact bad ((Rk.triangle ..).trans (add_le_add ((Rk.mono_left (rows_mono _ _ (le_add_of_nonneg_right (smul_nonneg θ0.le (C i).nonneg)))).trans near)
    (steady _ ⟨((x i).1.2.cvx.1.add (step i)).nef, (((x i).1.2.cvx.2.add ((cv i).2.smul (x i).2.2.1)).add ((cvx (C i).ample).smul (x := 4 - (x i).2) (by linarith [(x i).2.2.2]))).nef⟩)))

theorem isAimed_of {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {v u o Q ϑ R Z : InteriorAlongRays.Degs C} {θ e l : ℝ} (inner : Inner.IsInner K δ a 𝒰 C) (pos : 0 < x) (small : δ ≤ 32⁻¹)
    (am : ∀ i, IsAmple (C i).A (v i)) (flat : ∀ i, Dom (C i).A 0 (v i - u i)) (unit : ∀ i, Dom (C i).A 0 (ϑ i)) (close : InteriorAlongRays.Close 𝒰 C x (C · |>.q) u)
    (near : Slight 𝒰 C fun i => |(o i).1 - (Q i).1| - x • (C i).e.1) (θ0 : 0 ≤ θ) (e0 : 0 ≤ e) (one : 1 ≤ l) (le : |y| + δ / 8 + θ * l + 2 * e ≤ δ)
    (fixed : ∀ᶠ i in 𝒰, Dom (C i).A (l • v i) (C i).q) (first : ∀ i, Dom (C i).A ((1 : ℝ) • v i) (o i) ∧ Dom (C i).A ((1 : ℝ) • v i) (R i) ∧ Dom (C i).A ((2 : ℝ) • v i) (Z i))
    (second : ∀ i, letI q := (C i).q; Dom (C i).A ((1 : ℝ) • q) (Q i) ∧ Dom (C i).A ((1 : ℝ) • q) (R i) ∧ Dom (C i).A ((2 : ℝ) • q) (Z i)) :
    letI α (o : InteriorAlongRays.Degs C) i := y • o i + (a - a / 8) • ϑ i + (a / 8) • R i - (θ • (C i).q + e • Z i); Fine.IsAimed 𝒰 C δ x v u (α o) (α Q) := by
  have := abs_nonneg y; have := le_mul_of_one_le_right θ0 one; have := inner.nonneg; have := inner.le
  refine ⟨pos, small, am, flat, close, fixed.mono fun i fixed => ?_, ((near.smul (abs_nonneg y)).add (inner.edge.smul (x := (1 - |y|) * x) (mul_nonneg (by linarith) pos.le))).le fun i p => ?_⟩
  · have key {p o} {l : ℝ} (h : Dom (C i).A ((1 : ℝ) • p) o ∧ Dom (C i).A ((1 : ℝ) • p) (R i) ∧ Dom (C i).A ((2 : ℝ) • p) (Z i)) (fixed : Dom (C i).A (l • p) (C i).q) :
        Dom (C i).A ((|y| + |a / 8| + |θ| * l + |e| * 2) • p) (y • o + (a - a / 8) • ϑ i + (a / 8) • R i - (θ • (C i).q + e • Z i)) :=
      ((((Fine.dom_smul h.1 y).add (Fine.dom_smul (k := 0) ((zero_smul ℝ p).symm ▸ unit i) (a - a / 8))).add (Fine.dom_smul h.2.1 (a / 8))).sub
        ((Fine.dom_smul fixed θ).add (Fine.dom_smul h.2.2 e))).congr
    rw [abs_of_nonneg θ0, abs_of_nonneg e0, abs_of_nonneg (a := a / 8) (by positivity)] at key
    exact ⟨(key (first i) fixed).of_le (am i).nef (by linarith), (key (l := 1) (second i) (Dom.refl (C i).q_nef).congr).of_le (C i).q_nef (by linarith)⟩
  refine (sub_le_sub_right (le_of_eq (.trans (congrArg abs ?_) (abs_mul y ((o i).1 p - (Q i).1 p)))) _).trans_eq ?_ <;> dsimp <;> ring

variable (κ) in
structure RayWindowData (A : Setting E H c T k 𝓣 ε) where
  window (q : E.I × ℕ) : Window (A.g q) c.T
  R : Deg H
  rest : Cvx R ∧ 0 ≤ R.1
  room (q : E.I × ℕ) : Cvx ((window q).q - ((window q).e + R))
  p : E.I × ℕ → Deg H
  ample (q : E.I × ℕ) : IsAmple (X.self.all.rich H) (p q)
  large (q : E.I × ℕ) : Diagonal.IsLarge (p q).1
  edge (q : E.I × ℕ) : Cvx (p q - ((window q).e + R))
  le (q : E.I × ℕ) : Cvx ((A.g q).p - p q)
  above : ∃ l > (0 : ℝ), ∀ q, (window q).q.1 ≤ l • (p q).1
  vol : ∀ᶠ q in E.T.𝒰, X.vol (A.g q).p ≤ κ * X.vol (A.g q).u

namespace RayWindowData
open Setting
variable {A : Setting E H c T k 𝓣 ε} (V : RayWindowData κ A) (j : Bool) (ξ : A.Twists) (q : E.I × ℕ)

abbrev W : Window (A.g q) c.T := { V.window q with e := (V.window q).e + V.R, e_nef := (V.window q).e_nef.add V.rest.1, e_le := V.room q }

abbrev trueCover : Values.TrueCover X.self := { (A.S q).trueCover sectionSites freeCoverPerm j (V.W q) (ξ q) with
  p := V.p q, q := V.p q, ample := V.ample q, nonneg := (V.large q).nonneg, e_le := V.edge q, q_le := (sub_self (V.p q)).symm ▸ zero_mem _ }

abbrev covers : Inner.Cover X := (V.trueCover j ξ q).cover

theorem cp : Cvx (V.p q) := cvx (V.ample q)

def IsEven (δ : ℝ) : Prop := ∀ q D, Cvx D → Cvx (c.K • (A.g q).p - (D + V.R)) → Summit.Model.dim ((A.S q).N j) D ≤ Summit.Model.reach ((A.S q).N j) D (D + V.R) 1 + δ

variable {V j ξ q} {D : Deg H}

theorem IsEven.le (h : V.IsEven j δ) (m : x ∈ Set.Icc 0 1) (lo : Cvx D) (hi : Cvx ((c.K - 1) • (A.g q).p - D)) :
    Rk ((A.S q).upper.row D ⊓ ((A.S q).lower j).row (D + x • V.R)) (((A.S q).lower j).row D) ≤ .ofReal δ := by
  have top : Cvx (c.K • (A.g q).p - (D + V.R)) := (((hi.add (V.le q)).add (V.edge q)).add (V.window q).e_nef).congr
  have mono : ((A.S q).lower j).row (D + x • V.R) ≤ ((A.S q).lower j).row (D + V.R) := by
    simpa only [map_one] using! ((A.S q).lower j).maps (a := D + x • V.R) (b := D + V.R) ((A.Y' q).flat.all.one (sub_nonneg.2 (add_le_add le_rfl (smul_le_of_le_one_left V.rest.2 m.2))))
  refine (Rk.mono_left (inf_le_inf_left _ mono)).trans ?_
  rw [(A.S q).upper_eq ((V.W q).cvx lo), (A.S q).lower_eq j ((V.W q).cvx lo) (top.add V.rest.1).congr, (A.S q).lower_eq j ((V.W q).cvx (lo.add V.rest.1)) top, add_sub_right_comm]
  refine ((A.S q).side j).shows.kernel_one (ample_of (A.g q).ample c.quarter ((V.W q).cvx lo) _) ((A.S q).deep j).plain V.rest.1 V.rest.2 ?_
  rw [sub_add_cancel]; exact h q D lo top

theorem dom (h : In x (V.p q) D) (z : 0 ≤ x) : In x (A.g q).p D := ⟨(h.1.add ((V.le q).smul z)).congr, (h.2.add ((V.le q).smul z)).congr⟩

theorem win (h : (V.covers j ξ q).InNefDegreeRange 0 x D) (z : 0 ≤ x := by positivity) : (A.covers V.W j ξ q).InNefDegreeRange 0 x D := ⟨h.cvx.1.nef, (h.cvx.2.add ((V.le q).smul z)).nef⟩

theorem slight {u} (h : Slight E.T.𝒰 (A.covers V.W j ξ) u) : Slight E.T.𝒰 (V.covers j ξ) u := fun θ z => let ⟨l, p, le⟩ := V.above
  (h _ (div_pos z p)).mono fun q k => k.mono (sub_le_sub_right ((smul_le_smul_of_nonneg_left (le q) (div_pos z p).le).trans_eq (by rw [smul_smul, div_mul_cancel₀ _ p.ne'])) _)

theorem slight_iff {u} : Slight E.T.𝒰 (V.covers j ξ) u ↔ ∀ θ > (0 : ℝ), ∀ᶠ q in E.T.𝒰, X.Effective (θ • (V.p q).1 - (u q)⁺) := .rfl

theorem close_iff {u : E.I × ℕ → Deg H} : InteriorAlongRays.Close E.T.𝒰 (V.covers j ξ) x V.p u ↔ (∀ᶠ q in E.T.𝒰, IsConvex (u q).1) ∧
    (Slight E.T.𝒰 (V.covers j ξ) fun q => (V.p q).1 + -x • (V.W q).e.1 - (u q).1) ∧ Slight E.T.𝒰 (V.covers j ξ) fun q => (u q).1 - ((V.p q).1 + x • (V.W q).e.1) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem slight_both {u} (h : Slight E.T.𝒰 (A.cover V.window j) u) : Slight E.T.𝒰 (A.covers V.window j ξ) u ∧ Slight E.T.𝒰 (V.covers j ξ) u :=
  have k : ∀ θ > (0 : ℝ), ∀ᶠ q in E.T.𝒰, X.Effective (θ • (V.window q).q.1 - (u q)⁺) := h; ⟨k, slight k⟩

variable (V) (j)

abbrev aim (o : E.I × ℕ → Deg H) (a y : ℝ) (q : E.I × ℕ) : Deg H := (a / 8 - y) • o q + (a - a / 8) • ((A.r q).Q - (V.window q).e) + (a / 8) • V.R

structure IsReady (K : ℕ) (δ a x : ℝ) (v u o Z z : E.I × ℕ → Deg H) : Prop where
  pos : 0 < x
  ample (q : E.I × ℕ) : IsAmple (X.self.all.rich H) (v q)
  flat (q : E.I × ℕ) : Dom (X.self.all.rich H) 0 (v q - u q)
  unit (q : E.I × ℕ) : Dom (X.self.all.rich H) 0 ((A.r q).Q - (V.window q).e)
  side (q : E.I × ℕ) : Cvx (v q - V.R)
  cover : Inner.IsCover E.T.𝒰 (A.covers V.window j A.still) K (δ / 3)
  close : InteriorAlongRays.Close E.T.𝒰 (V.covers j A.still) x V.p u
  own (q : E.I × ℕ) : Dom (X.self.all.rich H) ((1 : ℝ) • v q) (o q)
  polytope : Slight E.T.𝒰 (V.covers j A.still) fun q => |(o q).1 - (A.r q).Q.1| - x • (V.W q).e.1
  base (q : E.I × ℕ) : (Cvx (Z q) ∧ 0 ≤ (Z q).1) ∧ Cvx ((2 : ℝ) • v q - Z q) ∧ Cvx (V.p q - Z q)
  inner (ξ : A.Twists) : Inner.IsInner K δ a E.T.𝒰 (V.covers j ξ)
  narrow : 40 * (K * x) ≤ a
  small : K * δ ≤ 1 ∧ δ ≤ 32⁻¹
  long : K + 1 ≤ c.K
  fixed : ∃ k ≥ 1, ∀ᶠ q in E.T.𝒰, In k (v q) (V.p q)
  large (q : E.I × ℕ) : Diagonal.IsLarge (v q).1
  mem (q : E.I × ℕ) : (z q).1 ∈ A.𝒵 q ∧ 0 ≤ (z q).1
  little : ∀ᶠ q in E.T.𝒰, In (δ / 16) (Z q) (z q)

namespace IsReady
variable {V j} {v u o Z z : E.I × ℕ → Deg H} (h : V.IsReady j K δ a x v u o Z z)
include h

theorem le (m : y ∈ Set.Icc 0 (δ / 6)) : |a / 8 - y| ≤ δ / 6 := have k := h.inner A.still; abs_le.2 ⟨by linarith [k.nonneg, m.2], by linarith [k.le, k.pos, m.1]⟩

theorem wide (l : y ≤ 40 := by norm_num) : y * (K * x) ≤ a := (mul_le_mul_of_nonneg_right l (mul_nonneg K.cast_nonneg h.pos.le)).trans h.narrow

theorem twisted (ξ) {θ e l : ℝ} (θ0 : 0 ≤ θ) (e0 : 0 ≤ e) (one : 1 ≤ l) (le : |a / 8 - y| + δ / 8 + θ * l + 2 * e ≤ δ) (fixed : ∀ᶠ q in E.T.𝒰, In l (v q) (V.p q)) :
    Fine.IsAimed E.T.𝒰 (V.covers j ξ) δ x v u (fun q => V.aim o a y q - (θ • V.p q + e • Z q)) fun q => V.aim (A.r · |>.Q) a y q - (θ • V.p q + e • Z q) :=
  isAimed_of (C := V.covers j ξ) (R := fun _ => V.R) (v := v) (u := u) (o := o) (Q := (A.r · |>.Q)) (Z := Z)
    (ϑ := fun q => (A.r q).Q - (V.window q).e) (h.inner ξ) h.pos h.small.2 h.ample h.flat h.unit (close_iff.2 (by simpa only [slight_iff] using close_iff.1 h.close))
    (slight_iff.2 (slight_iff.1 h.polytope)) θ0 e0 one le fixed
    (fun q => ⟨h.own q, In.of V.rest.1 (h.side q).congr, In.of (h.base q).1.1 (h.base q).2.1⟩) fun q =>
      ⟨In.of (p := V.p q) (A.r q).cQ (((V.edge q).add V.rest.1).add (cvx_zero_sub_of_dom (h.unit q))).congr, In.of (p := V.p q) V.rest.1 ((V.edge q).add (V.window q).e_nef).congr,
        In.of (p := V.p q) (h.base q).1.1 ((h.base q).2.2.add (V.cp q)).congr⟩

theorem aimed (m : y ∈ Set.Icc 0 (δ / 6)) : Fine.IsAimed E.T.𝒰 (V.covers j A.still) δ x v u (V.aim o a y) (V.aim (A.r · |>.Q) a y) := by
  obtain ⟨k, one, fixed⟩ := h.fixed
  have := h.twisted A.still (θ := 0) (e := 0) (y := y) le_rfl le_rfl one (by linarith only [h.le m, (h.inner A.still).pos]) fixed
  simp only [zero_smul, add_zero, sub_zero] at this; exact this

theorem eventually_ray_mem : ∀ᶠ q in E.T.𝒰, In δ (V.p q) (z q) ∧ In δ (v q) (z q) := h.little.mono fun q k => by
  have δ0 := (h.inner A.still).pos
  have key {p : Deg H} (cv : Cvx p) (l : Cvx ((2 : ℝ) • p - Z q)) : In δ p (z q) :=
    have l := (l.smul (x := δ / 16) (by positivity)).add (cv.smul (x := 7 / 8 * δ) (by positivity)); ⟨(k.1.add l).congr, (k.2.add l).congr⟩
  exact ⟨key (V.cp q) ((h.base q).2.2.add (V.cp q)).congr, key (cvx (h.ample q)) (h.base q).2.1⟩

theorem below (k : In δ (V.p q) D) : In δ (A.g q).p D := dom k (h.inner A.still).pos.le

end IsReady
end RayWindowData

end FormsAsCovers.Summit.Robustness.Covers
