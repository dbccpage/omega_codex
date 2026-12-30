import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.ModulusBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LevelLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.NormBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.PolytopeVolumeRatio

noncomputable section

namespace FormsAsCovers.Summit.Far.WingBlurStep

open RamanujanBound RamanujanBound.Axes Transport Filter Topology Set
open Long (HasModulus₂ Caps IsUnder)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open Fibres.Polytope (smallRankExponent)
open Fibres.Polytope.Broad (Root root_nonneg)
open Robustness Robustness.Hodge Robustness.InteriorAlongRays Polytopes

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {V V' V₀ Ω : Deg H} {Δ c c' : ℝ} {α β : Bool} {ρ : Root}

theorem convex_of {u v : P → ℝ} (h : IsConvex u) (e : v = u := by (try push_cast); module) : IsConvex v := e ▸ h

theorem convex_self (u : P → ℝ) : IsConvex (u - u) := (sub_self u).symm ▸ (convex P).Convex.zero_mem

theorem convex_smul {u : P → ℝ} {x : ℝ} (h : IsConvex u) (z : 0 ≤ x) : IsConvex (x • u) := Divisors.smul_mem z h

theorem convex_add {u v : P → ℝ} (h : IsConvex u) (k : IsConvex v) : IsConvex (u + v) := Divisors.add_mem h k

theorem eventually_above (am : IsAmple (X.self.all.rich H) V) (u : Deg H) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ IsConvex (L • V.1 - u.1) := by
  obtain ⟨⟨t, z, am : IsConvex (V.1 - t • H.1)⟩, x, -, l : IsConvex (x • H.1 - u.1)⟩ := And.intro am u.2
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (x / t)] with L one le
  exact ⟨one, convex_of (convex_add (convex_add (convex_smul am (zero_le_one.trans one)) (convex_smul H.2 (sub_nonneg.2 ((div_le_iff₀ z).1 le)))) l)⟩

theorem eventually_size (u : Deg H) : ∀ᶠ L : ℝ in atTop, u.1 ≤ L • majorant := by
  obtain ⟨x, a, -⟩ := u.2
  obtain ⟨⟨A, k⟩, B, l⟩ := And.intro (Divisors.exists_le a) (Divisors.exists_le H.2)
  filter_upwards [eventually_ge_atTop (A + |x| * B)] with L le p
  have := le_of_abs_le (k p)
  dsimp at this ⊢
  linarith [mul_le_mul_of_nonneg_right le (majorant_pos p).le, neg_abs_le (x * H.1 p), abs_mul x (H.1 p), mul_le_mul_of_nonneg_left (l p) (abs_nonneg x)]

theorem small_mono {D} {h g : Deg H} (s : AreSmall X.self D h) (l : IsConvex (g.1 - h.1)) : AreSmall X.self D g := fun z m => (s z m).imp_right (.imp fun _ => .imp_right (·.mono l))

variable [NeZero d]

variable (d H) in
structure Fixed where
  {I : Type}
  l : Filter I
  t : I → Test H
  N : I → ℝ
  top : Tendsto N l atTop
  (U B : Deg H)
  G : ℝ
  wide : smallRankExponent d + 1 ≤ G
  maj : majorant ≤ H.1 ∧ majorant ∈ Deg H
  ample (X : Summit.Model P d) : IsAmple (X.self.all.rich H) U ∧ 0 ≤ U.1
  models : Set (Summit.Model P d)
  base : IsConvex B.1 ∧ 0 ≤ B.1
  Good : ℝ → Deg H → (I → Set (P → ℝ)) → Prop

variable (S : Fixed d H)

include S in
theorem Fixed.big : X.IsBig H.1 := have maj := Summit.Near.isBig_majorant X; ⟨H.2, maj.2.trans S.maj.1, maj.3.trans_le (Summit.Free.vol_mono X maj.1 H.2 S.maj.1)⟩

structure Case (Δ : ℝ) where
  Z : Deg H
  more : IsConvex (Z.1 - S.B.1) ∧ S.B.1 ≤ Z.1
  D : S.I → Set (P → ℝ)
  small (i) : (D i).Finite ∧ ∀ X : Summit.Model P d, AreSmall X.self (D i) ((Δ * S.N i) • Z)
  edge : ∀ X ∈ S.models, ∀ W : Deg H, IsConvex W.1 → 0 ≤ W.1 → Transport.Deep X S.l S.t (fun i => insert W.1 (D i)) (fun i => Δ • (S.U + S.N i • Z) + S.G • W) Δ
  good : S.Good Δ Z D
  x : ℝ
  mem : x ∈ Ioc 0 1

structure Sides where
  (A R : Deg H)
  own : IsConvex A.1 ∧ 0 ≤ A.1
  rest : IsConvex R.1 ∧ 0 ≤ R.1
  covers : ∃ n ≥ (0 : ℝ), IsConvex (A.1 + R.1 + n • S.B.1 - majorant) ∧ majorant ≤ A.1 + R.1 + n • S.B.1

def Fixed.Near (n : S.I → ℝ) : Prop := ∃ L, ∀ᶠ i in S.l, S.N i ≤ n i ∧ n i ≤ L * S.N i

def Implies (p q : Root → ∀ ⦃Δ⦄, Case S Δ → ℝ → ℝ → Prop) (c : ℝ) : Prop :=
  ∀ᶠ Δ in 𝓝[>] 0, ∀ ρ, ∀ k ≥ 1, ∃ k' ≥ 1, ∀ e : Case S Δ, ∀ a ≥ 1, p ρ e k' a → q ρ e k (c * a)

variable {S} (T : Sides S) {n n' n₀ : S.I → ℝ}

theorem Implies.const {p q} (h : Implies S p q c) (ρ) : Implies S (fun _ => p ρ) (fun _ => q ρ) c := Eventually.mono h fun _ h _ => h ρ

theorem Implies.trans {p q r} (h : Implies S p q c) (k : Implies S q r c') (one : 1 ≤ c) : Implies S p r (c' * c) := (Eventually.and h k).mono fun _ ⟨h, k⟩ ρ x z =>
  let ⟨y, z, k⟩ := k ρ x z
  (h ρ y z).imp fun _ => .imp_right fun h e a l i => (mul_assoc c' c a).symm ▸ k e _ (one_le_mul_of_one_le_of_one_le one l) (h e a l i)

namespace Case

variable (e : Case S Δ)

abbrev scale (b : Bool) : ℝ := cond b 1 e.x

theorem scale_mem (b) : e.scale b ∈ Icc e.x 1 := by cases b <;> simp [e.mem.2]

theorem cvx : IsConvex e.Z.1 := convex_of (convex_add e.more.1 S.base.1)

theorem nonneg : 0 ≤ e.Z.1 := S.base.2.trans e.more.2

theorem areSmall (near : S.Near n) (cV : IsConvex V.1) {δ} (z : 0 < δ) (le : Δ ≤ δ) : ∀ᶠ i in S.l, 0 ≤ n i ∧ AreSmall X.self (e.D i) (δ • (V + n i • e.Z)) :=
  (near.choose_spec.and (S.top.eventually_ge_atTop 0)).mono fun i ⟨l, p⟩ => ⟨p.trans l.1, small_mono ((e.small i).2 X)
    (convex_of (convex_add (convex_smul cV z.le) (convex_smul e.cvx (sub_nonneg.2 (mul_le_mul le l.1 p z.le)))))⟩

end Case

abbrev Sides.degree (e : Case S Δ) (α β : Bool) (i : S.I) : P → ℝ := e.scale α • T.A.1 + (e.scale β • T.R.1 + (e.x * S.N i) • e.Z.1)

variable (X) in
def Sides.Holds (V : Deg H) (n : S.I → ℝ) (α β : Bool) (ρ : Root) ⦃Δ⦄ (e : Case S Δ) (k a : ℝ) : Prop := ∀ᶠ i in S.l, Bound X (S.t i) (e.D i) (V + n i • e.Z) (T.degree e α β i) ρ k a

variable (X) in
def Sides.HoldsOn (Q : Deg H → ∀ ⦃Y : X.Over⦄, Y.Cx H → ℝ → Prop) (V : Deg H) (n : S.I → ℝ) (α β : Bool) (ρ : Root) ⦃Δ⦄ (e : Case S Δ) (k a : ℝ) : Prop :=
  ∀ᶠ i in S.l, BoundOn X (S.t i) (e.D i) (V + n i • e.Z) (T.degree e α β i) ρ k a Q

theorem BoundOn.caps {t D u Q} {h v : Deg H} {k y a : ℝ} (b : BoundOn X t D h u ρ (k / y) a Q) (under : IsUnder X h v) (k1 : 1 ≤ k) (m : y ∈ Ioc 0 1) (z : 0 ≤ u) (le : y • u ≤ v.1) :
    Caps X t D h v (k * ρ.f ·) a (Q h) := fun _ _ _ fine firm => have := m.1
  b v under (le_trans (by rw [smul_smul, div_mul_cancel₀ _ m.1.ne']; exact le_smul_of_one_le_left z k1) (smul_le_smul_of_nonneg_left le (by positivity))) fine
    ⟨firm.1, firm.2, fun θ i => (firm.3 θ i).trans (by have := firm.1; have := root_nonneg ρ i.1.le; gcongr; exact le_div_self (by positivity) m.1 m.2)⟩

set_option maxHeartbeats 800000 in
theorem Sides.implies (am : IsAmple (X.self.all.rich H) V₀) (pos : 0 ≤ V₀.1) (near : S.Near n₀) (src : IsConvex (V.1 - V₀.1) ∧ n₀ ≤ᶠ[S.l] n)
    (tgt : IsConvex (V'.1 - V₀.1) ∧ n₀ ≤ᶠ[S.l] n') (o : Root → Root) (Q : Deg H → ∀ ⦃Y : X.Over⦄, Y.Cx H → ℝ → Prop)
    (key : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ᶠ Δ in 𝓝[>] 0, ∀ ρ, letI ρ := o ρ; ∀ k ≥ (1 : ℝ), ∃ k' ≥ (1 : ℝ), ∀ (e : Case S Δ) (v : S.I → Deg H), ∀ a ≥ 1,
      IsScale (fun _ => X.self) S.l v S.B.1 → (∀ᶠ i in S.l, IsUnder X (V₀ + n₀ i • e.Z) (v i) ∧ IsConvex (v i - (y * e.x) • (V₀ + n₀ i • e.Z)).1 ∧ (y * e.scale α) • T.A.1 ≤ (v i).1) →
      (∀ᶠ i in S.l, Caps X (S.t i) (e.D i) (V + n i • e.Z) (v i) (k' * ρ.f ·) a (Q (V + n i • e.Z))) → ∀ᶠ i in S.l, Caps X (S.t i) (e.D i) (V' + n' i • e.Z) (v i) (k * ρ.f ·) (c * a)) :
    Implies S (T.HoldsOn X Q V n α β <| o ·) (T.Holds X V' n' α β <| o ·) c := by
  obtain ⟨⟨K, K1, above⟩, ⟨M, size, M0⟩, ⟨L, near⟩, j, j0, -, covers⟩ :=
    And.intro (eventually_above am (T.A + T.R)).exists (And.intro ((eventually_size V₀).and (eventually_ge_atTop 0)).exists (And.intro near T.covers))
  obtain ⟨y, hy⟩ : ∃ y, y = (K + 1)⁻¹ := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : y ≤ 1 := hy ▸ inv_le_one_of_one_le₀ (by linarith)
  filter_upwards [key y ⟨y0, y1⟩] with Δ key ρ k k1
  obtain ⟨k₁, one, bound⟩ := exists_bound (H := H) d (o ρ) k1 (M := 1 + M + |L|) (by linarith [abs_nonneg L])
  obtain ⟨k₂, one, key⟩ := key ρ k₁ one
  refine ⟨k₂ / y, one.trans (le_div_self (by positivity) y0 y1), fun e a a1 holds => ?_⟩
  obtain ⟨⟨x0, x1⟩, ⟨α0, α1⟩, β0, β1⟩ := And.intro e.mem (And.intro (e.scale_mem α) (e.scale_mem β))
  let v (i) : Deg H := y • (e.scale α • T.A + e.scale β • T.R + e.x • (V₀ + n₀ i • e.Z))
  have more (i) : IsConvex (v i - (y * e.x) • (V₀ + n₀ i • e.Z)).1 := convex_of (convex_smul (convex_add (convex_smul T.own.1 (x0.le.trans α0))
    (convex_smul T.rest.1 (x0.le.trans β0))) y0.le) (by simp only [v]; push_cast; module)
  have good : ∀ᶠ i in S.l, IsUnder X (V₀ + n₀ i • e.Z) (v i) ∧ e.x • (majorant + (S.N i - j) • S.B.1) ≤ T.degree e α β i ∧ e.scale α • T.A.1 ≤ T.degree e α β i ∧
      y • T.degree e α β i ≤ (v i).1 ∧ (v i).1 ≤ (1 + M + |L|) • T.degree e α β i := by
    filter_upwards [near, S.top.eventually_ge_atTop j] with i ⟨lo, hi⟩ large
    have N0 := j0.trans large
    have cZ := convex_smul e.cvx (N0.trans lo)
    refine ⟨⟨add_sub_cancel ((y * e.x) • (V₀ + n₀ i • e.Z)) (v i) ▸ ((am.add cZ).smul (mul_pos y0 x0)).add (more i), convex_of (convex_smul (convex_add (convex_add (convex_add above
      (convex_add (convex_smul T.own.1 (sub_nonneg.2 α1)) (convex_smul T.rest.1 (sub_nonneg.2 β1)))) (convex_smul (u := V₀.1) am.nef (sub_nonneg.2 x1)))
      (convex_smul cZ (x := K + 1 - e.x) (by linarith))) y0.le) (by simp only [v, hy]; push_cast; match_scalars <;> field_simp <;> ring)⟩, ?_⟩
    simp only [Pi.le_def, ← forall_and]
    intro p
    obtain ⟨A0, R0, Z0, V0, B, c, s⟩ : 0 ≤ T.A.1 p ∧ 0 ≤ T.R.1 p ∧ 0 ≤ e.Z.1 p ∧ 0 ≤ V₀.1 p ∧ S.B.1 p ≤ e.Z.1 p ∧ majorant p ≤ T.A.1 p + T.R.1 p + j * S.B.1 p ∧
      V₀.1 p ≤ M * majorant p := ⟨T.own.2 p, T.rest.2 p, e.nonneg p, pos p, e.more.2 p, covers p, size p⟩
    have := x0.trans_le α0; have := x0.trans_le β0; have := N0.trans lo
    have eq : T.degree e α β i p = e.scale α * T.A.1 p + (e.scale β * T.R.1 p + e.x * S.N i * e.Z.1 p) := rfl
    have low : e.x * (majorant p + (S.N i - j) * S.B.1 p) ≤ T.degree e α β i p := by grw [eq, c, ← α0, ← β0, ← B]; linarith only
    refine ⟨low, eq ▸ le_add_of_nonneg_right (by positivity), show y * T.degree e α β i p ≤ y * (_ * _ + _ * _ + e.x * (V₀.1 p + n₀ i * e.Z.1 p)) by grw [eq, ← V0, ← lo]; linarith only,
      show y * (e.scale α * T.A.1 p + e.scale β * T.R.1 p + e.x * (V₀.1 p + n₀ i * e.Z.1 p)) ≤ (1 + M + |L|) * T.degree e α β i p from ?_⟩
    have B0 : 0 ≤ S.B.1 p := S.base.2 p
    have := sub_nonneg.2 large
    grw [y1, s, hi, le_abs_self L]
    linarith only [eq, congrArg (|L| * ·) eq, mul_le_mul_of_nonneg_left low M0,
      show 0 ≤ M * (e.x * ((S.N i - j) * S.B.1 p)) + |L| * (e.scale α * T.A.1 p + e.scale β * T.R.1 p) + e.x * S.N i * e.Z.1 p by positivity]
  have under {V : Deg H} {n : ℝ} {i} (u : IsUnder X (V₀ + n₀ i • e.Z) (v i)) (c : IsConvex (V.1 - V₀.1)) (l : n₀ i ≤ n) : IsUnder X (V + n • e.Z) (v i) :=
    u.more (convex_of (convex_add c (convex_smul e.cvx (sub_nonneg.2 l))))
  refine ((key e v a a1 ⟨good.mono fun _ h => h.1.1, _, (Summit.Near.isBig_majorant X).smul (mul_pos y0 x0), fun m => ?_⟩
    (good.mono fun i h => ⟨h.1, more i, (mul_smul ..).trans_le ((smul_le_smul_of_nonneg_left h.2.2.1 y0.le).trans h.2.2.2.1)⟩)
    ((good.and (holds.and src.2)).mono fun i ⟨h, b, l⟩ => b.caps (under h.1 src.1 l) one ⟨y0, y1⟩ ((smul_nonneg (x0.le.trans α0) T.own.2).trans h.2.2.1) h.2.2.2.1)).and
      (good.and tgt.2)).mono fun i ⟨caps, h, l⟩ => bound caps (under h.1 tgt.1 l) h.2.2.2.2
  filter_upwards [good, S.top.eventually_ge_atTop (m / (y * e.x) + j)] with i h l
  refine le_trans ?_ ((smul_le_smul_of_nonneg_left h.2.1 y0.le).trans h.2.2.2.1)
  rw [smul_smul, smul_add, smul_smul]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_right ((div_le_iff₀' (mul_pos y0 x0)).1 (le_sub_iff_add_le.2 l)) S.base.2)

theorem Sides.more (am : IsAmple (X.self.all.rich H) V) (pos : 0 ≤ V.1) (near : S.Near n) (c : IsConvex (V'.1 - V.1)) (le : n ≤ᶠ[S.l] n') :
    Implies S (T.Holds X V n α β) (T.Holds X V' n' α β) (cost d 1) :=
  T.implies am pos near ⟨convex_self _, .rfl⟩ ⟨c, le⟩ id (fun _ _ _ _ => True) fun _ _ => .of_forall fun _ _ k one => ⟨k, one, fun e _ _ _ _ u h => (u.and (h.and le)).mono fun _ ⟨u, h, l⟩ =>
    h.more (u.1.top (Y := X.self)).nef (convex_of (convex_add c (convex_smul e.cvx (sub_nonneg.2 l))))⟩

theorem eventually_edge (mem : X ∈ S.models) (am : IsAmple (X.self.all.rich H) V) (near : S.Near n) (cΩ : IsConvex Ω.1) {ε : ℝ} (z : 0 < ε) : ∀ᶠ Δ in 𝓝[>] 0, ∀ (e : Case S Δ) (W : Deg H),
    IsConvex W.1 → 0 ≤ W.1 → Transport.Deep X S.l S.t (fun i => insert W.1 (e.D i)) (fun i => V + n i • e.Z + Ω + S.G • W) ε := by
  obtain ⟨L, one, above⟩ := (eventually_above am S.U).exists
  have L0 := one_pos.trans_le one; have c1 := cost_twist_constant_pos d 1
  filter_upwards [Ioc_mem_nhdsGT (inv_pos.2 L0), Ioc_mem_nhdsGT (div_pos z c1)] with Δ ⟨p, l⟩ ⟨_, small⟩ e W cW W0
  refine one_smul ℝ S.t ▸ Robustness.Fine.deep_more (e.edge X mem W cW W0) ((near.choose_spec.and (S.top.eventually_ge_atTop 0)).mono fun i ⟨k, N0⟩ => ⟨?_, ?_⟩) p.le one_pos
    (by rwa [one_mul, ← le_div_iff₀' c1])
  · exact convex_add (convex_smul (convex_add (S.ample X).1.nef (convex_smul e.cvx N0)) p.le) (convex_smul cW (S.wide.trans' (by positivity)))
  exact convex_of (convex_add (convex_add (convex_add (convex_smul above (inv_pos.2 L0).le) (convex_smul (u := S.U.1) (S.ample X).1.nef (sub_nonneg.2 l))) cΩ)
    (convex_smul e.cvx (sub_nonneg.2 ((mul_le_of_le_one_left N0 (l.trans (inv_le_one_of_one_le₀ one))).trans k.1)))) (by push_cast; match_scalars <;> field_simp <;> ring)

variable (X)

theorem exists_shorter {K : ℝ} (K1 : 1 ≤ K) : ∃ c ≥ 1, ∀ {H} {S : Fixed d H} (T : Sides S) {V : Deg H} {n α β}, IsAmple (X.self.all.rich H) V → 0 ≤ V.1 → S.Near n →
    Implies S (T.Holds X (K • V) (K * n ·) α β) (T.Holds X V n α β) c := by
  have K0 := zero_le_one.trans K1; have r0 : 0 ≤ reach d * K := by positivity
  obtain ⟨C, C0, key⟩ := exists_caps_le X r0 le_rfl
  have c1 := cost_twist_constant_pos d 1
  refine ⟨max (C * (cost d 1 + cost d ((smallRankExponent d + 1) * (reach d * K) + 1 + K) * cost d 1)) 1, le_sup_right, fun {H S} T V n α β am pos near => ?_⟩
  have n0 := (near.choose_spec.and (S.top.eventually_ge_atTop 0)).mono fun _ h => h.2.trans h.1.1
  refine T.implies am pos near ⟨convex_of (convex_smul (u := V.1) am.nef (sub_nonneg.2 K1)), n0.mono fun _ z => le_mul_of_one_le_left z K1⟩ ⟨convex_self _, .rfl⟩ id (fun _ _ _ _ => True) fun y m => ?_
  have f0 := inv_pos.2 (one_pos.trans_le (Hecke.one_le_supportFrameCostConst d))
  filter_upwards [Ioc_mem_nhdsGT f0] with Δ small ρ k k1
  obtain ⟨θ, θ0, key⟩ := key ρ K K0 k k1
  obtain ⟨η, η0, k', one, key⟩ := key _ r0
  refine ⟨k', one, fun e v a a1 _ u h => ?_⟩
  filter_upwards [u, h, e.areSmall (X := X) near am.nef f0 small.2] with i ⟨u, _, l⟩ h ⟨z, small⟩
  have q0 : 0 ≤ (V + n i • e.Z).1 := add_nonneg pos (smul_nonneg z e.nonneg)
  rw [show K • V + (K * n i) • e.Z = K • (V + n i • e.Z) by module] at h
  generalize V + n i • e.Z = q at *
  have nef : IsConvex q.1 := (u.top (Y := X.self)).nef
  have v0 := (smul_nonneg (mul_pos m.1 (e.mem.1.trans_le (e.scale_mem α).1)).le T.own.2).trans l
  have w0 : 0 ≤ ((reach d * K) • q).1 := smul_nonneg r0 q0
  refine (key (Ω := K • q) (w := (reach d * K) • q) (w' := (reach d * K) • q) (a := cost d 1 * a) (Δ := cost d 1 * a) S.big u (convex_smul nef K0) (smul_nonneg K0 q0)
    (.refl (convex_smul nef K0)) (e.small i).1 small (convex_smul nef r0) (sup_eq_left.2 w0).symm (.refl (convex_smul nef r0)) (.refl (convex_smul nef r0))
    (.of_nonneg (by simpa [mul_smul] using smul_nonneg θ0.le v0)) (.of_nonneg ?_) (by positivity) (by positivity) (h.more (convex_smul nef K0) (convex_of nef))
    ((h.more (convex_smul nef K0) (convex_of (convex_smul nef (x := 1 + (smallRankExponent d + 1) * (reach d * K)) (by positivity)))).mono (subset_insert ..) le_rfl)).mono le_rfl
      (by grw [← le_max_left]; linarith only)
  rw [posPart_eq_zero.2 (sub_nonpos.2 (smul_le_smul_of_nonneg_left w0 (by positivity))), sub_zero]; exact smul_nonneg η0.le v0

theorem exists_omit {K G : ℝ} (K0 : 0 ≤ K) (wide : smallRankExponent d + 1 ≤ G) : ∃ c ≥ 1, ∀ {H} {S : Fixed d H} (T : Sides S) {V Ω : Deg H} {n α β}, S.G = G → X ∈ S.models →
    IsAmple (X.self.all.rich H) V → 0 ≤ V.1 → S.Near n → (∃ j ≥ (0 : ℝ), IsConvex (V.1 + j • S.B.1 - majorant)) → IsConvex Ω.1 → 0 ≤ Ω.1 →
      X.AtMost S.B.1 Ω.1 (K • majorant) → Implies S (T.Holds X (V + Ω) n α β) (T.Holds X V n α β) c := by
  have r0 : 0 ≤ reach d * K := by positivity
  have G0 : 0 ≤ G := wide.trans' (by positivity)
  obtain ⟨C, C0, key⟩ := exists_caps_le X r0 wide
  refine ⟨2 * C + 1, by linarith, fun {H S} T V Ω n α β eq mem am pos near ⟨j, j0, large⟩ cΩ Ω0 most => ?_⟩
  subst eq
  let w : Deg H := (reach d * K) • ⟨_, S.maj.2⟩
  have cw : IsConvex w.1 := convex_smul Divisors.majorant_mem r0
  have w0 : 0 ≤ w.1 := smul_nonneg r0 (majorant_pos · |>.le)
  obtain ⟨L, ⟨L1, one⟩, -, two⟩ := ((eventually_above am Ω).and (eventually_above am (Ω + S.G • w))).exists
  have L0 := zero_le_one.trans L1
  have ε0 := inv_pos.2 (cost_twist_constant_pos d (S.G * (reach d * K) + 1 + L))
  have f0 := inv_pos.2 (one_pos.trans_le (Hecke.one_le_supportFrameCostConst d))
  refine T.implies am pos near ⟨convex_of cΩ, .rfl⟩ ⟨convex_self _, .rfl⟩ id (fun _ _ _ _ => True) fun y m => ?_
  filter_upwards [Ioc_mem_nhdsGT f0, eventually_edge mem am near cΩ (half_pos ε0)] with Δ small edge ρ k k1
  obtain ⟨θ, θ0, key⟩ := key ρ L L0 k k1
  obtain ⟨η, η0, k', k1, key⟩ := key _ r0
  refine ⟨k', k1, fun e v a a1 scale u h => ?_⟩
  have x0 : 0 < y * e.x / (1 + L) := by have := m.1; have := e.mem.1; positivity
  have tiny := e.areSmall (X := X) near am.nef f0 small.2
  filter_upwards [u, h, tiny, near.choose_spec, S.top.eventually_ge_atTop j, scale.effective (most.smul (reach d).cast_nonneg) θ0,
    scale.effective (Summit.Model.AtMost.of_le (X := X) S.base.2 (smul_le_smul_of_nonneg_left w0 G0)) η0,
    caps_of_deep ρ (v := v) (edge e w cw w0) (half_pos ε0).le (half_lt_self ε0)
      ⟨x0, div_le_one_of_le₀ (((mul_le_of_le_one_left e.mem.1.le m.2).trans e.mem.2).trans (by linarith)) (by positivity)⟩ k1 ((u.and tiny).mono fun i ⟨u, z, _⟩ =>
        ⟨u.1.more (convex_of (convex_add cΩ (convex_smul cw G0))), convex_of (convex_add u.2.1 (convex_smul (convex_add two (convex_smul e.cvx (mul_nonneg L0 z))) x0.le))
          (by push_cast; match_scalars <;> field_simp <;> ring)⟩)] with i u h ⟨z, small⟩ near late eff poles edge
  rw [add_right_comm] at h
  have dom : Dom (X.self.all.rich H) ((reach d * K) • (V + n i • e.Z)) w := .of_nef cw (convex_of (convex_smul (convex_add (convex_add large (convex_smul e.more.1 j0))
    (convex_smul e.cvx (sub_nonneg.2 (late.trans near.1)))) r0) (show ((reach d * K) • (V + n i • e.Z) - w).1 = _ by simp only [w]; push_cast; module))
  exact (key S.big u.1 cΩ Ω0 (.of_nef cΩ (convex_of (v := (L • (V + n i • e.Z) - Ω).1) (convex_add one (convex_smul e.cvx (mul_nonneg L0 z))))) (e.small i).1 small cw
    (sup_eq_left.2 w0).symm dom dom (by rwa [smul_smul] at eff) poles (by positivity) ε0.le h edge).mono le_rfl (by rw [mul_inv_cancel₀ (cost_twist_constant_pos ..).ne']; nlinarith only [a1, C0])

theorem exists_even {G : ℝ} (G0 : 0 < G) : ∃ c ≥ 1, ∀ δ > 0, ∃ l ∈ Ioc 0 δ, ∀ {H} {S : Fixed d H} (T : Sides S) {V : Deg H} {n α β}, S.G = G → X ∈ S.models →
    IsAmple (X.self.all.rich H) (V - T.R) → 0 ≤ V.1 → S.Near n → Implies S (T.HoldsOn X (IsEven (l • T.R.1) δ) V n α β) (T.Holds X V n α β) c := by
  obtain ⟨p⟩ := Long.price_nonempty_reductionData (d := d)
  refine ⟨2 * p.c * p.w, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two p.one_le) p.one_le_w, fun δ δ0 => ?_⟩
  obtain ⟨η, ⟨η0, l₁⟩, ⟨-, l₂⟩, -, l₃⟩ := (Eventually.and (Ioc_mem_nhdsGT δ0) (.and (Ioc_mem_nhdsGT p.pos) (Ioc_mem_nhdsGT (one_div_pos.2 G0)))).exists
  obtain ⟨K, K0, many⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (p.e / δ))).exists
  have c1 := cost_twist_constant_pos d 1
  refine ⟨η / K, ⟨by positivity, (div_le_self η0.le (mod_cast K0)).trans l₁⟩, fun {H S} T V n α β eq mem rest pos near => ?_⟩
  subst eq
  have am : IsAmple (X.self.all.rich H) V := sub_add_cancel V T.R ▸ rest.add T.rest.1
  refine T.implies am pos near ⟨convex_self _, .rfl⟩ ⟨convex_self _, .rfl⟩ id _ fun y m => ?_
  filter_upwards [Ioc_mem_nhdsGT p.pos, eventually_edge (Ω := (1 - S.G * η) • T.R) mem rest near (convex_smul T.rest.1 (sub_nonneg.2 ((le_div_iff₀' G0).1 l₃))) one_half_pos]
    with Δ small edge ρ k k1
  have one : 1 ≤ 2 * k + 4 * (1 + cost d 1) := by linarith
  refine ⟨_, one, fun e v a a1 _ u h => ?_⟩
  specialize edge e (η • T.R) (convex_smul T.rest.1 η0.le) (smul_nonneg η0.le T.rest.2)
  simp only [show ∀ i, V - T.R + n i • e.Z + (1 - S.G * η) • T.R + S.G • η • T.R = V + n i • e.Z from fun _ => by module] at edge
  filter_upwards [u, h, e.areSmall (X := X) near am.nef p.pos small.2, caps_of_deep ρ (v := v) edge one_half_pos.le (one_half_lt_one.trans_le a1)
    ⟨mul_pos m.1 e.mem.1, (mul_le_of_le_one_left e.mem.1.le m.2).trans e.mem.2⟩ one (u.mono fun _ => .imp_right And.left)] with i ⟨u, _⟩ h ⟨z, small⟩ edge
  have same : K • (η / K) • T.R = η • T.R := by match_scalars; field_simp
  have le (θ) (i : θ ∈ Ioc (0 : ℝ) 1) : Long.next d (k * ρ.f ·) θ ≤ (2 * k + 4 * (1 + cost d 1)) * ρ.f θ := by
    have := root_nonneg ρ (mul_pos two_pos i.1).le
    grw [Long.next, abs_of_nonneg (by positivity), ρ.mul i.1.le one_le_two]
    linarith only [mul_le_mul_of_nonneg_left (ρ.le i.1.le i.2) (by positivity : 0 ≤ 4 * (1 + cost d 1))]
  have top := u.top (Y := X.self)
  refine Long.Caps.even (G := (η / K) • T.R) top p S.big small u (by positivity) K0 (smul_nonneg (by positivity) T.rest.2)
    (same ▸ ((Dom.of_nef (A := X.self.all.rich H) T.rest.1 (sub_add_eq_add_sub V T.R _ ▸ (rest.add (convex_smul e.cvx z)).nef)).smul η0.le).of_le top.nef l₂)
    (same ▸ fun _ _ _ fine firm => edge fine (firm.mono le)) fun Y E m fine firm even => h fine (firm.mono le) fun g e => ?_
  obtain rfl : g = (η / K) • T.R := Subtype.ext e
  have := firm.1
  exact le_of_mul_le_mul_left (even.trans (by grw [(div_le_iff₀ δ0).1 many, mul_assoc])) (Nat.cast_pos.2 K0)

variable {X} {P₀ : Type} {r d₀ : ℕ} [Grand.HasField r] [NeZero r] [Graph.Meets d₀ P₀] {X₀ : Summit.Model P₀ (d₀ + 1)} {χ : P₀ → Grand.Chain r} {pr : P → P₀}

set_option maxHeartbeats 800000 in
theorem exists_polytope (h : IsShtukas X₀ χ) (Θ : Thetas r) (f : X₀.Hom X (· ∘ pr)) {M G : ℝ} (M0 : 0 < M) (low : Low χ M majorant) (big : X₀.IsBig majorant)
    (wide : smallRankExponent d + 1 ≤ G) : ∃ c ≥ 1, ∀ᶠ j in atTop, ∀ {H} {S : Fixed d H} (T : Sides S) {V : Deg H} {n β}, S.G = G → X ∈ S.models → T.A.1 = majorant ∘ pr →
    X.Negligible S.B.1 (legs χ ∘ pr) → (∀ k, Θ.div χ j k ∘ pr ⊔ 0 ∈ Deg H) → IsAmple (X.self.all.rich H) V → 0 ≤ V.1 → S.Near n → IsConvex (V.1 - Θ.Q χ j ∘ pr) →
      Implies S (fun _ => T.Holds X (V + T.A) n true β root) (fun _ => T.Holds X V n true β root) c := by
  obtain ⟨C, C0, x, x0, C', key⟩ := Fine.exists_hodge h Θ f M0 one_pos wide
  refine ⟨2 * C + 1, by linarith, (key.and (h.div_nonneg Θ)).mono fun j ⟨key, poles⟩ H S T V n β eq mem own base deg am pos near large => ?_⟩
  subst eq
  let W (k) : Deg H := x • ⟨_, deg (k + 1)⟩
  have val (k) : x • ((Θ.div χ j (k + 1) + (Θ.Q χ j - Θ.Q χ j)) ∘ pr) ⊔ 0 = (W k).1 := funext fun _ => by simp [W, mul_max_of_nonneg _ _ x0.le]
  choose K K1 above using fun k => (eventually_above am (W k)).exists
  obtain ⟨L, L1, round⟩ := (eventually_above am T.A).exists
  have L0 := one_pos.trans_le L1
  have ε0 : 0 < (|C' L⁻¹| + 1)⁻¹ := by positivity
  have f0 := inv_pos.2 (one_pos.trans_le (Hecke.one_le_supportFrameCostConst d))
  refine T.implies am pos near ⟨convex_of T.own.1, .rfl⟩ ⟨convex_self _, .rfl⟩ (fun _ => root) (fun _ _ _ _ => True) fun y m => ?_
  filter_upwards [Ioc_mem_nhdsGT f0, eventually_edge mem am near T.own.1 (half_pos ε0)] with Δ small edge ρ k k1
  obtain ⟨k', k1, key⟩ := key (Q' := Θ.Q χ j) (Θ.isHull h.units j).convex (fun k _ => by simpa using (poles k).smul one_half_pos.le) Divisors.majorant_mem (majorant_pos · |>.le) low (big.smul m.1)
    _ (inv_pos.2 L0) (fun k => ⟨K k, zero_le_one.trans (K1 k)⟩) k k1
  refine ⟨k', k1, fun e v a a1 scale u caps => ?_⟩
  have tiny := e.areSmall (X := X) near am.nef f0 small.2
  refine (key (H := fun _ => H) (q := fun i => V + n i • e.Z) (Ω := fun _ => T.A) (t := S.t) (D := e.D) (a := a) scale S.base.2 base
    ⟨mul_pos m.1 e.mem.1, (mul_le_of_le_one_left e.mem.1.le m.2).trans e.mem.2⟩ (fun k => tiny.mono fun i z => ?_)
    (tiny.mono fun i z => ⟨S.big, own, convex_of (convex_add (convex_smul round (inv_pos.2 L0).le) (convex_smul e.cvx z.1))
      (by rw [← own]; push_cast; match_scalars <;> field_simp), convex_of (convex_add large (convex_smul e.cvx z.1)), (e.small i).1, z.2⟩)
    (u.mono fun i u => ⟨u.1, u.2.1, by simpa only [Case.scale, Bool.cond_true, mul_one, own] using! u.2.2⟩) (by positivity) ⟨(half_pos ε0).le, half_lt_self ε0⟩
    (fun k V' same ω lim ε z => ?_) (caps.mono fun i h => by rwa [add_right_comm] at h)).mono fun i h => h.mono le_rfl ?_
  · rw [val]; exact convex_of (convex_add (above k) (convex_smul e.cvx (mul_nonneg (zero_le_one.trans (K1 k)) z.1))) (show K k • (V + n i • e.Z).1 - _ = _ by push_cast; module)
  · obtain ⟨J, _, b, θ, p, q, all⟩ := edge e (W k) (convex_smul (Divisors.sup_mem (f.isPull.convex (Θ.div_eq χ j (k + 1) ▸ (Θ.isHull h.units j).convex.add
      (.of_unit (h.units.unit _)))) Grand.Limit.IsConvex.zero) x0.le) (smul_nonneg x0.le le_sup_right) lim ε z
    exact ⟨J, _, b, θ, p, q, (all.and same).mono fun i ⟨h, e⟩ => by simpa only [Pi.add_apply, Pi.smul_apply, Subtype.ext (e.trans (val k))] using h⟩
  have : C' L⁻¹ * (|C' L⁻¹| + 1)⁻¹ ≤ 1 := mul_inv_le_one_of_le₀ (by linarith [le_abs_self (C' L⁻¹)]) (by positivity)
  nlinarith only [a1, C0, this]

end FormsAsCovers.Summit.Far.WingBlurStep
