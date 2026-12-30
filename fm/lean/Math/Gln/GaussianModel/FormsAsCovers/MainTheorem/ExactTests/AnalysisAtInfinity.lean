import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ConcaveStrips
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.Tubes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.LeafForms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.BaseDivisors
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.TubePullback
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Retraction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.HessianBound
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.Main

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology NumberField FormsAsCovers.Infinity FormsAsCovers.Near.Copy FormsAsCovers.Tests.Space
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (IsDivisor IsGauss IsChains Pair)
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Infinity.True (IsFamily IsSmoothCusp IsAllowed AreBandCutoffProfiles pull wider Sound)
open FormsAsCovers.Infinity.True.Base (IsStrict)
open FormsAsCovers.Tests.Cusp (weight)
open Polar (large)
open scoped ContDiff Classical
variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P Q : Type} [Divisors P] [Divisors Q] {pr : P → Pair n} {ε : ℝ} {V : P → ℝ}

abbrev Up (P : Type) := Inert (P × ℝ)

def down (x : Up P) : P := x.out.1

def coord (x : Up P) : ℝ := x.out.2

def origin (p : P) : Up P := .of (p, 0)

theorem pulls_down : Pulls (down (P := P)) := Pulls.fst.comp .out

theorem pulls_origin : Pulls (origin (P := P)) := Pulls.of.comp (Pulls.id.line (zero_mem _))

theorem unit_coord : coord ∈ units (Up P) := ⟨_, True.unit_snd, rfl⟩

theorem family_up (h : IsFamily pr) : IsFamily (pr ∘ down) :=
  have up {k : ℕ} [HasField k] {c : P × ℝ → Grand.Chain k} (h : IsChains c) : IsChains (c ∘ Inert.out) :=
    ⟨fun _ => h.1 _, fun f => ⟨_, h.2 f, rfl⟩, h.3.imp fun _ => .imp fun _ l f x => l f x.out⟩
  ⟨up h.line.1, up h.line.2, h.3.imp fun _ => .imp_right fun l _ => l _⟩

theorem point_div {υ : P → ℝ} (d : V ∈ (whole P).Div) (u : υ ∈ units P) : point V υ ∈ (whole P).Div :=
  sup_div (inf_div (mem_div (IsConvex.of_unit u)) d) (zero_mem _)

theorem point_le {υ W : P → ℝ} (le : V ≤ W) : point V υ ≤ W ⊔ 0 := sup_le_sup_right (inf_le_right.trans le) _

theorem div_of_concave (c : IsConvex (-V)) : V ∈ (whole P).Div := neg_mem_iff.1 (mem_div (Y := whole P) c)

variable [NeZero n]

variable (N pr ε) in
structure TubeFamily where
  (j d₀ d : ℕ)
  (δ M : ℝ)
  {i : 𝓞 (Fld n)}
  {K : Patch.Complexify n (frank n)}
  {t l : Fin (frank n) → Fin n → ℤ}
  W : P → ℝ
  tubes : Tubes j N d₀ pr W (W ⊔ 0) ε δ t l
  u : Thom.Slot (frank n) → (whole (Many n P j)).Div
  ne₀ : d₀ ≠ 0
  ne : d ≠ 0
  pos : 0 < δ
  nonneg : 0 ≤ M
  bases : IsBases i K t l
  real : True.Tubes.IsTrue K tubes u
  concave : IsConvex (-W)
  quarter : IsQuarter pr N d₀ M W
  timed : HasExactFiniteSlotValues K tubes u
  base : W.FactorsThrough fun p => (pr p).det

namespace TubeFamily
variable (A : TubeFamily N pr ε) (f : Parts n A.δ)

def patches : Near.Arch.Patches P := (A.tubes.copies f isWhole 0).patches (True.Tubes.polyOf A.u)

structure Splits [NeZero N] (F : Tests.Global.Lattices n N → ℝ) : Prop where
  support (i y) : f.w i y ≠ 0 → n * dist y Tests.Flat.std ≤ min A.δ ε
  sum : True.AddsUp N f F

structure IsBand (o : ℕ) (ψ : ℝ → ℝ) (V : P → ℝ) : Prop where
  strict : IsStrict (fun p => (pr p).det) ψ N A.d (A.M + 4) ((2 : ℝ) • V)
  own : IsOwn o (fun p => (pr p).det) 0 (-V)
  le : (2 : ℝ) • V ≤ A.W
  deep (p) : 2 * V p + 16 * (pr p).chain.zp A.d₀ ≤ A.W p
  legs (p) : 0 < V p → ((pr p).chain.z = 0 ↔ (pr p).chain.mirror.z = 0)

variable {A} in
theorem IsBand.base {o ψ V} (h : A.IsBand o ψ V) : IsBase o (fun p => (pr p).det) 0 (-V) := h.own.1

variable {A} {o : ℕ} {ψ : ℝ → ℝ} (h : A.IsBand o ψ V)
include h

theorem IsBand.concave : IsConvex (-V) := (h.strict.concave.div_const zero_le_two).congr fun _ => by dsimp; ring

theorem IsBand.point_le : point (V ∘ down) coord ≤ A.W ∘ down ⊔ 0 := fun x => by
  have : 2 * V (down x) ≤ _ := h.le _
  dsimp [point]; clear * - this; grind

def IsBand.tubes := pulls_down.tubes A.tubes (point_div (pulls_down.div (div_of_concave h.concave)) unit_coord) le_sup_right h.point_le rfl

def IsBand.patches : Near.Arch.Patches (Up P) := (h.tubes.copies f isWhole 0).patches (True.Tubes.polyOf fun s => ⟨_, pulls_down.many.div (A.u s).2⟩)

def IsBand.HasAnalysisAtInfinity (full : Prop) (τ : Up P → ℝ) (Z : (whole (Up P)).Convex) : Prop := ∀ C K, ∀ᶠ H in large (Up P), ∀ F : Setup (whole (Up P)),
  F.z = (fun x => (pr (down x)).chain.z) → F.H = H → F.C = C → ∃ (q m : ℕ) (V' : _), frank n = m + 2 ∧ ((2 : ℝ) • V ∘ down + F.z ≤ V' ∧ (2 : ℝ) • V ∘ down + (2 : ℝ) • F.z ≤ V') ∧
    (whole _).Dominates Z.1 (point (V ∘ down) coord * (point (V ∘ down) coord / (A.W ∘ down ⊔ 0))) ∧
    Sound q (wider F) Z τ V' (A.W ∘ down) (point (V ∘ down) coord) (h.patches f) K ∧
    (∃ (g : (wider F).coords) (R : _), F.z * g.1 = point (V ∘ down) coord ⊓ (4 : ℝ) • F.z ∧ True.OnBase Z g R) ∧
    ∃ leaf : Leaf (wider F) Z τ V' (A.W ∘ down) (h.patches f) N m (origin ∘ down) (True.Single.HasDet (pr ∘ down) A.K 1) full,
      (∀ R : True.Tubes.Planar A.K (pr ∘ down), HEq leaf.L R.labels) ∧ ∃ Z₀ : (whole (Up P)).Convex, (IsOwn o (fun x => (pr (down x)).det) coord Z₀.1 ∧ Theta.IsTied (pr ∘ down) coord Z₀.1) ∧
        IsPureBase (fun p => (pr p).chain.z) V (Z₀.1 ∘ Inert.of) ∧ Theta.IsCurvedDivisor F.z coord Z₀.1 ∧ IsConvex (F.H - Z₀.1) ∧ ∀ c, True.IsNarrow (leaf.A c) Z₀.1

end TubeFamily

variable [IsGauss (Fld n)]

theorem strict_zero {c : Q → Grand.Chain (Graph.base n)} {ψ d M W q} (s : IsStrict c ψ N d M W) (two : fdeg n = 2) (fixed : (c q).IsFixed) (z : ∀ f, (c q).G f = 0) : W q = 0 := by
  have fin : Graph.IsFinite (c q) := by simp [Graph.IsFinite, Grand.Chain.z, Grand.Chain.anomaly, Grand.Chain.mirror_G, z]
  have pos σ := Graph.GraphBandOrders.profile_pos (d := Graph.base n) two.le (σ - 0)
  have sum := Graph.hasSum_thetaUnit fixed fin 0
  rw [show (c q).val _ = 0 from z _, hasSum_zero_iff_of_nonneg fun σ => mul_nonneg (Graph.graph_nonneg ..) (pos σ).le] at sum
  have zero σ : Graph.graph (c q) σ = 0 := (mul_eq_zero.1 (congrFun sum σ)).resolve_right (pos σ).ne'
  simpa [zero, Grand.Chain.zp, Grand.Chain.anomaly, fin.1, z] using (s.hasSum fin).tsum_eq

theorem exists_descent {S φ} {c : Q → _} {o ψ d M W} (h : IsFamily pr) (two : fdeg n = 2) (lies : True.LiesOver (pr ∘ down) S φ c) (eq : ∀ x, c (φ x) = (pr (down x)).det)
    (base : IsOwn o (fun x => (pr (down x)).det) coord (pull S φ (-W))) (s : IsStrict c ψ N d M W) :
    ∃ V : P → ℝ, pull S φ W = V ∘ down ∧ IsStrict (fun p => (pr p).det) ψ N d M V ∧ IsOwn o (fun p => (pr p).det) 0 (-V) := by
  have e x : pull S φ W x = W (φ (origin (down x))) := .trans (b := W (φ x)) (Set.indicator_apply_eq_self.2 fun m =>
    strict_zero (q := φ x) s two (lies.chains.fixed _) (by rw [eq]; exact lies.zero x m)) (s.base ((eq x).trans (eq (origin (down x))).symm))
  have b : IsOwn o (fun p => (pr p).det) 0 (-fun p => W (φ (origin p))) := by
    have := base.pull pulls_origin
    rw [show pull S φ (-W) = -pull S φ W from Set.indicator_neg' S (W ∘ φ), funext e] at this
    exact this
  exact ⟨fun p => W (φ (origin p)), funext e, ⟨b.basic.convex h.dets (zero_mem _), fun p q e => s.base (by rwa [eq, eq]), s.order.imp fun _ => .imp_right fun k p => by have := k (φ (origin p)); rwa [eq] at this⟩, b⟩

omit [Divisors P] [Divisors Q] in
theorem pull_point {S : Set P} {φ : P → Q} {V υ} (c : ℝ) : pull S φ (point (c • V) υ) = point (c • pull S φ V) (υ ∘ φ) := by
  ext p; by_cases m : p ∈ S <;> simp [pull, point, m]

theorem isStrict_deeper {k : ℕ} [Grand.HasField k] [IsPrincipalIdealRing (𝓞 (Fld k))] [NeZero k] {c : Q → Grand.Chain k} {ψ d M W} (U : Tests.Flat.IsUnits c) (ne : d ≠ 0) (s : IsStrict c ψ N d M W) :
    IsStrict c ψ N (d ^ 65) M fun q => W q - ((c q).z + 16 * (c q).zp d) := by
  have pow q (j : ℕ) : (c q).zp (d ^ (j + 1)) = (j + 1) * (c q).zp d := by
    by_cases z : (c q).z = 0
    · induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, FormsAsCovers.Tube.zParameter_mul z (by positivity), ih]; push_cast; ring
    simp [fun a => (mul_eq_zero.1 ((c q).z_mul_fibreWeight a)).resolve_left z]
  obtain ⟨A, pA, order⟩ := s.order
  refine ⟨(s.concave.add (IsConvex.add (Near.Copy.convex_z U) ((U.isConvex_zp₂ d).const_mul (show (0 : ℝ) ≤ 16 by simp)))).congr fun _ => by dsimp; ring,
    fun _ _ e => by simp only [e, s.base e], A + 4, by positivity, fun q => ⟨fun f => ?_, fun f => ?_⟩⟩ <;> rw [pow q 64]
  · convert (order q).1 f using 1; rw [f.1, f.2]; push_cast; ring
  have := abs_le.1 ((order q).2 f); have := (c q).z_nonneg; have := (c q).mirror.z_nonneg
  rw [abs_le]; push_cast; constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem eventually_scene (h : IsFamily pr) {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n) {K t l ι} (bases : IsBases i K t l) (same : True.Tubes.Matches K ι)
    {v} (e : ∀ g a b, (ι g a b).2 v = g a b) (o : ℕ) :
    ∃ N₀ ≠ 0, ∀ᶠ N in atTop, ∀ [NeZero N] {J : Type} [Finite J] {μ : J → _} {φ : J → _}, (∀ a, IsSmoothCusp ι N (μ a) (φ a) ∧ IsAllowed ι (μ a) (φ a)) →
      ∀ᶠ ε in 𝓝[>] 0, ∃ A : TubeFamily N pr ε, (A.t = t ∧ A.l = l ∧ A.K = K) ∧ ∀ᶠ η in 𝓝[>] 0, ∀ {ψ ρ}, AreBandCutoffProfiles η ψ ρ → ∃ (V : _) (band : A.IsBand o ψ V), ∀ a,
        ∃ (f : _) (τ : _) (Z : (whole (Up P)).Convex), A.Splits f (weight N (φ a) (ρ ·)) ∧ IsOwn o (fun x => (pr (down x)).det) coord Z.1 ∧ 0 ≤ Z.1 ∧
          (∀ u ∈ ({fun x => (pr (down x)).chain.z, A.W ∘ down ⊔ 0, point (V ∘ down) coord} : Set _), (whole _).Dominates Z.1 u) ∧ 
          band.HasAnalysisAtInfinity f (N₀ ∣ N) τ Z := by
  have : NeZero (frank n) := ⟨by omega⟩
  have up := family_up h
  have U : Tests.Flat.IsUnits fun x => ((pr ∘ down) x).chain := ⟨up.chains.2, up.chains.3⟩
  obtain ⟨y, py, good⟩ := up.good
  obtain ⟨Q, _, S, π, det, υ, pulls, dets, line, eq, zero, basic⟩ := exists_isOwn_pull up.dets unit_coord o
  have lies : True.LiesOver (pr ∘ down) S π det := ⟨pulls, dets, fun x _ => (eq x).1.symm, fun p m => (zero p m).2⟩
  have R : True.Tubes.Planar K (pr ∘ down) := ⟨⟨i, hi, bases.rot⟩, U, fun p => ((Pole.exists_isGood hi two py).choose_spec.2 _ (good p)).planar⟩
  have bowls {w w'} := Theta.hasBowl (Own := fun u => IsOwn o (fun x => ((pr ∘ down) x).det) coord u) (w := w) (w' := w') pulls basic
    (convex_z ⟨dets.2, dets.3⟩) (fun _ => Grand.Chain.z_nonneg _) (lies.pull_z.trans (funext R.z_eq).symm)
  obtain ⟨cup, nonneg, own, bowl, plain, slim⟩ := Theta.exists_plain (υ := coord) hi two py good
    (bowls line (funext fun x => by by_cases m : x ∈ S <;> [simp [pull, m, eq]; simp [pull, m, (zero x m).1]]))
    (fun f => bowls (dets.unit f) (funext fun x => by by_cases m : x ∈ S <;> [simp [pull, m, eq]; simpa [pull, m] using ((zero x m).2 f).symm]))
    (fun a b => IsOwn.add a b) R.z_eq R.at_iff (lies.exists_root hi two py good R.labels R.z_eq R.at_iff).choose_spec.2
  obtain ⟨y₀, ⟨small, slim, N₀, level, ready⟩, tubed, atlas, narrow, slender⟩ := ((Eventually.and (Ioo_mem_nhdsGT one_pos) (slim.and (eventually_ready R.labels rank))).and
    ((R.exists_orbits same).and ((True.Tubes.eventually_atlas R.labels).and
    ((lies.eventually_isNarrow hi two py good R.labels R.z_eq R.at_iff).and (lies.eventually_isSlender hi two py good (K := K)))))).exists
  refine ⟨N₀, level, ?_⟩
  filter_upwards [Timed.exists_true (pr := pr) hi two bases ⟨h.chains.2, h.chains.3⟩ py (good <| origin ·), eventually_ge_atTop 3] with N tubes three _ J _ μ φ form
  have tame a := (form a).1.tame e
  choose I _ κ g orbit cusp tubed using fun a => tubed N three (tame a) (form a).1.character (form a).1.derivatives
  obtain ⟨j, tubes⟩ := tubes.exists
  filter_upwards [tubes, eventually_all.2 tubed, self_mem_nhdsWithin] with ε ⟨δ, pδ, d, ne, M₀, pM, tubes⟩ tubed pε
  have : NeZero d := ⟨ne⟩
  obtain ⟨M, big, low⟩ := ((eventually_ge_atTop M₀).and (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (half_pos small.1))).exists
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 10, 1 / 5, by norm_num, by norm_num⟩
  have near t (ne : β t ≠ 0) : |t| ≤ 1 / 5 := not_lt.1 fun l => ne (β.zero_of_le_dist (by simpa [β] using l.le))
  obtain ⟨W₀, strict, -⟩ := True.Base.exists_strict N d (n := Graph.base n) two dets β.contDiff β.hasCompactSupport (pM.trans big) le_rfl
  obtain ⟨W, eW, sW, -⟩ := exists_descent h two lies (eq · |>.1) (basic _ strict.concave) strict
  have quarter : IsQuarter pr N d M W := fun p => (eW ▸ lies.isQuarter strict near fun _ => β.le_one :) (origin p)
  obtain ⟨T, u, real, timed⟩ := tubes W _ sW.concave (quarter.mono big) (sW.isDivisor.max .zero) le_sup_right le_rfl
  let A : TubeFamily N pr ε := ⟨j, d, d ^ 65, δ, M, W, T, u, ne, pow_ne_zero _ ne, pδ, pM.trans big, bases, real, sW.concave, quarter, timed, sW.base⟩
  obtain ⟨τ, dτ, -, top, slender⟩ := slender strict near (fun _ => β.le_one) low
  obtain ⟨η₀, pη, parts⟩ := exists_cusp_parts (n := n) N pδ pε
  refine ⟨A, ⟨rfl, rfl, rfl⟩, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos pη), Ioo_mem_nhdsGT β.rIn_pos] with η a b ψ ρ pro
  have one t (ne : ψ t ≠ 0) : β t = 1 := β.one_of_mem_closedBall (by simpa using (pro.narrow t ne).trans b.2.le)
  obtain ⟨V₀, inner, under, slender⟩ := slender (η := η / 2) pro.band (fun t => if z : ψ t = 0 then z.trans_le β.nonneg else (pro.le t).trans (one t z).ge)
    fun t ne => ⟨by linarith [pro.narrow t ne], one t ne⟩
  obtain ⟨V, eV, sV, -⟩ := exists_descent h two lies (eq · |>.1) (basic _ inner.concave) inner
  obtain ⟨E₀, gap, inner, legs⟩ := exists_trim two dets (isStrict_deeper ⟨dets.2, dets.3⟩ ne inner) (by linarith) pro.band.continuous
    (.intro (isCompact_closedBall 0 η) fun t m => by_contra fun ne => m (by simpa using pro.narrow t ne))
  have part q := (gap q).trans (sub_le_self _ (add_nonneg (det q).z_nonneg (mul_nonneg (by simp) (le_max_right ..))))
  obtain ⟨E, eE, sE, bE⟩ := exists_descent h two lies (eq · |>.1) (basic _ inner.concave) inner
  have less : E ∘ down ≤ V ∘ down := eE ▸ eV ▸ True.pull_mono part
  replace gap p : E p + ((pr p).chain.z + 16 * (pr p).chain.zp d) ≤ V p := by
    rw [show (pr p).chain.z = _ from (congrFun lies.pull_z (origin p)).symm, ← True.Base.zp_det_eq_zp_chain, show E p = _ from (congrFun eE (origin p)).symm, show V p = _ from (congrFun eV (origin p)).symm]
    by_cases i : origin p ∈ S
    · simpa only [pull, Set.indicator_of_mem i, Function.comp, (eq _).1] using! le_sub_iff_add_le.1 (gap (π (origin p)))
    simp [pull, i, show (pr p).det.zp d = 0 from max_eq_right ((zero _ i).2 _).le]
  rw [eV, eW] at slender
  have below p : V p + (pr p).chain.z ≤ W p := slender.le (origin p)
  have band : A.IsBand o ψ ((2⁻¹ : ℝ) • E) := ⟨by simpa, by simpa using bE.smul (t := 2⁻¹) (by simp),
    fun p => by simpa using (show E p ≤ V p from less (origin p)).trans ((le_add_of_nonneg_right (pr p).chain.z_nonneg).trans (below p)),
    fun p => by dsimp [A]; linarith [gap p, below p, (pr p).chain.z_nonneg], fun p pos => by
      replace pos : 0 < pull S π E₀ (origin p) := eE ▸ (show 0 < E p by simpa using pos)
      have := legs _ (pos.trans_eq (Set.indicator_of_mem (Set.mem_of_indicator_ne_zero pos.ne') _))
      rwa [(eq _).1, (Pole.legs_det _).1, (Pole.legs_det _).2] at this⟩
  refine ⟨_, band, fun c => ?_⟩
  have smooth : ContDiff ℝ ∞ fun t => (ρ t : ℂ) := Complex.ofRealCLM.contDiff.comp pro.cutoff
  have wide t (ne : (ρ t : ℂ) ≠ 0) := pro.wide t (Complex.ofReal_ne_zero.1 ne)
  obtain ⟨f, supp, sum⟩ := parts e (tame c) (form c).1.derivatives smooth fun t ne => by linarith [wide t ne, a.2]
  have rapid := (tame c).isWeight (smooth.of_le (by simp)).locallyLipschitz (.intro (isCompact_closedBall 0 (2 * η)) fun t m => by_contra fun ne => m (by simpa using wide t ne))
  have adds : True.AddsUp N f (weight N (φ c) (ρ ·)) := fun x => by
    by_cases m : x ∈ Tests.Global.span N '' Tests.Global.frames n
    · simp only [True.partFn, Set.indicator_of_mem m]; obtain ⟨_, m, rfl⟩ := m; exact sum _ m
    rw [show weight N (φ c) (ρ ·) x = 0 from by_contra fun ne =>
      let ⟨g, e⟩ := (rapid.bound 0).choose_spec.support ne; let ⟨_, _, k⟩ := Tests.Cusp.exists_size n N; m ((k g).imp fun _ k => ⟨k.1, k.2.1.trans e⟩)]
    simp [True.partFn, Set.indicator_of_notMem m]
  have eD : pull S π (point ((2⁻¹ : ℝ) • E₀) υ) = point (((2⁻¹ : ℝ) • E) ∘ down) coord := by rw [pull_point, eE, show υ ∘ π = coord from funext (eq · |>.2)]; rfl
  have dD := isWhole.div.1 (point_div (Submodule.smul_mem _ 2⁻¹ (div_of_concave inner.concave)) line)
  have dz := (convex_z ⟨dets.2, dets.3⟩).isDivisor
  have fits q : |point ((2⁻¹ : ℝ) • E₀) υ q| ≤ max (W₀ q) 0 := (abs_of_nonneg (le_max_right ..)).trans_le <| by
    have := And.intro (And.intro (part q) (under q)) (det q).z_nonneg
    dsimp [point]; clear * - this; grind
  obtain ⟨G, cG, -, dom⟩ := True.exists_above (s := letI D := point ((2⁻¹ : ℝ) • E₀) υ; {fun q => (det q).z, W₀ ⊔ 0, D, D * (D / (W₀ ⊔ 0))}) (Set.toFinite _) (by
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [dz, strict.isDivisor.max .zero, dD, isWhole.div.1 (product_div (isWhole.div.2 dD) (isWhole.div.2 dD) (isWhole.div.2 (strict.isDivisor.max .zero)) fits fits)])
  obtain ⟨Z₀, c₀, all⟩ := narrow.and (Polar.eventually_convex.and ((Polar.eventually_above cG).and
    ((pulls.eventually_cutoff isWhole dz strict.isDivisor dD (fun _ => Grand.Chain.z_nonneg _) le_sup_right fun q => by
      have := And.intro (And.intro (part q) (under q)) (det q).z_nonneg
      dsimp [point]; clear * - this; grind).and (pulls.eventually_cutoff isWhole dz (dz.const_mul 4) (dD.min (dz.const_mul 4)) (fun _ => Grand.Chain.z_nonneg _)
        (fun q => le_min (le_max_right ..) (mul_nonneg zero_le_four (det q).z_nonneg)) fun _ => min_le_of_right_le (le_max_left ..)))))
  obtain ⟨x, size⟩ := c₀.exists_size
  obtain ⟨Z, pZ, narrow, cZ, more, cutoff, clip⟩ : ∃ Z, 0 ≤ Z ∧ _ := ⟨fun p => Z₀ p + x * Grand.Limit.majorant p, fun p => neg_le_iff_add_nonneg.1 (size.neg_le p),
    all _ ((Grand.Limit.isConvex_majorant.const_mul size.nonneg).congr (by simp))⟩
  refine ⟨f, pull S π τ, ⟨_, pulls _ cZ⟩, ⟨supp, adds⟩, basic _ cZ, Set.indicator_nonneg fun _ _ => pZ _, ?_, fun C L => ?_⟩
  · replace dom u m := one_smul ℝ (pull S π Z) ▸ pulls.dominates isWhole (c := 1) (Z := Z) (u := u)
      (by rw [one_smul]; exact Grand.Limit.Dominates.mono ⟨(dom u m).1, (dom u m).2⟩ more)
    rintro _ (rfl | rfl | rfl)
    · have := dom _ (.inl rfl); rwa [lies.pull_z] at this
    · convert dom _ (.inr (.inl rfl)) using 1
      rw [show A.W = W from rfl, ← eW]; ext x; by_cases m : x ∈ S <;> simp [pull, m]
    exact eD ▸ dom _ (.inr (.inr (.inl rfl)))
  have real : True.Tubes.IsTrue K band.tubes _ := pulls_down.isTrue real ..
  have dV : IsDivisor (V ∘ down + fun x => (pr (down x)).chain.z) := isWhole.div.1 (add_mem (pulls_down.div (div_of_concave sV.concave)) (mem_div (convex_z U)))
  filter_upwards [eventually_all.2 fun a => ready N three (κ c a), narrow.and (slim.and (Polar.eventually_above bowl.1.convex)), atlas,
    tubed c band.tubes real pδ f supp sum, Polar.eventually_above (pulls _ cZ), True.eventually_sound band.tubes f isWhole U (pulls_down sW.concave)
    (eD ▸ pulls.divisor dD) (isWhole.div.1 (Subtype.prop _)) (isWhole.div.1 (Subtype.prop _)) real.close.choose_spec real.thom 0 C L]
    with H ready ⟨narrow, slim, larger⟩ atlas tubed above sound F ez eH eC
  have ez' : F.z = R.labels.z := ez.trans (funext R.z_eq).symm
  choose B isB using fun a => atlas F.toFibre isWhole ez' eH N three (κ c a)
  replace above : F.H - pull S π Z ∈ (whole _).Convex := eH ▸ above
  replace narrow (a) := narrow F.toFibre isWhole ez' eH (isB a)
  have move {a p x} (on : (B a).At p x) (ne : detAt x ≠ 0) :
      ∃ y, (∃ κ, Polar.HasLabel K (Tube.view ((pr ∘ down) p).chain 1) κ y) ∧ detAt x = detAt y ∧ ‖yAt x‖ = ‖yAt y‖ := by
    rw [(isB a).labels] at on
    obtain ⟨y, ⟨κ, on, -⟩, b, d, e, rfl⟩ := on
    exact ⟨y, (R.at_iff p y ne).1 ⟨κ, on⟩, Norm.Same.base (Γ := ⊤) ⟨1, trivial, b, d, e, by simp [Norm.translate]⟩⟩
  replace slender (a) : True.IsSlender (B a).At F.z (pull S π τ) (V ∘ down + fun x => (pr (down x)).chain.z) (W ∘ down) y₀ (η / 2) := by
    rw [ez]
    refine ⟨slender.1, slender.2, slender.3.imp ?_, slender.4.imp ?_⟩ <;> intro C h p x on ne <;> obtain ⟨y, on, e, e'⟩ := move on ne <;> rw [e] at ne ⊢ <;>
      exact e' ▸ h p y on ne
  obtain ⟨q, sound⟩ := sound (wider F) ez eH eC (Z := ⟨_, pulls _ cZ⟩) ⟨isWhole.div.2 (pulls.divisor dτ), isWhole.div.2 dV⟩ ⟨fun _ => below _, eW.ge.trans (True.pull_mono top)⟩
    (by rw [show (wider F).z = _ from ez, add_sub_cancel_right]; intro x; have := less x; dsimp [point] at this ⊢; clear * - this; grind)
    (cutoff.mono fun q k l => (k (wider F) _ (ez.trans lies.pull_z.symm) rfl above l).imp fun _ => .imp_left (·.trans congr(Near.Arch.trim _ $eW $eD l)))
  obtain ⟨m, eq, leaf, labels, keeps⟩ := exists_leaf sound rank small.1 small.2.le
    (tubed isWhole (wider F) ez eH B 0 isB slender dV (isWhole.div.1 (pulls_down.div (div_of_concave sW.concave))) fun t l => by simp [pro.one t (by linarith)]) slender
    (fun a => True.fit_of_isAtlas_of_isNarrow (isB a) (narrow a) above) narrow isB three (cusp c) (Or.imp_right (fun (k : True.IsTempered ι (φ c)) a => by
      obtain ⟨_, ⟨j, gauss⟩, _, fin, o⟩ := And.intro same.complex (And.intro same.gauss (orbit c a))
      exact k.mild same.entry j gauss (NeZero.ne N) (form c).1.derivatives fin o) (form c).2)
    (r := origin ∘ down) (Det := True.Single.HasDet (pr ∘ down) K 1) (full := N₀ ∣ N) (fun a x => by rw [(isB a).labels]; rfl)
    (fun {a _ x} on mem => let ⟨_, _, ne, lt⟩ : x ∈ Polar.domain _ y₀ := (isB a).domain ▸ mem; ⟨ne, lt.trans small.2, move on ne⟩)
    fun a => ready a (wider F) ez' eH (isB a)
  obtain ⟨g, eg, base⟩ := clip.exists.choose_spec (wider F) ⟨_, pulls _ cZ⟩ (ez.trans lies.pull_z.symm) rfl above 2
  refine ⟨q, m, _, eq, ⟨fun x => by simpa [ez] using less x, fun x => by
    have := gap (down x); have : 0 ≤ (pr (down x)).chain.zp d := le_max_right ..; rw [ez]; dsimp; linarith⟩, by
    convert pulls.dominates isWhole (c := 1) (Z := Z) (by
      have := dom _ (.inr (.inr (.inr rfl))); rw [one_smul]; exact Grand.Limit.Dominates.mono ⟨this.1, this.2⟩ more) using 1
    · simp
    rw [← eD, ← show pull S π W₀ = A.W ∘ down from eW]; ext x; by_cases i : x ∈ S <;> simp [pull, i], sound, ⟨g, _, eg.trans (funext fun x => ?_), base⟩, leaf, fun _ => labels,
    ⟨cup, bowl.1.convex⟩, own, ⟨Pulls.of bowl.1.convex, fun _ => nonneg _, plain.imp fun _ k x p => k (.of x) (band.legs _ p) fun q =>
      have : 0 < W x.1 := (mul_pos two_pos p).trans_le (band.le _); have := (pr x.1).chain.z_nonneg; have := (pr x.1).chain.fibreWeight_nonneg N; have := (pr x.1).chain.fibreWeight_nonneg d
      have := pM.trans big; ((quarter x.1).pole q (by positivity)).2⟩, show Theta.IsCurvedDivisor F.z coord cup from ez' ▸ bowl, eH ▸ larger,
    keeps fun a => slim (wider F) ez' eH (isB a)⟩
  have := (det (π x)).z_nonneg
  rw [← eD, show (wider F).z = F.z from rfl, ez.trans lies.pull_z.symm]
  generalize point _ υ = D
  by_cases i : x ∈ S <;> simp only [Near.Arch.trim, pull, Pi.inf_apply, Pi.sup_apply, Pi.sub_apply, Pi.smul_apply, Set.indicator_apply, i] <;> dsimp <;> clear * - this <;> grind

end FormsAsCovers.Summit.Exact
