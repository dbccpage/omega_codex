import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.SumOnComplexes
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Main

namespace FormsAsCovers.Infinity.True

open Filter Topology NumberField Near.Arch
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (IsDivisor IsGauss Pair)
open FormsAsCovers.Infinity.Norm (Setup)
open Near.Copy (IsWhole Parts IsBases push)
open Tests.Global (mark span frames)
open Polar (large)
open scoped ContDiff Classical

variable {P Q : Type} {Y : Tests.Space P} {k : ℕ} {y₀ η : ℝ} {z τ σ V W : P → ℝ}

theorem IsSlender.widen {At : P → Point k → Prop} (h : IsSlender At z τ V W y₀ η) (n : 0 ≤ z) (le : τ ≤ σ) : IsSlender At z σ V W y₀ η :=
  let ⟨C, wide⟩ := h.wide
  ⟨h.le, h.depth.trans le, ⟨|C|, fun p x a b c on => (wide p x a b c on).imp_right <| .imp_right <| le_trans <| by
    have : 0 ≤ z p := n p; have := on.trans_le (h.depth p)
    rw [neg_mul, neg_mul]; gcongr; exacts [le_abs_self _, le p]⟩, h.near⟩

variable [Divisors P] [Divisors Q] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] (pr : P → Pair n) (K : Patch.Complexify n k)

def Single.HasDet (y₀ : ℝ) (p : P) (d : ℂ) (t : ℝ) : Prop :=
  d ≠ 0 ∧ t < y₀ ∧ ∃ x, (∃ κ, Polar.HasLabel K (Tube.view (pr p).chain 1) κ x) ∧ d = detAt x ∧ t = ‖yAt x‖

structure Single.IsStrip (E : P → ℝ) (b : ℂ) (S : P → ℝ) : Prop where
  divisor : IsDivisor S
  le (p : P) : S p ≤ E p - 2 * (pr p).chain.z
  base {p q : P} : (pr p).det = (pr q).det → E p = E q → S p = S q
  pos : ∀ᶠ r in 𝓝[>] 0, ∀ p κ x, Polar.HasLabel K (Tube.view (pr p).chain 1) κ x → ‖detAt x - b‖ < r → ‖yAt x‖ < r → (pr p).chain.z / r < E p → 0 < S p

variable {pr K}

theorem Single.IsStrip.inf {E b S S'} (h : IsStrip pr K E b S) (l : IsStrip pr K E b S') : IsStrip pr K E b (S ⊓ S') :=
  ⟨h.1.min l.1, fun p => min_le_of_left_le (h.2 p), fun a b => congrArg₂ min (h.3 a b) (l.3 a b),
    (h.4.and l.4).mono fun _ k p κ x a b c d => lt_min (k.1 p κ x a b c d) (k.2 p κ x a b c d)⟩

theorem Single.eventually_hasGraphs (L : Polar.Labels k P) (rank : 2 ≤ k) : ∀ᶠ y₀ in 𝓝[>] 0, ∃ M ≠ 0, ∀ N ≥ 3, M ∣ N → ∀ {I : Type} [Fintype I] (κ : I → L.Cell),
    ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Setup Y), IsWhole Y → F.z = L.z → F.H = H → ∀ {q Z τ V W D π K η μ} {A : I → Norm.Atlas k F.toFibre} {f : I → Capelli.Weights k},
      Sound q (wider F) Z τ (V + F.z) W D π K → IsFibreComponentAtlas (F := wider F) A τ (V + F.z) W π (f ·) → (∀ c, L.IsAtlas (A c) N (κ c) y₀) →
      (∀ c, IsSlender (A c).At F.z τ (V + F.z) W y₀ η) → (∀ c, IsNarrow (A c) Z.1) → F.H - Z.1 ∈ Y.Convex → y₀ ≤ 1 → (∀ c, Exact.Cuspidal N μ (f c)) →
      (∀ e k, Capelli.NonResonant (μ e) k) → 0 < K → Y.Dominates Z.1 D → ∀ {g R}, OnBase (F := wider F) Z g R → τ ∈ Y.Convex → -V ∈ Y.Convex → ∀ {E}, -E ∈ Y.Convex → E ≤ V →
      ∀ {υ}, υ ∈ Y.Convex ∧ -υ ∈ Y.Convex → D = (υ ⊓ E) ⊔ 0 → F.z * g.1 = D ⊓ F.z → ∀ {Det} {Strip : ℂ → (P → ℝ) → Prop}, IsDet (F := wider F) Z (V + F.z) W A Det →
      (∀ b, 2⁻¹ < ‖b‖ → ∀ δ > 0, ∀ l : ℕ, ∃ S, (Strip b S ∧ Splits A E b S) ∧ IsConcaveAtInfinity F.toFibre S ∧ S ≤ E - (l + 2 : ℝ) • F.z ∧ Along A (roots b) δ S) →
      (∀ {b S S'}, Strip b S → Strip b S' → Strip b (S ⊓ S')) → ∃ a > (0 : ℝ), ∃ B ζ, IsNear F τ W D (fun _ : Unit => a • Z.1) π K B ζ ∧ Steps (wider F) Z W D π ζ ∧
        (∃ m Φ, Pointwise m (wider F) Z τ (V + F.z) W π Φ) ∧
        Data.HasGraphs (Y := Y) ⟨F.z, υ, V, E, τ, Z, Det, Strip, ζ, scaled F (IsLong F τ W D (fun _ : Unit => a • Z.1) K)⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' rank
  filter_upwards [eventually_isReady L, eventually_isUniform L, self_mem_nhdsWithin] with y₀ ⟨M, ne, ready⟩ uniform (py : 0 < y₀)
  refine ⟨M, ne, fun N three dvd I _ κ => ?_⟩
  filter_upwards [eventually_all.2 fun c => ready N three dvd (κ c), uniform] with H ready uniform Y F hY ez eH q Z τ V W D π K η μ A f sound tubed atlas slender narrow above
    one cusp free pK dom g R base cτ cV E cE part υ unit eD eg Det Strip det strips inf
  have fit c := fit_of_isAtlas_of_isNarrow (atlas c) (narrow c) above
  choose w Δ shape expands parts using fun c => exists_parts (F := wider F) (fit c) py (uniform F.toFibre hY ez eH (atlas c)) (ready c (wider F) hY ez eH (atlas c))
    (atlas c).group (cusp c) free
  have pt := tubed.pointwise hY one sound.div.2 sound.toRapid slender fit narrow shape fun c _ => Tubes.hasForm_imaginary (F := wider F) (A := A c)
  obtain ⟨a, pa, B, ζ, ⟨steps, -⟩, computes, near⟩ := sound.exists_steps pt
  replace near : IsNear F τ W D (fun _ : Unit => (a + 1) • Z.1) π K B ζ := ⟨near.1, near.2, near.3.mono fun T h s long => h s { long with
    base u := by simpa [smul_smul, (by positivity : a + 1 ≠ 0)] using
      (long.base u).smul (c := a / (a + 1)) (a := 1) (by rw [abs_of_pos (by positivity), div_le_one (by positivity)]; simp) }⟩
  exact ⟨_, by positivity, B, ζ, near, steps, ⟨_, _, pt⟩, Charted.hasGraphs ⟨slender, fit, one, narrow, tubed.apart, fun {c _ _ _} a b =>
    (Polar.Labels.Lies.unique three ((atlas c).labels ▸ a) ((atlas c).labels ▸ b)).base.1⟩ py sound pt computes near (by linarith) pK dom above cτ cV cE part unit eD eg base shape
    expands parts det strips inf⟩

variable [IsGauss (Fld n)] [NeZero n] {S : Set P} {φ : P → Q} {c : Q → _}

set_option maxHeartbeats 2400000 in
theorem LiesOver.exists_hasGraphs [NeZero (frank n)] (h : LiesOver pr S φ c) (hY : IsWhole Y) {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n) {K t l ι}
    (bases : IsBases i K t l) (same : Tubes.Matches K ι) (U : Tests.Flat.IsUnits fun p => (pr p).chain) {y : ℝ} (py : 0 < y)
    {K' δ₀} (inPhasePairs : ∀ p, pr p ∈ Phase.inPhasePairs K K' y δ₀) (rot : K'.rot = Graph.GraphBandOrders.acting (Graph.base n) i) :
    ∃ y₀ > 0, ∃ N₀ ≠ 0, ∀ᶠ N in atTop, N₀ ∣ N → ∀ [NeZero N] {form μ}, Tests.Cusp.IsTame N form → (∀ x, ∃ f, Capelli.IsOrbit ι form x f ∧ Capelli.HasCharacter μ f) →
      (∀ D ∈ Capelli.envelope (frank n), ∃ ψ, Capelli.Takes ι D form ψ ∧ Grand.Cusp.Decays ψ) → (∀ e k, Capelli.NonResonant (μ e) k) →
      ∀ᶠ j in atTop, ∀ᶠ ε in 𝓝[>] 0, ∃ δ > 0, ∃ d ≠ 0, ∀ᶠ M in atTop, ∀ {ψ W}, Base.IsStrict c ψ N d M W → (∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) → ψ ≤ 1 →
        ∃ τ₀, IsDivisor τ₀ ∧ τ₀.FactorsThrough c ∧ ∀ {ψ' η}, η ≤ 2⁻¹ → ContDiff ℝ ∞ ψ' → ψ' ≤ ψ → (∀ σ, ψ' σ ≠ 0 → |σ| ≤ 2 * η ∧ ψ σ = 1) →
          ∃ V, Base.IsStrict c ψ' N d (M + 4) V ∧ V ≤ W ∧ ∀ τ ≥ pull S φ τ₀, IsConvex τ → ∀ E ≤ V, IsConvex (-E) → ∀ υ ∈ Grand.Limit.units Q, ∀ D, D = (υ ⊓ E) ⊔ 0 →
            ∃ (T : Near.Copy.Tubes j N d pr (pull S φ W) (pull S φ D) ε δ t l) (u : _), Tubes.IsTrue K T u ∧
              ∀ (f : Parts n δ) {χ}, (∀ σ, |σ| ≤ 2 * η → χ σ = 1) → (∀ i y, f.w i y ≠ 0 → n * dist y Tests.Flat.std ≤ min δ ε) →
                (∀ x ∈ frames n, HasSum (fun i => f.c i * push (mark N (f.h i).1) (f.w i) (span N x)) (Tests.Cusp.weight N form χ (span N x))) →
                ∀ s C G, ∀ L > 0, ∀ᶠ Z in large Q, ∀ᶠ H in large P, ∀ F : Setup Y, F.z = (fun p => (pr p).chain.z) → F.H = H → F.C = C →
                  ∃ a > (0 : ℝ), ∃ B ζ, IsNear F τ (pull S φ W) (pull S φ D) (fun _ : Unit => a • pull S φ Z) ((T.copies f hY s).patches (Tubes.polyOf u)) L B ζ ∧
                    (Wall.IsHalf (pull S φ W) (pull S φ D) G → Wall.HasWalls F τ (pull S φ W) (pull S φ D) L ζ (a • pull S φ Z) G) ∧
                    Single.Data.HasGraphs (Y := Y) ⟨F.z, pull S φ υ, pull S φ V, pull S φ E, τ, pull S φ Z, Single.HasDet pr K y₀, Single.IsStrip pr K (pull S φ E), ζ,
                      Single.scaled F (IsLong F τ (pull S φ W) (pull S φ D) (fun _ : Unit => a • pull S φ Z) L)⟩ := by
  have good p := (inPhasePairs p).1
  have R : Tubes.Planar K pr := ⟨⟨i, hi, bases.rot⟩, U, fun p => ((Pole.exists_isGood hi two py).choose_spec.2 _ (good p)).planar⟩
  obtain ⟨y₀, ⟨small, fourth, N₀, ne, graph⟩, tubed, atlas, narrow, slender⟩ :=
    ((Eventually.and (Ioo_mem_nhdsGT one_pos) ((Single.eventually_fourth h hi two rot inPhasePairs py hY).and (Single.eventually_hasGraphs R.labels rank))).and
    ((R.exists_isFibreComponentAtlas same).and ((Tubes.eventually_atlas R.labels).and
    ((h.eventually_isNarrow hi two py good R.labels R.z_eq R.at_iff).and (h.eventually_isSlender hi two py good (K := K)))))).exists
  refine ⟨y₀, small.1, N₀, ne, ?_⟩
  filter_upwards [Tubes.exists_true hi two bases U py good, eventually_ge_atTop 3] with N tubes three dvd _ form μ tame orbit decays free
  obtain ⟨I, _, κ, g, cusp, tubed⟩ := tubed N three tame orbit decays
  filter_upwards [tubes] with j tubes
  filter_upwards [tubes, tubed] with ε ⟨δ, pδ, d, ne, M₀, _, tubes⟩ tubed
  have : NeZero d := ⟨ne⟩
  refine ⟨δ, pδ, d, ne, ?_⟩
  filter_upwards [eventually_ge_atTop M₀, Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (half_pos small.1)] with M big low ψ W strict near one
  obtain ⟨τ₀, dτ, factors, top, slender⟩ := slender strict near one low
  refine ⟨τ₀, dτ, factors, fun {ψ' η} half smooth le inner => ?_⟩
  obtain ⟨V, sV, below, slender⟩ := slender smooth le inner
  have VW : V ≤ W := fun q => (le_add_of_nonneg_right (c q).z_nonneg).trans (below q)
  refine ⟨V, sV, VW, fun τ wide cτ E part cE υ unit D eD => ?_⟩
  replace slender := slender.widen (pr · |>.chain.z_nonneg) wide
  have thin := slender
  have dD : IsDivisor D := eD ▸ ((IsConvex.of_unit unit).isDivisor.min (by simpa using cE.isDivisor.neg)).max .zero
  have pD : 0 ≤ D := eD ▸ le_sup_right
  have lD : D ≤ V ⊔ 0 := eD ▸ sup_le_sup_right (inf_le_right.trans part) _
  have neg {u} (c : IsConvex (-u)) : IsConvex (-pull S φ u) := (h.pulls _ c).congr fun p => by by_cases i : p ∈ S <;> simp [pull, i]
  have dz := (Near.Copy.convex_z (c := c) ⟨h.chains.2, h.chains.3⟩).isDivisor
  have dW : IsDivisor W := by simpa using strict.concave.isDivisor.neg
  have dV : IsDivisor (pull S φ V + fun p => (pr p).chain.z) :=
    hY.div.1 (add_mem (hY.div.2 (h.pulls.divisor (by simpa using sV.concave.isDivisor.neg))) (hY.div.2 (Near.Copy.convex_z U).isDivisor))
  have concavity := neg strict.concave
  obtain ⟨T, u, real⟩ := tubes _ (pull S φ D) concavity ((h.isQuarter strict near one).mono big) (h.pulls.divisor dD) (Set.indicator_nonneg fun _ _ => pD _) fun p => by
    by_cases i : p ∈ S <;> [simpa [pull, i] using lD.trans (sup_le_sup_right VW _) (φ p); simp [pull, i]]
  refine ⟨T, u, real, fun f χ flat support sum s C G L pL => ?_⟩
  filter_upwards [fourth, narrow, Polar.eventually_convex, h.pulls.eventually_cutoff hY (z := (c · |>.z)) dz dW dD (c · |>.z_nonneg) pD
    (lD.trans (sup_le_sup_right VW _)), Polar.eventually_above dD.choose_spec.1, Polar.eventually_above dD.choose_spec.2,
    h.pulls.eventually_cutoff hY dz dz (D := D ⊓ (c · |>.z)) (dD.min dz) (c · |>.z_nonneg)
      (le_inf pD (c · |>.z_nonneg)) (inf_le_right.trans le_sup_left)] with Z fourth narrow cZ cutoff up down point
  filter_upwards [graph N three dvd κ, narrow, atlas, tubed T real pδ f support sum, Polar.eventually_above (h.pulls _ cZ), eventually_sound T f hY U concavity (h.pulls.divisor dD)
    (Near.Copy.isWhole.div.1 (u _).2) (Near.Copy.isWhole.div.1 (u _).2) real.close.choose_spec real.thom s C L,
    eventually_imp_distrib_left.2 fun k : Wall.IsHalf _ _ G => Wall.eventually_isWall T f hY U concavity (Near.Copy.isWhole.div.1 (u _).2)
      (Near.Copy.isWhole.div.1 (u _).2) real.close.choose_spec real.thom s C pL k] with H graph narrow atlas tubed above sound wall F ez eH eC
  have ez' : F.z = R.labels.z := ez.trans (funext R.z_eq).symm
  choose A isA using fun a => atlas F.toFibre hY ez' eH N three (κ a)
  replace above : F.H - pull S φ Z ∈ Y.Convex := (hY _).2 (eH ▸ above)
  replace narrow (a) := narrow F.toFibre hY ez' eH (isA a)
  have move {a p x} (on : (A a).At p x) (ne : detAt x ≠ 0) : ∃ y, (∃ κ, Polar.HasLabel K (Tube.view (pr p).chain 1) κ y) ∧ detAt x = detAt y ∧ ‖yAt x‖ = ‖yAt y‖ := by
    rw [(isA a).labels] at on
    obtain ⟨y, ⟨κ, on, -⟩, b, d, e, rfl⟩ := on
    exact ⟨y, (R.at_iff p y ne).1 ⟨κ, on⟩, Norm.Same.base (Γ := ⊤) ⟨1, trivial, b, d, e, by simp [Norm.translate]⟩⟩
  replace slender (a) : IsSlender (A a).At F.z τ (pull S φ V + fun p => (pr p).chain.z) (pull S φ W) y₀ η := by
    rw [ez]
    refine ⟨slender.1, slender.2, slender.3.imp ?_, slender.4.imp ?_⟩ <;> intro C h p x on ne <;> obtain ⟨y, on, e, e'⟩ := move on ne <;> rw [e] at ne ⊢ <;>
      exact e' ▸ h p y on ne
  obtain ⟨q, sound⟩ := sound (wider F) ez eH eC (Z := ⟨_, (hY _).2 (h.pulls _ cZ)⟩) ⟨hY.div.2 cτ.isDivisor, hY.div.2 dV⟩
    ⟨h.pull_z ▸ (Set.indicator_add' ..).ge.trans (pull_mono (S := S) (φ := φ) below), (pull_mono top).trans wide⟩
    (by rw [show (wider F).z = _ from ez, add_sub_cancel_right]; intro p; by_cases i : p ∈ S <;> [simpa [pull, i] using lD (φ p); simp [pull, i]])
    (cutoff.mono fun q k => k (wider F) _ (ez.trans h.pull_z.symm) rfl above)
  obtain ⟨_, point⟩ := point.exists
  obtain ⟨line, eg, base⟩ := point (wider F) ⟨_, (hY _).2 (h.pulls _ cZ)⟩ (ez.trans h.pull_z.symm) rfl above 0
  replace tubed := tubed hY (wider F) ez eH A s isA slender dV (h.pulls.divisor dW) flat
  have eV : (pull S φ V + fun p => (pr p).chain.z) = pull S φ V + F.z := by rw [ez]
  rw [eV] at sound tubed slender
  have dom : Y.Dominates (pull S φ Z) (pull S φ D) := by
    have mid := (up.add down).const_mul (c := 2⁻¹) (by simp)
    simpa using h.pulls.dominates hY (c := 1) (Z := Z) (u := D) ⟨(mid.add dD.choose_spec.1).congr fun _ => by dsimp; ring, (mid.add dD.choose_spec.2).congr fun _ => by dsimp; ring⟩
  obtain ⟨C₀, close⟩ := thin.near
  have range {d : ℂ} (ne : d ≠ 0) (det : |‖d‖.log| ≤ η) : ‖d‖ ∈ Set.Icc (3 / 5) 2 := by
    replace det := abs_le.1 (det.trans half)
    have e : Real.exp 2⁻¹ ≤ 5 / 3 := le_of_sq_le_sq (by rw [← Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]) (by norm_num)
    have pos := norm_pos_iff.2 ne
    exact ⟨inv_div (5 : ℝ) 3 ▸ inv_le_of_inv_le₀ pos (((Real.log_le_iff_le_exp (inv_pos.2 pos)).1 (by rw [Real.log_inv]; exact neg_le.1 det.1)).trans e),
      ((Real.log_le_iff_le_exp pos).1 det.2).trans (e.trans (by norm_num))⟩
  replace range {p x} has ne lt on := range ne (close p x has ne lt on).1
  have det : Single.IsDet (F := wider F) ⟨_, (hY _).2 (h.pulls _ cZ)⟩ (pull S φ V + F.z) (pull S φ W) A (Single.HasDet pr K y₀) := by
    refine ⟨fun {a p x} on mem => ?_, fun L => ⟨_, Real.exp_pos (-4 * L - C₀), ?_⟩, fun r pos ψ smooth => (fourth r pos ψ smooth).imp fun f k => ⟨?_, ?_⟩⟩
    · obtain ⟨-, -, ne, lt⟩ : x ∈ Polar.domain _ y₀ := (isA a).domain ▸ mem
      exact ⟨ne, lt, move on ne⟩
    · rw [show (wider F).z = _ from ez]
      rintro p _ _ ⟨ne, lt, x, has, rfl, rfl⟩ on
      exact ⟨range has ne lt on, fun deep => le_trans (Real.exp_le_exp.2 (by linarith only [(div_le_iff₀ (Base.legs_pos has.choose_spec).1).2 deep])) (close p x has ne lt on).2⟩
    · exact (show (wider F).z = _ from ez) ▸ k.1
    rintro p _ _ ⟨-, lt, x, ⟨κ, has⟩, rfl, rfl⟩ mem low
    exact k.2 p κ x has mem ⟨low, lt.le⟩
  have deep {r} (pos : 0 < r) : ∀ᶠ k : ℝ in atTop, ∀ {p a x}, 0 < (pull S φ E - k • F.z) p → x ∈ (A a).Ω → (A a).At p x →
      ∃ κ v, Polar.HasLabel K (Tube.view (pr p).chain 1) κ v ∧ detAt x = detAt v ∧ ‖detAt v‖ ∈ Set.Icc 2⁻¹ 2 ∧ ‖yAt v‖ < r := by
    filter_upwards [eventually_gt_atTop 0, Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const pos] with k pk deep p a x depth mem on
    replace depth : k * (pr p).chain.z < pull S φ V p := lt_of_lt_of_le (by simpa [ez] using depth) (pull_mono part p)
    obtain ⟨ne, lt, v, has, e, e'⟩ := det.label on mem
    rw [e] at ne; rw [e'] at lt
    have z := (Base.legs_pos has.choose_spec).1
    have band := add_pos ((mul_pos pk z).trans depth) z
    replace depth := (lt_div_iff₀ z).2 (depth.trans_le (pull_mono VW p))
    exact ⟨_, v, has.choose_spec, e, ⟨le_trans (by norm_num) (range has ne lt band).1, (range has ne lt band).2⟩,
      (thin.wide.choose_spec p v has ne lt (band.trans_le (thin.le p))).2.1.trans_lt ((mul_le_of_le_one_left (Real.exp_nonneg _) (by linarith only [small.2])).trans_lt
        ((Real.exp_le_exp.2 (by linarith only [depth, pk])).trans_lt deep))⟩
  have strips b (big : 2⁻¹ < ‖b‖) δ (pδ : 0 < δ) (l : ℕ) : ∃ G, (Single.IsStrip pr K (pull S φ E) b G ∧ Single.Splits A (pull S φ E) b G) ∧ Single.IsConcaveAtInfinity F.toFibre G ∧
      G ≤ pull S φ E - (l + 2 : ℝ) • F.z ∧ Single.Along A (Single.roots b) δ G := by
    obtain ⟨G, tent, cG, ⟨r₁, p₁, splits⟩, r, pos, root⟩ := Single.exists_isolating_divisor h hi two rot inPhasePairs py F hY ez big pδ
    obtain ⟨k, large, deeper, deep⟩ := ((eventually_ge_atTop (l + 2 : ℝ)).and ((deep p₁).and (deep pos))).exists
    have two : 2 ≤ k := le_trans (by simp) large
    have concavity := cG.inf (Single.isConcaveAtInfinity_sub_smul ((hY _).2 (neg cE)) k)
    have le {j} (l : j ≤ k) : G ⊓ (pull S φ E - k • F.z) ≤ pull S φ E - j • F.z := inf_le_right.trans (sub_le_sub_left (smul_le_smul_of_nonneg_right l F.nonneg) _)
    refine ⟨_, ⟨⟨hY.div.1 concavity.div, fun p => (le two p).trans_eq (by rw [ez]; rfl), fun {p q} a b => ?_, ?_⟩, ?_⟩, concavity, le large, fun p on a x mem at' => ?_⟩
    · simp only [Pi.inf_apply, Pi.sub_apply, Pi.smul_apply, tent.base a, b, ez, ← (Pole.legs_det _).1, a]
    · obtain ⟨r₀, p₀, inside⟩ := tent.pos b rfl
      filter_upwards [Ioc_mem_nhdsGT p₀, tendsto_inv_nhdsGT_zero.eventually_ge_atTop k] with r small inv p κ x has det y deep
      exact lt_min (inside p κ x has (det.trans_le small.2) (y.trans_le small.2))
        (sub_pos.2 (deep.trans_le' (by rw [ez, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right inv (pr p).chain.z_nonneg)))
    · filter_upwards [Ioc_mem_nhdsGT p₁] with r small U infinite
      refine (splits U).imp (·.inf (infinite k)) fun ⟨C, concavity, on, far⟩ => ⟨_, concavity.inf (Single.isConcaveAtInfinity_sub_smul ((hY _).2 (neg cE)) k), on.inf (infinite k), fun p on a x mem at' => ?_⟩
      obtain ⟨_, v, has, e, -, y⟩ := deeper (lt_min_iff.1 on).2 mem at'
      exact small.2.trans (not_lt.1 fun lt => (far has (e ▸ lt) y).not_gt (lt_min_iff.1 on).1)
    obtain ⟨_, v, has, e, det, y⟩ := deep (lt_min_iff.1 on).2 mem at'
    simpa [e] using root has det y.le (lt_min_iff.1 on).1
  obtain ⟨a, pa, B, ζ, near, steps, ⟨_, _, pt⟩, graph⟩ := graph F hY ez' eH sound tubed isA slender narrow above small.2.le cusp free pL dom base ((hY _).2 cτ)
    ((hY _).2 (neg sV.concave)) ((hY _).2 (neg cE)) (pull_mono part) (υ := pull S φ υ) ⟨(hY _).2 (h.pulls _ (.of_unit unit)), (hY _).2 (neg (.of_unit (neg_mem unit)))⟩
    (funext fun p => by by_cases i : p ∈ S <;> simp [pull, i, eD]) (eg.trans (funext fun p => by
      have := (c (φ p)).z_nonneg
      rw [show (wider F).z = _ from ez.trans h.pull_z.symm]
      by_cases i : p ∈ S <;> simp only [trim, pull, Pi.inf_apply, Pi.sup_apply, Pi.sub_apply, Pi.smul_apply, Set.indicator_apply, i] <;> dsimp <;> clear * - this <;> grind))
    det strips .inf
  exact ⟨a, pa, B, ζ, near, fun k => wall k F ez eH eC sound pt steps near pa, graph⟩

end FormsAsCovers.Infinity.True
