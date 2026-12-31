import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.CodesFromLengthsReveal
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.CodingSheetsComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.DirectSumExcess

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open CategoryTheory RamanujanBound QuaternionForms GaussianFoundations Transport Finset _root_.FormsAsCovers.Summit.Far.Line Subquotient₃ _root_.FormsAsCovers.Summit.Diagonal.Pairing
open GaussianFoundations.TestsBoundedBy (even)
open Robustness.Ranks (koszulHomologyLength₃)
open Grand.Limit (Divisors)
open Grand.Variety (Consts Serves emb ev)
open GenericFibreTheory.Rational (Spaces)
open FormsAsCovers.Bound.Flat (Values)
open GaussianFoundations.Laurent
open Lift.Worlds (Part)
open Double (HasAgreeingTests Lifted defect_eq_mul_of_rank_eq_mul len_of_ranks)
open scoped NNReal

variable {P P' K Ψ α ι : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n r i j k : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {f : Line.Product ι X X'} {L : Levels f.lines H H'} {z : Sizes d d' (Fintype.card ι)} [OpField K] [OpField Ψ] [Consts K Ψ]
  {Λ₀ Λ Λ' Λ₁ Λ₂ : Degrees K Ψ} {deg deg' : Fin (4 * n + 1) → Deg H} {G : Λ₁.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {F : Λ₂.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)}
  {σ : Ray n deg (L.fits.mid L.h) G} {A g : Deg H} {e ε m η ν κ : ℝ≥0} {C : ℝ}

local notation "𝐀" => X'.self.all.rich H'

section
variable {N M M' : Type} {𝒱 𝒲 𝒲' : Values} [AddCommGroup N] [Module 𝒱.R N] [AddCommGroup M] [Module 𝒱.R M] [AddCommGroup M'] [Module 𝒱.R M'] {φ : Ψ →+* Module.End 𝒱.R N}
  {W W' : Words.Pair N 𝒱} {y : Bool → Module.End 𝒱.R N} {p : Part (X'.self.all.rich H')}

variable (σ φ y) in
structure Narrows (ρ : Ray n deg' g F) : Prop where
  act : F.act = G.act
  row : ρ.row = σ.row
  ring : F.ring ≤ G.ring
  comm (b : Bool) {v w s} : s ∈ sectionsOfDegree X H (deg' w - deg' v) → Commute (y b) (φ (F.act v w s))

omit [Nonempty P] in
theorem isWord_of_le (w : IsWord G φ W) (l : F.ring ≤ G.ring) : IsWord F φ W := ⟨fun m => w.keeps (l m),
  w.finite.imp fun _ => .imp_left (ne_top_of_le_ne_top · (Gauge.mono_left _ (Far.times_le.2 fun _ m _ => Far.mem_times (l m))))⟩

theorem Close.refl : Close 0 W W .id := ⟨sends_id le_rfl le_rfl, by simp [Gauge.eq_zero]⟩

variable (sound : IsSound L A σ φ W' y (z.M + 2 * z.N + 2 * d + 2) m η) {ρ : Ray n deg' (L.fits.mid p.D.h) F} (narrow : Narrows σ φ y ρ) (suits : Suits L A i p.D)
  (range : d' < k ∧ k < z.N) (le : k ≤ n) {U : Ultrafilter (X.self.flat.Fn → X.self.Fn)} {J : Power 𝒱.R U} {Q : (X'.self.all.axes H').Mod J.values.R}
include narrow suits range le

theorem IsSound.abs_value_sub_mul_value_le (twins : HasAgreeingTests d' k C) (none : p.D.charts = ∅) (lo : W'.lo ≤ W'.hi) {S : Sheet M X H 𝒱} {S' : Sheet M' X H 𝒱} {ξ}
    (codes : Codes ρ φ W' ∅ ξ k (blame z η k e) (W'.hi.map (y false)) (W'.hi.map (y true) ⊔ W'.hi.map (y false)) S') (pos : 0 < κ) (ranks : ∀ ⦃a b⦄ (s : a ⟶ b), S'.rank s = κ * S.rank s)
    (J' : Spaces 𝒱.R ⥤ Spaces 𝒲.R) [J'.Additive] (keeps : ∀ {U V} (s : U ⟶ V), rank (J'.map s) = rank s) {R a} (small : κ * a ≤ e.1)
    (first : Rounded p.D (k + 1) e ((sound.sheet.mod.free L.fits (z.period i)).map J.J) Q) (second : Rounded p.D (k + 1) a ((S.mod.free L.fits (z.period i)).map J') R) :
    |p.expectedLength Q - κ * p.expectedLength R| ≤ C * blame z η k e := by
  have word := isWord_of_le sound.big.1 narrow.ring
  obtain ⟨c⟩ := sound.codes (ρ := ρ) (ξ := ξ) (e := e) suits ⟨sound.big, narrow.act, narrow.comm, sub_nonneg.1 suits.gap.1, by omega, by simp [narrow.row], word, lo, sound.big.sends, .refl⟩
    bot_le range (by rw [none]; constructor <;> simp) (by simp [none])
  exact twins (𝒲 := J.values) p J.J J' word le none c (none ▸ codes) pos (small.trans le_blame) ranks J.rank_map keeps
    ⟨first.has, first.span.imp fun _ => .imp fun _ => .imp fun _ => .imp_right fun h j m => (h j m).trans (NNReal.coe_le_coe.2 le_blame)⟩ second

theorem IsSound.lifted (lifts : HasLifts d' k C) (word : IsWord F φ W) (lo : W.lo ≤ W.hi) (close : Close ν W W' .id) {ξ x E} (acts : Ray.Acts f F φ W p.D.charts ξ)
    (fracs : ∀ q : Lift.Frac 𝐀, q.1 ∈ p.D.charts → (∀ c, Commute (f.low H' q.1.u.x) c ∧ Commute (f.low H' (q.1.s q.2).x) c) ∧ (ξ q).1 ∈ actingElements φ W' y)
    (value : Lifted p W (φ <| ρ.arrow (z.period i) ξ ·) y x) (first : Rounded p.D (k + 1) ν ((ρ.mod word).free L.fits (z.period i)) E)
    (second : Rounded p.D (k + 1) e ((sound.sheet.mod.free L.fits (z.period i)).map J.J) Q) : |x - p.expectedLength Q| ≤ C * blame z η k (ν + e) :=
  let ⟨u, each, sum⟩ := value
  sound.reads J lifts range ⟨suits, _, _, _, F, ρ, W, ⟨sound.big, narrow.act, narrow.comm, sub_nonneg.1 suits.gap.1, by omega, by simp [narrow.row], word, lo, (each · |>.1), close⟩,
    ξ, _, E, u, acts, fracs, rfl, (each · |>.2), first, sum⟩ second

omit narrow suits range le

variable (L z A σ φ W' y η C) in
structure Stands (k j : ℕ) (m e : ℝ≥0) (Q : (X'.self.all.axes H').Mod 𝒲.R) : Prop where
  killed : IsKilled L Q
  rows ⦃D⦄ : Suits L A j D → ∀ a ∈ Icc 1 z.N, len ((Language.Thick.coh 0 Q).obj (a • D.h)) + Transport.Frame.irreg Q (a • D.h) ≤ m + e
  value ⦃p : Part 𝐀⦄ ⦃Λ : Degrees K Ψ⦄ ⦃deg : Fin (4 * n + 1) → Deg H⦄ ⦃F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)⦄ ⦃ρ : Ray n deg (L.fits.mid p.D.h) F⦄ ⦃W ν ξ x E⦄ (word : IsWord F φ W) :
    Suits L A j p.D → Narrows σ φ y ρ → W.lo ≤ W.hi → Close ν W W' .id → Ray.Acts f F φ W p.D.charts ξ →
    (∀ q : Lift.Frac 𝐀, q.1 ∈ p.D.charts → (∀ c, Commute (f.low H' q.1.u.x) c ∧ Commute (f.low H' (q.1.s q.2).x) c) ∧ (ξ q).1 ∈ actingElements φ W' y) →
    Lifted p W (φ <| ρ.arrow (z.period j) ξ ·) y x → Rounded p.D (k + 1) ν ((ρ.mod word).free L.fits (z.period j)) E → |x - p.expectedLength Q| ≤ C * blame z η k (ν + e)

variable (L j) in
abbrev anyClass : Lift.Support 𝐀 :=
  { h := L.pol j, U := ∅, charts := ∅, kill := ∅, nil := ∅, ample := L.ample_pol j, moves := Transport.Frame.moves X'.self H', small := by simp, concave _ := False.elim }

theorem suits_any {L₂ : Levels f.lines H H'} (pos : 0 ≤ A.1) (same : L.fits.mid L.h = L.fits.mid L₂.h) (nef : 2 • L₂.h - L.h ∈ (𝐀).nef) : Suits L₂ A j (anyClass j L) := by
  refine ⟨Set.finite_empty, ?_, fun x => ?_, by rw [L.mid_pol, same, sub_self]; exact ⟨le_rfl, pos⟩, fun _ => 
    ⟨tendsto_const_nhds.congr fun _ => (@Real.iSup_of_isEmpty _ ⟨fun s => s.2.1⟩ _).symm, fun _ => False.elim, fun _ => False.elim, fun _ => False.elim⟩⟩
  · convert add_mem nef ((𝐀).nef.smul_mem (r := (4 ^ j : ℝ)) (by simp) L.fits.convex_ends) using 1; simp only [Levels.pol]; module
  have : 0 ≤ f.lines.breadth x L.h := f.lines.width x L.ample.nef
  simp only [Levels.pol, map_add, map_smul, Lines.Fits.breadth_ends, smul_eq_mul]; linarith [pow_pos (four_pos (α := ℝ)) j]

theorem IsBounded.twice {t B M Q Q'} {e : ℝ} (h : IsBounded (R := 𝒲.R) L j t B) (late : L.Late z j) (a : IsKilled L Q ∧ Rounded (anyClass j L) z.N e M Q)
    (b : IsKilled L Q' ∧ Rounded (anyClass j L) z.N e M Q') : |t Q - t Q'| ≤ 4 * (L.norm B j * (z.N * e)) := by
  obtain ⟨σ, worth⟩ := h.exists_isTestExtension_of_isBounded late
  have key {Q} (a : IsKilled L Q ∧ Rounded (anyClass j L) z.N e M Q) : |σ M - t Q| ≤ 2 * (L.norm B j * (z.N * e)) := let ⟨_, u, v, iso, near⟩ := a.2.span
    worth.span (has_loose.2 a.1) u v fun k m => ⟨iso _ (nsmul_mem (L.ample_pol j).nef k) (mem_window (l := L.stage 𝒲.R j) m).2, near k m⟩
  linarith only [key a, key b, abs_sub_le (t Q) (σ M) (t Q'), abs_sub_comm (t Q) (σ M)]

include sound in
set_option maxHeartbeats 800000 in
theorem IsSound.exists_top {k' C'} (lifts : HasLifts d' k C) (twins : HasAgreeingTests d' k' C') (range : ∀ a ∈ [k, k'], (d' < a ∧ a < z.N) ∧ a ≤ n) (low : L.Late z i) (lt : i + d' < j)
    {L₂ : Levels f.lines H H'} (high : L₂.Late z j) (same : L.fits.mid L.h = L₂.fits.mid L₂.h) (wider : L.kill ⊆ L₂.kill ∧ 2 • L₂.h - L.h ∈ (𝐀).nef)
    (dead : ∀ x ∈ L₂.kill, ActsByAnnihilator L.fits G (actingElements φ W' y) {x | W'.hi ≤ W'.lo.comap (φ x)} x)
    {D} (suits : Suits L A i D) (none : D.charts = ∅) {τ : Bool → ∀ V : Values, (X'.self.all.axes H').Mod V.R → ℝ} (test : ∀ b V, D.IsTest (τ b V))
    {t : ∀ V : Values, (X'.self.all.axes H').Mod V.R → ℝ} {s B} (s0 : 0 < s) (bounded : ∀ V, IsBounded L i (t V) B ∧ IsBounded L j (t V) B)
    (differ : ∀ V Q, D.Has Q → Lift.Worlds.limitTest (τ true) V Q - Lift.Worlds.limitTest (τ false) V Q = s * ((z.period i : ℕ) ^ Fintype.card ι * t V Q))
    {ρ : Ray n deg' (L.fits.mid D.h) F} (narrow : Narrows σ φ y ρ) (lo : W'.lo ≤ W'.hi) {S : Sheet M X H 𝒱} {S' : Sheet M' X H 𝒱} {ξ}
    (codes : Codes ρ φ W' ∅ ξ k' e (W'.hi.map (y false)) (W'.hi.map (y true) ⊔ W'.hi.map (y false)) S') (pos : 0 < κ) (ranks : ∀ ⦃a b⦄ (s : a ⟶ b), S'.rank s = κ * S.rank s)
    (J' : Spaces 𝒱.R ⥤ Spaces 𝒲.R) [J'.Additive] (keeps : ∀ {U V} (s : U ⟶ V), rank (J'.map s) = rank s) {R a} (small : κ * a ≤ e.1 ∧ z.L * slack z m η i ≤ e)
    (round : Rounded D (k' + 1) a ((S.mod.free L.fits (z.period i)).map J') R) : ∃ (V : Values) (Q : _), Stands (𝒲 := V) L₂ z { σ with nonneg := same ▸ σ.nonneg, deg_row := same ▸ σ.deg_row, high := same ▸ σ.high, mem := same ▸ σ.mem }
        A η C φ W' y k j (m + growth z * η) (z.L * slack z m η j) Q ∧
      |(z.period j : ℕ) ^ Fintype.card ι * t V Q - κ * ((z.period i : ℕ) ^ Fintype.card ι * t 𝒲 R)| ≤
        z.gain * B * (z.N * (10 * z.L + 3 * z.stretch) * slack z m η i) + 2 * (C' * blame z η k' e) / s := by
  obtain ⟨U, r⟩ := exists_retraction (X := X)
  obtain ⟨J⟩ : Nonempty (Power 𝒱.R U) := inferInstance
  obtain ⟨Q, each⟩ := sound.exists_levels r J
  have upper : IsSound L₂ A { σ with nonneg := same ▸ σ.nonneg, deg_row := same ▸ σ.deg_row, high := same ▸ σ.high, mem := same ▸ σ.mem } φ W' y (z.M + 2 * z.N + 2 * d + 2) m η :=
    ⟨sound.big, sound.nonneg, dead, sound.fair.imp fun _ ⟨a, b, c⟩ => ⟨a.trans same, b, fun j l => by have := c j l; rw [congrArg (j • ·) same] at this; exact this⟩⟩
  obtain ⟨Q₂, top⟩ := upper.exists_levels r J
  replace top := top j high; have late : L.Late z j := low.mono (by omega)
  have twice := (bounded J.values).2.twice late ⟨(top.1 · <| wider.1 ·), top.2.1 le_rfl (suits_any sound.nonneg same wider.2)⟩
    ⟨(each j late).1, (each j late).2.1 le_rfl (suits_any sound.nonneg rfl (by simpa only [two_smul, add_sub_cancel_right] using L.ample.nef))⟩
  have ascent : |(z.period j : ℕ) ^ Fintype.card ι * t _ (Q₂ j high) - (z.period i : ℕ) ^ Fintype.card ι * t _ (Q i low)| ≤ z.gain * B * (z.N * (10 * z.L + 3 * z.stretch) * slack z m η i) := by
    have := (bounded J.values).1.nonneg; have : 0 ≤ L.norm B j := by unfold Levels.norm; positivity
    have less : slack z m η j ≤ slack z m η i := Real.toNNReal_mono (by unfold Sizes.error; gcongr; exacts [one_le_two, by omega])
    grw [abs_sub_le _ ((z.period j : ℕ) ^ Fintype.card ι * t _ (Q j late)), abs_sub_comm _ (_ * t _ (Q i low)), (each i low).2.2 j late lt (bounded J.values).1 (bounded J.values).2,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity), twice, less, z.cast_period, mul_pow, Levels.norm, Sizes.gain]
    exact le_of_eq (by push_cast; field_simp; ring)
  refine ⟨J.values, Q₂ j high, ⟨top.1, fun D suits a mem => ?_, fun p _ _ _ _ _ _ _ _ _ word suits narrow lo close acts fracs value first =>
    upper.lifted narrow suits (range k (by simp)).1 (range k (by simp)).2 lifts word lo close acts fracs value first (top.2.1 (range k (by simp)).1.2 suits)⟩,
    (abs_sub_le ..).trans (add_le_add ascent ?_)⟩
  · obtain ⟨Z, u, v, iso, near⟩ := (top.2.1 le_rfl suits).span
    have le := (mem_Icc.1 mem).2; have big := z.le
    obtain ⟨_, -, fair⟩ := upper.flawless r J a (by omega) (c := L.fits.mid (a • D.h)) (by rw [natCast_zsmul]; exact suits.gaps (by omega))
    have size := (len_le_of_epi ((upper.sheet.mod.corner L.fits (z.period j)).proj (a • D.h))).trans ((J.len_obj _).ge.trans (fair 0 (by simp) _ (by simp)).2)
    have := iso (a • D.h) (nsmul_mem D.ample.nef a) (by rw [sub_eq_add_neg, ← sub_nsmul _ le]; exact nsmul_mem D.ample.nef _)
    rw [NNReal.coe_add, NNReal.coe_mul (growth z)]
    linarith! only [near a mem, isoError_eq (v.app (a • D.h)), rank_le_src (v.app (a • D.h)), ((len_congr (asIso (u.app (a • D.h)))).trans (J.len_obj _)).trans_le size]
  have more {x : ENNReal} (l : x ≤ e) : x ≤ blame z η k' e := worse l le_blame
  have first := (each i low).2.1 (range k' (by simp)).1.2 suits
  have both b := abs_le.1 (sound.abs_value_sub_mul_value_le (p := ⟨D, τ b, test b⟩) narrow suits (range k' (by simp)).1 (range k' (by simp)).2 twins none lo
    { codes with fills := more codes.fills, onto := (more <| codes.onto · ·), sound := (more <| codes.sound · ·), complete := (more <| codes.complete · ·) } pos ranks J' keeps small.1
    (⟨first.has, first.span.imp fun _ => .imp fun _ => .imp fun _ => .imp_right fun h j m => (h j m).trans (NNReal.coe_le_coe.2 small.2)⟩) round)
  rw [le_div_iff₀' s0, ← abs_of_pos s0, ← abs_mul, mul_sub, mul_left_comm s (κ : ℝ), ← differ _ _ round.has, ← differ J.values _ (suits.has (each i low).1)]
  simp only [Part.expectedLength] at both
  exact abs_le.2 ⟨by linarith only [(both true).1, (both false).2], by linarith only [(both true).2, (both false).1]⟩

end

variable [Serves K Ψ] [Fintype α] [DecidableEq α] {S : Diagonal.Pairing X'} {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : S.Scene c} [Algebra ℚ 𝓢.R] [BigLength 𝓢.R]
  {list : Option α → Terms X X'} {U : P' → ℝ} {t : ℝ} {π : Lined ι X X'} {δ : π.link.Lowering S Λ₀} {s : Script list δ n (t • g) U} {fl : Subquotient₃.Flow X Λ t} {γ : X.k →ₒ K}
  (u : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d) (u' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ₂.sec d)
  {φ : Ψ →+* Module.End 𝓢.R 𝓢.N} (acts : ∀ x, φ (fl.back x) = s.b.base 𝓢 x) (real : s.IsTrue γ) {ψ : Ψ →+* Module.End 𝓢.R (Block α → 𝓢.N)}
  (each : ∀ x, ψ x = (φ.comp (moveHom (evenMap even)) x).compLeft _)

local notation "𝐲" => Subquotient₃.formula (𝒱 := valuesOf 𝓢) (Script.onRows s 𝓢 0 none) fun a => Script.onRows s 𝓢 1 (some a)

include each in
theorem Follows.commute {v w x a} (h : Follows s fl φ v w x a) : ∀ b, Commute (𝐲 b) (ψ a) := by
  rw [each]; rintro (_ | _)
  exacts [(Block.sub.commute (h.1 0 (by decide) _)).add_left (.sum_left univ _ _ fun g _ => (Block.rel g).commute (h.1 1 le_rfl _)), Block.main.commute (h.1 0 (by decide) _)]

variable (s) in
def fault (ε e : ℝ≥0) (k : ℕ) : ℝ≥0 := letI e := 4 * ε + 2 * (share s * e); ε + e + e + k * e

variable {M : Sheet 𝓢.T.A X H (valuesOf 𝓢)} {p : S.Rule} {θ : X.self.Cˣ} (blur : IsBlur π.link 𝓢 M ((moveHom even).comp fl.φ.toRingHom) s.b.J (entries s.q ∪ entries p))
  (undo : ∀ x ∈ entries s.q ∪ entries p, SemiconjBy (cst S π.link θ) (moveHom s.b.J x) x) (same : 𝓢.G = Words.length (valuesOf 𝓢)) {Y : Block α → Submodule 𝓢.R 𝓢.N}
  {Y' Z Z' : Submodule 𝓢.R 𝓢.N} (plain : ArePlain ε 𝓢 s Y Y' Z') (rel : ∀ a, Y (.rel a) = Z) (finds : s.Finds 𝓢 p (Y .main) Z e) {W : Words.Pair (Block α → 𝓢.N) (valuesOf 𝓢)}
  (near : Wide.IsNear ε s Y Y' Z' W (Far.times (φ.comp (moveHom (evenMap even))) F.ring (Y .main)))

include acts real each blur undo same plain rel finds near in
set_option maxHeartbeats 400000 in
theorem sound_of_isFormula_of_narrows {h : Deg H'} {ρ : Ray n deg' (L.fits.mid h) F} (big : IsFormula W 𝐲 G ψ) (narrow : Narrows (𝒱 := valuesOf 𝓢) σ ψ 𝐲 ρ) (axes : σ.x = ρ.x)
    (le : (L.fits.mid h).1 ≤ L.fits.mid L.h) (lo : W.lo ≤ W.hi) (long : 3 * r + d + 6 ≤ n) (act : F.act = (s.frame u fl u').act)
    (follows : ∀ ⦃v w x⦄, x ∈ sectionsOfDegree X H (deg' w - deg' v) → Follows s fl φ v w x (F.act v w x)) (am)
    (rows : ∀ j ∈ Icc 1 (2 * r + d + 4), ∃ b : Deg H, (L.fits.mid (j • h)).1 ≤ b.1 ∧ Estimates e 𝓢 ((twists n s.D (t • g) (0, ρ.row (-(r + 2) + j)) + 0) ∘ π.link.fst)
      (Far.kernel 𝓢 p) (Y .main) (Y .sub) Z' (M.row (L.fits.mid (j • h))) (M.row b))
    (fair : ∀ j ∈ Icc 2 (2 * r + 2 : ℤ), koszulHomologyLength₃ (ρ.axes am) M.mod.ground (j • L.fits.mid h) ≤ η ∧ len (M.mod.obj (j • L.fits.mid h)) ≤ m)
    (dead : ∀ x ∈ L.kill, ActsByAnnihilator L.fits G (actingElements ψ W 𝐲) {x | W.hi ≤ W.lo.comap (ψ x)} x) : letI x := 4 * fault s ε e (2 * r + d + 4)
    IsSound L (L.fits.mid L.h - L.fits.mid h) σ ψ W 𝐲 r (share s * m + x) (share s * η + rayRowConstant d * x) := by
  have word := isWord_of_le (F := moved F ((-(r + 2) : ℤ) • L.fits.mid h)) big.1 narrow.ring
  have ranks ⦃x y⦄ (a : x ⟶ y) : (blur.corner undo s.b.off s.b.n).rank a = share s * M.rank a := blur.rank_corner undo s.b.off s.b.n a
  obtain ⟨c⟩ := codes_of_isWord u u' acts real blur undo same plain rel finds near (shifted ρ (-(r + 2)) (2 * r + d + 4) (by omega)) act
    (fun _ _ _ m => follows (by rwa [sub_sub_sub_cancel_right] at m)) each word le_rfl rfl rows 1
  refine IsUnder.sound (ρ := shifted ρ (-(r + 2)) (2 * r + d + 4) (by omega)) ⟨big, narrow.act, fun b _ _ _ m => narrow.comm b (by rwa [sub_sub_sub_cancel_right] at m), le, by omega, fun _ _ => congrFun narrow.row _, word, lo, big.sends, .refl⟩
    le_rfl axes c am (fun j m => ?_) dead
  rw [defect_eq_mul_of_rank_eq_mul ranks, len_of_ranks ranks]; exact (fair j m).imp (mul_le_mul_of_nonneg_left · (share s).2) (mul_le_mul_of_nonneg_left · (share s).2)

end FormsAsCovers.Summit.Far.Wide
