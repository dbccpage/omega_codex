import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.Tubes
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Base.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.TemperedCuspForms
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.ReductionToExpansion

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

variable {P Q I : Type} [Fintype I] [Divisors P] [Divisors Q] {Y : Tests.Space P} {k N : ℕ} {y₀ : ℝ}

theorem fit_of_isAtlas_of_isNarrow {F : Norm.Fibre Y} {L : Polar.Labels k P} {A : Norm.Atlas k F} {κ Z} (h : L.IsAtlas A N κ y₀) (narrow : IsNarrow A Z) (above : F.H - Z ∈ Y.Convex) :
    Fit A y₀ := ⟨h.crude, fun i => (h.domain ▸ i).2.2.2, 12, fun _ i det _ => narrow.size above i det⟩

theorem Sound.isNear {F : Setup Y} {q Z τ V W D π K η μ} (s : Sound q (wider F) Z τ V W D π K) (hY : IsWhole Y) (rank : 2 ≤ k) (py : 0 < y₀) (one : y₀ ≤ 1)
    {A : I → Norm.Atlas k F.toFibre} {g : I → Capelli.Weights k} (tubed : IsFibreComponentAtlas (F := wider F) A τ V W π (g ·)) (slender : ∀ c, IsSlender (A c).At F.z τ V W y₀ η)
    (fit : ∀ c, Fit (A c) y₀) (narrow : ∀ c, IsNarrow (A c) Z.1) {L : Polar.Labels k P} {κ : I → _} (atlas : ∀ c, L.IsAtlas (A c) N (κ c) y₀)
    (cusp : ∀ c, Exact.Cuspidal N μ (g c)) (free : (∀ e k, Capelli.NonResonant (μ e) k) ∨ ∀ c, ResonantSeries.Mild (Polar.congruence k N) (g c)) :
    ∃ c > (0 : ℝ), ∃ B ζ, IsNear F τ W D (fun _ : Unit => c • Z.1) π K B ζ ∧ (Steps (wider F) Z W D π ζ ∧ IsPlain (k - 1) D π F.z ζ) ∧ ∃ m Φ, Pointwise m (wider F) Z τ V W π Φ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' rank
  have fixes (c) : ∀ γ ∈ (A c).Γ, Newton.Fixes γ (g c) := (atlas c).group ▸ (cusp c).fixes
  have shape (c) : ∃ w b, IsShape y₀ (A c) (g c) w b := free.elim ((fit c).exists_shape py (cusp c).character · (fixes c) ((atlas c).group ▸ (cusp c).decays))
    fun mild => ResonantSeries.exists_shape (atlas c) (fit c) py (fixes c) ((atlas c).group ▸ mild c)
  choose w shape using shape
  have pt := tubed.pointwise hY one s.div.2 s.toRapid slender fit narrow shape fun c _ => Tubes.hasForm_imaginary (F := wider F) (A := A c)
  obtain ⟨c, pc, B, ζ, steps, -, near⟩ := s.exists_steps pt
  exact ⟨c, pc, B, ζ, near, steps, _, _, pt⟩

theorem Pulls.divisor {S : Set P} {φ : P → Q} (h : Pulls S φ) {u} : IsDivisor u → IsDivisor (pull S φ u)
  | ⟨H, d⟩ => Near.Copy.isWhole.div.1 (h.dominates Near.Copy.isWhole (c := 1) (Z := H) (by simpa)).div

omit [Divisors P] [Divisors Q] in
theorem pull_mono {S : Set P} {φ : P → Q} : Monotone (pull S φ) := fun _ _ h _ => Set.indicator_le_indicator (h _)

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero n] {pr : P → Pair n} {S : Set P} {φ : P → Q} {c : Q → _}

set_option maxHeartbeats 1000000 in
theorem LiesOver.exists_isNear (h : LiesOver pr S φ c) (hY : IsWhole Y) {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n) {K t l ι}
    (bases : IsBases i K t l) (same : Tubes.Matches K ι) (U : Tests.Flat.IsUnits fun p => (pr p).chain) {y : ℝ} (py : 0 < y) (good : ∀ p, pr p ∈ Pole.good n y) :
    ∀ᶠ N in atTop, ∀ [NeZero N] {form μ}, Tests.Cusp.IsTame N form → (∀ x, ∃ f, Capelli.IsOrbit ι form x f ∧ Capelli.HasCharacter μ f) →
      (∀ D ∈ Capelli.envelope (frank n), ∃ ψ, Capelli.Takes ι D form ψ ∧ Grand.Cusp.Decays ψ) → IsAllowed ι μ form →
      ∀ᶠ j in atTop, ∀ᶠ ε in 𝓝[>] 0, ∃ δ > 0, ∃ d ≠ 0, ∀ᶠ M in atTop, ∀ {ψ W}, Base.IsStrict c ψ N d M W → (∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) → ψ ≤ 1 →
        ∃ τ, IsDivisor τ ∧ W ≤ τ ∧ ∀ {ψ' η}, ContDiff ℝ ∞ ψ' → ψ' ≤ ψ → (∀ σ, ψ' σ ≠ 0 → |σ| ≤ 2 * η ∧ ψ σ = 1) →
          ∃ V, Base.IsStrict c ψ' N d (M + 4) V ∧ V ≤ W ∧ ∀ D, IsDivisor D → 0 ≤ D → D ≤ V ⊔ 0 →
            ∃ (T : Near.Copy.Tubes j N d pr (pull S φ W) (pull S φ D) ε δ t l) (u : _), Tubes.IsTrue K T u ∧
              ∀ (f : Parts n δ) {χ}, (∀ σ, |σ| ≤ 2 * η → χ σ = 1) → (∀ i y, f.w i y ≠ 0 → n * dist y Tests.Flat.std ≤ min δ ε) →
                (∀ x ∈ frames n, HasSum (fun i => f.c i * push (mark N (f.h i).1) (f.w i) (span N x)) (Tests.Cusp.weight N form χ (span N x))) →
                ∀ s C L E, ∀ᶠ Z in large Q, ∀ᶠ H in large P, ∀ F : Setup Y, F.z = (fun p => (pr p).chain.z) → F.H = H → F.C = C →
                  ∃ a > (0 : ℝ), ∃ B ζ, IsNear F (pull S φ τ) (pull S φ W) (pull S φ D) (fun _ : Unit => a • pull S φ Z)
                    ((T.copies f hY s).patches (Tubes.polyOf u)) L B ζ ∧
                    (0 < L ∧ Wall.IsHalf (pull S φ W) (pull S φ D) E → Wall.HasWalls F (pull S φ τ) (pull S φ W) (pull S φ D) L ζ (a • pull S φ Z) E) ∧
                    IsPlain (frank n - 1) (pull S φ D) ((T.copies f hY s).patches (Tubes.polyOf u)) F.z ζ := by
  have : NeZero (frank n) := ⟨by omega⟩
  have R : Tubes.Planar K pr := ⟨⟨i, hi, bases.rot⟩, U, fun p => ((Pole.exists_isGood hi two py).choose_spec.2 _ (good p)).planar⟩
  obtain ⟨y₀, small, tubed, atlas, narrow, slender⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) ((R.exists_orbits same).and ((Tubes.eventually_atlas R.labels).and
    ((h.eventually_isNarrow hi two py good R.labels R.z_eq R.at_iff).and (h.eventually_isSlender hi two py good (K := K)))))).exists
  filter_upwards [Tubes.exists_true hi two bases U py good, eventually_ge_atTop 3] with N tubes three _ form μ tame orbit decays free
  obtain ⟨I, _, κ, g, orbit, cusp, tubed⟩ := tubed N three tame orbit decays
  replace free : _ ∨ ∀ c, ResonantSeries.Mild (Polar.congruence _ N) (g c) := Or.imp_right (fun k : IsTempered ι form => fun c => by
    obtain ⟨_, ⟨j, gauss⟩, _, fin, o⟩ := And.intro same.complex (And.intro same.gauss (orbit c))
    exact k.mild same.entry j gauss (NeZero.ne N) decays fin o) free
  filter_upwards [tubes] with j tubes
  filter_upwards [tubes, tubed] with ε ⟨δ, pδ, d, ne, M₀, _, tubes⟩ tubed
  have : NeZero d := ⟨ne⟩
  refine ⟨δ, pδ, d, ne, ?_⟩
  filter_upwards [eventually_ge_atTop M₀, Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (half_pos small.1)] with M big low ψ W strict near one
  obtain ⟨τ, dτ, -, top, slender⟩ := slender strict near one low
  refine ⟨τ, dτ, top, fun {ψ' η} smooth le inner => ?_⟩
  obtain ⟨V, sV, below, slender⟩ := slender smooth le inner
  have VW : V ≤ W := fun q => (le_add_of_nonneg_right (c q).z_nonneg).trans (below q)
  refine ⟨V, sV, VW, fun D dD pD lD => ?_⟩
  have dW : IsDivisor W := by simpa using strict.concave.isDivisor.neg
  have dV : IsDivisor (pull S φ V + fun p => (pr p).chain.z) :=
    hY.div.1 (add_mem (hY.div.2 (h.pulls.divisor (by simpa using sV.concave.isDivisor.neg))) (hY.div.2 (Near.Copy.convex_z U).isDivisor))
  have concavity : IsConvex (-pull S φ W) := (h.pulls _ strict.concave).congr fun p => by by_cases i : p ∈ S <;> simp [pull, i]
  obtain ⟨T, u, real⟩ := tubes _ (pull S φ D) concavity ((h.isQuarter strict near one).mono big) (h.pulls.divisor dD) (Set.indicator_nonneg fun _ _ => pD _) fun p => by
    by_cases i : p ∈ S <;> [simpa [pull, i] using lD.trans (sup_le_sup_right VW _) (φ p); simp [pull, i]]
  refine ⟨T, u, real, fun f χ flat support sum s C L E => ?_⟩
  filter_upwards [narrow, Polar.eventually_convex, h.pulls.eventually_cutoff hY (z := (c · |>.z)) (Near.Copy.convex_z ⟨h.chains.2, h.chains.3⟩).isDivisor dW dD (c · |>.z_nonneg) pD
    (lD.trans (sup_le_sup_right VW _))] with Z narrow cZ cutoff
  filter_upwards [narrow, atlas, tubed T real pδ f support sum, Polar.eventually_above (h.pulls _ cZ), eventually_sound T f hY U concavity (h.pulls.divisor dD)
    (Near.Copy.isWhole.div.1 (u _).2) (Near.Copy.isWhole.div.1 (u _).2) real.close.choose_spec real.thom s C L,
    eventually_imp_distrib_left.2 fun k : 0 < L ∧ Wall.IsHalf _ _ E => Wall.eventually_isWall T f hY U concavity (Near.Copy.isWhole.div.1 (u _).2)
      (Near.Copy.isWhole.div.1 (u _).2) real.close.choose_spec real.thom s C k.1 k.2] with H narrow atlas tubed above sound wall F ez eH eC
  have ez' : F.z = R.labels.z := ez.trans (funext R.z_eq).symm
  choose A isA using fun a => atlas F.toFibre hY ez' eH N three (κ a)
  replace above : F.H - pull S φ Z ∈ Y.Convex := (hY _).2 (eH ▸ above)
  replace narrow (a) := narrow F.toFibre hY ez' eH (isA a)
  replace slender (a) : IsSlender (A a).At F.z (pull S φ τ) (pull S φ V + fun p => (pr p).chain.z) (pull S φ W) y₀ η := by
    have move {p x} (on : (A a).At p x) (ne : detAt x ≠ 0) :
        ∃ y, (∃ κ, Polar.HasLabel K (Tube.view (pr p).chain 1) κ y) ∧ detAt x = detAt y ∧ ‖yAt x‖ = ‖yAt y‖ := by
      rw [(isA a).labels] at on
      obtain ⟨y, ⟨κ, on, -⟩, b, d, e, rfl⟩ := on
      exact ⟨y, (R.at_iff p y ne).1 ⟨κ, on⟩, Norm.Same.base (Γ := ⊤) ⟨1, trivial, b, d, e, by simp [Norm.translate]⟩⟩
    rw [ez]
    refine ⟨slender.1, slender.2, slender.3.imp ?_, slender.4.imp ?_⟩ <;> intro C h p x on ne <;> obtain ⟨y, on, e, e'⟩ := move on ne <;> rw [e] at ne ⊢ <;>
      exact e' ▸ h p y on ne
  obtain ⟨q, sound⟩ := sound (wider F) ez eH eC (Z := ⟨_, (hY _).2 (h.pulls _ cZ)⟩) ⟨hY.div.2 (h.pulls.divisor dτ), hY.div.2 dV⟩
    ⟨h.pull_z ▸ (Set.indicator_add' ..).ge.trans (pull_mono (S := S) (φ := φ) below), pull_mono top⟩
    (by rw [show (wider F).z = _ from ez, add_sub_cancel_right]; intro p; by_cases i : p ∈ S <;> [simpa [pull, i] using lD (φ p); simp [pull, i]])
    (cutoff.mono fun q k => k (wider F) _ (ez.trans h.pull_z.symm) rfl above)
  obtain ⟨a, pa, B, ζ, near, ⟨steps, plain⟩, _, _, pt⟩ := sound.isNear hY rank small.1 small.2.le (tubed hY (wider F) ez eH A s isA slender dV (h.pulls.divisor dW) flat) slender
    (fun a => fit_of_isAtlas_of_isNarrow (isA a) (narrow a) above) narrow isA cusp free
  exact ⟨a, pa, B, ζ, near, fun k => wall k F ez eH eC sound pt steps near pa, plain⟩

end FormsAsCovers.Infinity.True
