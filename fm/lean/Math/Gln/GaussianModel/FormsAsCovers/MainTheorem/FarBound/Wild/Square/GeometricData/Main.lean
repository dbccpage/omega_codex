import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.GeometricData.TotalSpaceData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetRelations.InscribedOutlines

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Robustness Robustness.Polytopes Counted Diagonal.True OpHom
open Grand.Variety (emb late)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Kept (port exponents Outline)
open Robustness.Whole (Charts)
open scoped Pointwise Grand.Volume
open FormsAsCovers.Graph (Meets IsGauss)
open NumberField Total

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝓖 : Grand.Setting L n}

structure Lower.HasGroupFactorsBase {P P₀ ι : Type} [Divisors P] [Divisors P₀] [Fintype ι] {d} {X : Summit.Model P d} {c : Polytopes.Ready L n} (D : Lower ι c X) (Λ : Subgroup (Special n))
    (χ : P₀ → Chain n) (pr : ι → P → P₀) {turn : (ι → Special n) → P → P} (R : Footed 𝓖 X turn) : Prop where
  inscribed : D.IsInscribed
  labels : D.labels = Λ
  hodge (i j) : c.Θ.Q D.χ j ∘ D.pr i = c.Θ.Q χ j ∘ pr i
  size (i) : majorant ∘ D.pr i = majorant ∘ pr i
  base (p : ∀ (𝓖 : Grand.Setting L n) (turn : (ι → Special n) → P → P), Footed 𝓖 X turn → Prop) : p _ _ R → p _ _ D.footed

def HasBasis {P P₀ ι : Type} [Divisors P] [Divisors P₀] [Fintype ι] {d} [NeZero d] {X₁ : Summit.Model P d} (X : Summit.Model P d) (i : ι) (r : P → ℝ) (Λ : Subgroup (Special n))
    (χ : P₀ → Chain n) (pr : ι → P → P₀) {turn : (ι → Special n) → P → P} (R : Footed 𝓖 X₁ turn) : Prop :=
  ∃ (c : Polytopes.Ready L n) (slower : Charts X) (D : Lower ι c slower.model) (R' : Footed 𝓖 slower.model turn),
    Nonempty (Basis c i X slower D r) ∧ D.HasGroupFactorsBase Λ χ pr R' ∧ slower.model = X₁ ∧ HEq R R'

theorem Suits.model_eq {P : Type} {d} [Meets d P] {W : Counted P} (A B : W.Atlas) : ∃ s : Suits A.places B, s.places.model = B.model := ⟨⟨B.places.dense, B.places.vol_eq⟩, rfl⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S}

set_option maxHeartbeats 1000000 in
theorem exists_bases (full : T.IsFull) (gen : Powers.HasGenerators S.F.consts) {Γ : Set (Special n)} (count : Γ.Countable) :
    ∃ (Λ : Subgroup (Special n)) (E : Set (Exponent n)), Countable Λ ∧ Countable E ∧ ∀ {P' P ι : Type} {d} [Meets d P'] [Divisors P] [Fintype ι] {W' : Counted P'}
      {H' : W'.Fibres 𝓖 ι} {B₀ : W'.Atlas} {Y : B₀.Places P} {turn} {N : Power (W := T.counted) full.fibres H' Y turn} {C R G r}, IsReady N C R G r → R.Γ ⊆ Γ →
      N.total.model.NearlyContainsPolytopes → Kept.IsEven H' B₀ → (∀ i m (φ : (N.total.piece m).V), (N.f i).exp φ ∈ (B₀.piece m).V) →
      (∀ (ψ : E) (i), ∀ᶠ m in atTop, (port H' i).exp ψ.1 ∈ (B₀.piece m).V) → ∀ i, ∀ᶠ B in W'.aligned, ∀ s : Suits Y B,
        HasBasis s.places.model i (r i) Λ (T.place · |>.1.chain) N.pr R := by
  obtain ⟨⟨C⟩, Λ, E, few, small, later⟩ := And.intro (nonempty_small gen full) (exists_averaging_of_slow_atlas full countable_empty countable_empty count)
  refine ⟨Λ, E, few, small, ?_⟩
  intro P' P ι d _ _ _ W' H' B₀ Y turn N C' R G r ready le inscribes even maps has
  obtain ⟨c, rfl, -, -, later⟩ := later G.E G.𝓡 G.count fun ψ m => (ready.slow.mem_iff ψ).2 (Whole.eventually_exponent.2 <| has ⟨ψ, m⟩ ·)
  obtain ⟨e⟩ := Source.Has.nonempty_embedding (W := T.source) (𝓖 := c.𝓖) (T.source.has (some true)) c.M T.rank (c.Θ.mem 0)
  refine fun i => (ready.eventually_basis (isTotal full) (later _ le) (isBlurred c full C e) (welcomes c full C e) i).mono fun B h s => ?_
  obtain ⟨_, _, _, h⟩ := h s
  exact ⟨c, s.charts, _, R, h, ⟨N.inscribed inscribes even i (maps i) .., rfl, fun _ _ => rfl, fun _ => rfl, fun _ => id⟩, rfl, .rfl⟩

end FormsAsCovers.Summit.Far.Halves
