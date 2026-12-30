import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Algebra.FinitePlaces
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.BoundaryPlaces

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.Limit NumberField Filter FormsAsCovers.Tests.Global
open _root_.FormsAsCovers.Graph

variable {n m : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type}

structure IsSharp [Divisors P] [HasField m] [IsPrincipalIdealRing (𝓞 (Fld m))] (Ω : Set P) (c : P → Chain n) (d : P → Chain m) : Prop where
  chains : IsChains c
  dets : IsChains d
  finite : ∀ p ∈ Ω, Graph.IsFinite (c p) ∧ Graph.IsFinite (d p)
  tropical : ∀ p ∈ Ω, Tube.Tropical (c p) (graph (d p))
  whole (p : P) : Bars.Whole (c p)
  lower : ∃ a : GL (Fin n) ℚ, (∀ i j, Bars.block i ≠ Bars.block j → a i j = 0) ∧ ∀ g (ψ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → 0 ≤ ψ →
    0 < ψ (-RamanujanBound.Change.detPos g) → ∃ ε > 0, ∃ R, ∀ p ∈ Ω, ∀ x, Bars.Long ((𝔸.ratGL a * resGL n g) • c p) ε 2 x → x ≤ R * band (d p) ψ

variable [NeZero n]

theorem IsSharp.exists_charts [Divisors P] [HasField m] [IsPrincipalIdealRing (𝓞 (Fld m))] {Ω : Set P} {c : P → Chain n} {d : P → Chain m} (h : IsSharp Ω c d) (two : 2 ≤ frank n)
    (N : ℕ) [NeZero N] {r : ℝ} (pos : 0 < r) : ∃ K : Charts Ω c (fun p => graph (d p)) N, max K.δ K.ε ≤ r :=
  have ⟨K, l⟩ := Tests.Global.exists_charts (N := N) ⟨h.1.2, h.1.3⟩ two (fun p _ => h.1.1 p) (h.finite · · |>.1.1) h.tropical pos
  FinitePlaceVanishing.exists_small K pos l

variable [IsGauss (Fld n)]

variable (P) in
structure BothSharp [PairPlaces n P] : Prop where
  direct : IsSharp (finitePlaces P) (fun p => (pair p).chain) fun p => (pair p).det
  mirror : IsSharp (finitePlaces P) (fun p => (pair p).chain.fieldMirror) fun p => (pair p).det.fieldMirror

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {J : Joined L n} (two : 2 ≤ frank n)
include two

theorem exists_bothSharp_of [I : PairPlaces n P] {S} (r : Realises P J.numbers S) (le : S ⊆ whole n) :
    ∃ S' ⊆ S, ∃ (Q : Type) (_ : PairPlaces n Q), Realises Q J.numbers S' ∧ BothSharp Q := by
  obtain ⟨U, a, x⟩ := exists_isLocal P two (.of_forall fun p => (le (r.mem p)).2)
  obtain ⟨V, b, y⟩ : ∃ V ∈ almost P, IsLocal {p ∈ V | (I.pair p).chain.fieldMirror.z = 0} (fun p => (I.pair p).chain.fieldMirror) fun p => (I.pair p).det.fieldMirror :=
    have w (p) := whole_fmirror (le (r.mem p)).2
    let _ := reflected I
    exists_isLocal P two (.of_forall w)
  obtain ⟨Q, _, k⟩ := J.sized.exists_places (r.lives (T := pair '' (U ∩ V)) (mem_of_superset (inter_mem a b) (Set.subset_preimage_image ..)))
  choose f mem e using k.mem
  have s (q : Q) : pair q ∈ S := e q ▸ r.mem _
  have fin (q) (m : q ∈ finitePlaces Q) := And.intro m.out ((pair q).isFinite_det.2 m)
  refine ⟨_, Set.image_subset_iff.2 fun p _ => r.mem p, Q, _, k,
    ⟨PairPlaces.chains Q, PairPlaces.dets Q, fin, fun q _ => (le (s q)).1, fun q => (le (s q)).2, _, (Lower.squares n).block, fun g ψ a b c d => ?_⟩,
    isChains_fmirror (PairPlaces.chains Q), isChains_fmirror (PairPlaces.dets Q), fun q m => (fin q m).imp isFinite_fmirror.2 isFinite_fmirror.2,
    fun q _ => tropical_fmirror (pair q).det_fixed (le (s q)).1, fun q => whole_fmirror (le (s q)).2, _, (Lower.squares n).block, fun g ψ a b c d => ?_⟩
  · obtain ⟨ε, p, R, l⟩ := x g ψ a b c d
    exact ⟨ε, p, R, fun q m => e q ▸ l (f q) ⟨(mem q).1, e q ▸ m.1⟩⟩
  · obtain ⟨ε, p, R, l⟩ := y g ψ a b c d
    exact ⟨ε, p, R, fun q m => e q ▸ l (f q) ⟨(mem q).2, e q ▸ (isFinite_fmirror.2 m).1⟩⟩

variable (J) in
theorem exists_bothSharp : ∃ S ⊆ whole n, ∃ (P : Type) (_ : PairPlaces n P), Realises P J.numbers S ∧ BothSharp P :=
  have ⟨_, _, r⟩ := (J.equation_whole two).2
  exists_bothSharp_of two r le_rfl

end FormsAsCovers.Boundary.Long.Mirror
