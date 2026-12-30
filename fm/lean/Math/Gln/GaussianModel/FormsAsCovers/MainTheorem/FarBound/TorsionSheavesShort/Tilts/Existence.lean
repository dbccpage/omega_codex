import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.PathExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryContraction.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryContraction.ConcaveApproximation

namespace FormsAsCovers.Summit.Far.Short
open Main Fibres Joint

variable {G : Given} {C : Choices G} {P : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} (w : FactorWithLines C.pr C.total X) (mid : P → P)

inductive IsTilted : Prop
  | mk {P₀ α ι : Type} [Grand.Limit.Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d₀} [NeZero d₀] {X₀ : Summit.Model P₀ d₀} {turn : (α → _) → P → P}
    (tilts : HasTilts ι X₀ turn w mid) (card : w.spare.length + w.l.length = Fintype.card ι)

variable {w mid}

theorem HasWaysAtPoints.isTilted (h : HasWaysAtPoints w mid) (whole : IsWhole w mid) (raws : HasUnnormalisedClasses C) (weak : X.NearlyContainsPolytopes ∧ ∀ p, X.weak (mid p) ≤ X.weak p) (two : 2 ≤ d) : IsTilted w mid := by
  obtain @⟨_, _, ι, _, _, _, _, _, _, _, X₀, turn, ways, card⟩ := h
  obtain ⟨⟨u, tilts⟩, U, p, cases⟩ := And.intro (exists_tiltsAt ι X₀ turn w mid (goodPrime C.classes) two) (whole.exists_cases raws (goodPrime_spec C.classes).1 weak.1 weak.2)
  have pos : 0 < Lift.huge d ^ 2 := pow_pos Lift.huge_pos 2
  refine ⟨⟨u, U, p, fun N => (tilts N).mono fun K ⟨N', one, c, c0, tilts⟩ => ⟨N', one, c, c0, .of_forall fun M =>
    (cases _ (inv_pos.2 pos)).mono (B := (TiltsAt ι X₀ turn w mid u · N K N' c M)) fun U s ρ pick a a0 cheap => ?_⟩⟩, card⟩
  have := tilts M U s ρ pick _ (mul_nonneg (inv_pos.2 pos).le a0) (fun x real => .of_forall (ways s ρ pick x real)) cheap
  rwa [mul_inv_cancel_left₀ pos.ne'] at this

variable (G) in
theorem tilts : OnFour G fun _ _ _ _ _ _ w mid => IsTilted w mid := by
  filter_upwards [ways G, weak_mid G, eventually_hasUnnormalisedClasses] with C ways weak raws _
  have two {d : ℕ} [NeZero d] : 2 ≤ d + 1 := Nat.succ_le_succ (NeZero.pos d)
  exact ⟨fun a => ⟨(ways.1 a).1.isTilted (isWhole_shortWing C a) raws (weak.1 a).1 two, (ways.1 a).2.isTilted (isWhole_level_level C a) raws (weak.1 a).2 two⟩,
    fun a => ⟨(ways.2 a).1.isTilted (isWhole_shortWings C a) raws (weak.2 a).1 two, (ways.2 a).2.isTilted (isWhole_wings C a) raws (weak.2 a).2 two⟩⟩

end FormsAsCovers.Summit.Far.Short
