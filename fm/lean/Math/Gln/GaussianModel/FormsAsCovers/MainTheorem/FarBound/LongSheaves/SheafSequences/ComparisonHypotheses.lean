import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.PathExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryContraction.ConcaveApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.BothFactors

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Main Fibres Joint
open Grand.Limit (Divisors)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d}

inductive IsReady (w : FactorWithLines C.pr C.total X) : Prop
  | mk {P₀ α ι : Type} [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] [Nonempty ι] {d₀} [NeZero d₀] {X₀ : Summit.Model P₀ d₀} {turn : (α → _) → P → P}
    (f : Line.Product ι X₀ X) [f.IsPerfect] (ways : Far.Steady.HasWays turn w f) (card : w.spare.length + w.l.length = Fintype.card ι)
    (lines : ∀ υ, υ ∈ w.l.map (fun x q => (x.1 q).2) ++ w.spare ↔ ∃ i, f.υ i = υ) (sound : IsSound w) (whole : Short.IsWhole w (Short.middle f)) (raws : Short.HasUnnormalisedClasses C)
    (inscribes : X.NearlyContainsPolytopes) (low : (C.T.innerBase C.target.square.full).size ∘ w.σ ∈ X.lows (pencils w)) (two : 2 ≤ d)

variable (G) in
set_option maxHeartbeats 1600000 in
theorem ready : EventuallyOnAllWings G fun _ _ _ _ _ _ w => IsReady w := by
  filter_upwards [Far.Steady.eventually_stock G, eventuallyOnAllWings_isSound (G := G), Short.weak_mid G, Short.eventually_hasUnnormalisedClasses, WingBlurStep.eventually_isLowBase] with C ⟨A, reach, key⟩ sound weak raws low _
  have := Divisors.nonempty C.T.P; have := nonempty_places C.square
  have two {d : ℕ} [NeZero d] : 2 ≤ d + 1 := Nat.succ_le_succ (NeZero.pos d)
  obtain ⟨_, -, K, -⟩ := key ∅ (Set.empty_subset _) Set.finite_empty
  refine ⟨fun a => ?_, fun a => ?_⟩
  · exact ⟨(Line.Product.refl C.total).line.line, Far.Steady.hasWays (fun p => ⟨((p, 0), 0), rfl⟩) reach fun F x y => (key F x y).imp fun _ => .imp_right fun k =>
      ⟨k.choose.doubleLineProduct, k.choose_spec.some.singleFactorScalars, k.choose.kernel_serves_of_hasGrids a, (Seeded.multiplies k.choose).1.2, rfl, rfl⟩, rfl, fun _ => (K.kernel_serves_of_hasGrids a).lines ..,
      sound.1 a, Short.isWhole_level_level C a, raws, (weak.1 a).2.1, low.mem (sound.1 a), two⟩
  exact ⟨(Line.Product.refl C.square).line.line.line.line, Far.Steady.hasWays (fun p => ⟨((((Twin.diag _ p, 0), 0), 0), 0), rfl⟩) reach fun F x y => (key F x y).imp fun _ => .imp_right fun k =>
    ⟨k.choose.wings, k.choose_spec.some.wings, k.choose.serves_wings a, (Seeded.multiplies k.choose).2.2, rfl, rfl⟩, rfl, fun _ => (K.serves_wings a).lines ..,
    sound.2 a, Short.isWhole_wings C a, raws, (weak.2 a).2.1, low.mem (sound.2 a), two⟩

end FormsAsCovers.Summit.Far.Long
