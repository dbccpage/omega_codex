import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalDefs
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FormsDefs
import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open NumberField Filter

def CurveAtWeights : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime],
    X.IsClosedSurface → X.Abelian p → ∀ᶠ v : Place K in cofinite,
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : AlgebraicClosure K →+* PadicAlgCl ℓ), ℓ ≠ 2 →
        (ℓ : 𝓞 K) ∈ v.asIdeal → Induces ι v → LocalWeights X ι) → v ∈ X.curvePlaces

theorem curveAtWeights_of (either : ∀ (ℓ : ℕ) [Fact ℓ.Prime], AbsoluteGrothendieck.CharacterOnH2FromWeights.SmoothXorGraphFromWeights ℓ)
    (basics : LocalBasics) (smooth : CurveOfSmooth) (nodal : FinitelyManyNodal)
    (pure : Step.AbelianPure) : CurveAtWeights := by
  rintro K _ _ X p _ ⟨g, hg, hX⟩ hp
  filter_upwards [nodal K X p g hg hX fun Y V => pure _ _ _ _ (hp Y V),
    eventually_natCast_notMem K 2] with v hv h2 hW
  obtain ⟨ℓ, _, ι, hℓ, hι⟩ := basics.embedding K v
  have odd : ℓ ≠ 2 := fun h => h2 (h ▸ hℓ)
  have := basics.compact K X ℓ ι
  obtain ⟨α, β, hB⟩ := basics.surface K X ℓ ι g hg hX
  obtain ⟨hW, h1⟩ := hW ℓ ι odd hℓ hι
  rcases either ℓ odd _ _ (localProj X ι) g α β hB hW h1 with h | h
  · exact smooth K X ℓ ι v g hg hX odd hι h.1
  · exact (hv ℓ ι odd hι h.1).elim

theorem curveOfWeights_of (density : Step.Density) (curve : Step.CurveOfAbelian)
    (fillings : CurveOfFillings) (inherit : FillingsInherit) (places : CurveAtWeights)
    (weights : LocalOfWeights) : Step.CurveOfWeights := by
  intro K _ _ X p _ hX hp hD
  refine fillings K X hX fun Y X' F hX' => ?_
  have I := inherit K X hX Y X' F
  refine curve _ X' p hX'.isHyperbolic (I.abelian p hp) (density.dirichlet K Y.L _ _ hD ?_)
  filter_upwards [places _ X' p hX' (I.abelian p hp)] with w h hw
  exact h fun ℓ _ ι _ _ hι => weights _ X' ℓ ι w hX' hι (I.weights w hw)

theorem curveOfAbelianPrimes_of (density : Step.Density) (curve : Step.CurveOfAbelian)
    (curves : Step.AbelianFromCurves) (basics : LocalBasics) (fillings : CurveOfFillings)
    (inherit : FillingsInherit) (places : CurveAtWeights) (weights : LocalOfCurves) :
    CurveOfAbelianPrimes := by
  intro K _ _ X hX hD
  obtain ⟨v, hv⟩ : {v : Place K | ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 K) ∈ v.asIdeal →
      X.Abelian ℓ}.Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun h => ?_
    rw [h] at hD
    exact one_ne_zero (tendsto_nhds_unique hD NumberField.Set.hasDirichletDensity_empty)
  obtain ⟨p, _, -, hp, -⟩ := basics.embedding K v
  refine fillings K X hX fun Y X' F hX' => ?_
  have I := inherit K X hX Y X' F
  have hp := I.abelian p (hv p hp)
  refine curve _ X' p hX'.isHyperbolic hp (density.dirichlet K Y.L _ _ hD ?_)
  filter_upwards [places _ X' p hX' hp] with w h ⟨u, hu, hwu⟩
  refine h fun ℓ _ ι odd hℓ _ => weights _ X' ℓ ι hX' odd fun Z V => curves _ _ _ _ ?_
  refine I.abelian ℓ (hu ℓ ?_) Z V
  rwa [Ideal.mem_of_liesOver w.asIdeal u.asIdeal, map_natCast]

theorem weightsOfCurve_of (compatible : Step.CompatibleOfCurve) (forms : FormsOfCurve)
    (both : BothWeights) : Step.WeightsOfCurve := by
  intro K _ _ X hX M v ℓ _ Y V ι _ hN
  refine both _ ℓ _ V.ρ ι hN ?_ (forms K X hX M ℓ Y V ι)
  filter_upwards [compatible K X hX M Y, eventually_natCast_notMem Y.L ℓ] with w ⟨P, hW, hP⟩ h
    using ⟨P, hW, (hP ℓ V h).2⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
