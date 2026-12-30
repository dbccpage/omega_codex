import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Filter

theorem eventually_natCast_notMem (K : Type) [Field K] [NumberField K] (p : ℕ) [h : Fact p.Prime] :
    ∀ᶠ v : Place K in cofinite, (p : 𝓞 K) ∉ v.asIdeal := by
  have hp : Ideal.span {(p : 𝓞 K)} ≠ 0 := by simpa using h.out.ne_zero
  exact (Ideal.finite_factors hp).subset fun v hv => by simpa using hv

theorem curveOfAbelian_of (layers : Step.LayersExist) (density : Step.Density)
    (pure : Step.AbelianPure) (companion : Step.AbelianCompanion)
    (good : Step.GoodReduction) (curve : Step.CurveOfLayers) : Step.CurveOfAbelian := by
  intro K _ _ X p _ hX hp hD
  have hY (Y : X.Level) : Y.goodPlaces.HasDirichletDensity 1 := by
    obtain ⟨V⟩ := (layers K X hX).2 Y p
    refine density.dirichlet K Y.L _ _ hD ?_
    filter_upwards [good K X hX Y p V, pure _ _ _ _ (hp Y V)] with w h h' hw using h hw h'.1
  refine curve K X hX (fun ℓ _ Y V' => ?_) hY
  obtain ⟨V⟩ := (layers K X hX).2 Y p
  refine companion _ _ _ _ _ _ _ _ (hp Y V) (hY Y) ?_
  filter_upwards [eventually_natCast_notMem Y.L p, eventually_natCast_notMem Y.L ℓ]
    with w h h' ⟨P, _, hP⟩ using ⟨P, (hP p V h).2, (hP ℓ V' h').2⟩

theorem localToGlobal_of (density : Step.Density) (weil : Step.AbelianOfWeil)
    (good : Step.GoodReduction) (curve : Step.CurveOfAbelian) : LocalToGlobal := by
  intro K _ _ X p _ hX hD hp
  refine curve K X p hX (fun Y V => ?_) (density.dirichlet_of_natural K _ hD)
  refine weil _ _ _ _ Y.goodPlaces (hp Y V) (density.natural K Y.L _ _ hD ?_) ?_
  · filter_upwards [good K X hX Y p V, hp Y V] with w h h' hw using h hw h'
  · filter_upwards [eventually_natCast_notMem Y.L p] with w h ⟨P, hW, hP⟩
      using ⟨P, hW, (hP p V h).2⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
