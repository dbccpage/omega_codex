import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.ModelComplete

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
open CategoryTheory AlgebraicGeometry Model

theorem Model.geometricallyConnected_of_geometricallyIntegral {X Y : Scheme.{0}} (f : X ⟶ Y)
    [h : GeometricallyIntegral f] : GeometricallyConnected f :=
  ⟨fun _ _ y _ fst snd e ↦ have := h.1 y fst snd e; inferInstance⟩

theorem curveOfField : CurveOfField := by
  intro k _ _ D
  have := IntermediateField.essFiniteType_iff.2 D.fg
  obtain ⟨X, f, η, H, _⟩ := exists_isNormalModel k D.F D.trdeg
  have hZ : IsClosed (⋃ v ∈ D.cusps \ {⊤}, {x | IsCentre η v x}) := by
    refine (D.finite.subset fun _ ↦ And.left).isClosed_biUnion fun v hv ↦ ?_
    obtain e | ⟨x, e⟩ := Set.Subsingleton.eq_empty_or_singleton (s := {x | IsCentre η v x})
      fun _ hx _ hy ↦ IsCentre.unique f hx hy
    · exact e ▸ isClosed_empty
    · exact e ▸ H.isClosed_singleton hv.2 (e.ge rfl)
  obtain ⟨U, hU⟩ : ∃ U : X.Opens, ∀ x, x ∈ Set.range U.ι ↔ ∀ v ∈ D.cusps, v ≠ ⊤ → ¬ IsCentre η v x :=
    ⟨⟨_, hZ.isOpen_compl⟩, by simp⟩
  obtain ⟨ζ, rfl⟩ := exists_lift_of_centre_mem U.ι ((hU _).2 fun _ _ ↦ H.not_isCentre)
  have := H.smooth
  have := H.isReduced
  have := H.isDominant
  have := H.isPreimmersion
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have hζ := IsDominant.of_comp_of_isOpenImmersion ζ U.ι
  have hf := (Category.assoc _ _ _).symm.trans H.comp_eq
  have := geometricallyIntegral_of_isDominant D.constants (U.ι ≫ f) ζ hf
  have hcusps (v : ValuationSubring D.F) (hv : v ≠ ⊤) (hk : ∀ c, algebraMap k D.F c ∈ v) :
      v ∉ D.cusps ↔ ∃ g, specMap v.subtype ≫ g = ζ := by
    constructor
    · intro h
      obtain ⟨_, g, hg, rfl⟩ := H.exists_isCentre hk
      obtain ⟨l, rfl⟩ := exists_lift_of_centre_mem U.ι (g := g)
        ((hU _).2 fun w hw _ e ↦ h (H.eq_of_isCentre e ⟨g, hg, rfl⟩ ▸ hw))
      exact ⟨l, by rwa [← Category.assoc, cancel_mono] at hg⟩
    · rintro ⟨g, hg⟩ h
      exact (hU _).1 ⟨centre g, rfl⟩ v h hv ⟨g ≫ U.ι, by rw [reassoc_of% hg], rfl⟩
  exact ⟨Over.mk (U.ι ≫ f),
    ⟨smoothOfRelativeDimension_comp 0 1 U.ι f, inferInstanceAs (IsSeparated (U.ι ≫ f)),
      inferInstanceAs (QuasiCompact (U.ι ≫ f)),
      geometricallyConnected_of_geometricallyIntegral (U.ι ≫ f)⟩,
    ⟨ζ, hf, IsPreimmersion.of_comp ζ U.ι, hζ, hcusps⟩⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
