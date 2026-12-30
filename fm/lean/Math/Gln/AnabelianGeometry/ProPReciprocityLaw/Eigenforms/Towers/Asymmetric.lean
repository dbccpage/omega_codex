import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AsymmetricStatement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.Quotients

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms
open CategoryTheory AlgebraicGeometry Tower Towers

theorem Towers.isLimit_of_produces {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime]
    {ι : PadicAlgCl p ≃+* ℂ} {ρ : FullRepresentation p g (galoisGroup K)} {T : FormTower ι ρ}
    {C : Over (Spec (.of K))} {Φ : GaloisAction K p g} (h : Produces T C) (hC : IsGroupOf p Φ.toLaw C) :
    Φ.IsLimit T := by
  obtain ⟨Φ', hC', ⟨c⟩⟩ := h
  obtain ⟨u, hu, proj⟩ := exists_bijective_of_iso hC hC' (.refl C)
  exact ⟨fun k => ⟨(c.toLevel k).hom.comp u, (c.toLevel k).surjective.comp hu.2,
    fun y => ((c.toLevel k).proj_hom (u y)).trans (proj y)⟩, fun k y => c.compatible k (u y)⟩

theorem asymmetricEigenformsAreCurves_of_normalised (bijection : EigenformsAreCurves) (matching : ExactMatchingTheorem)
    (towers : ExactTowerTheorem) : AsymmetricEigenformsAreCurves := by
  intro K _ _ p g _ ι ρ hg hp hρ
  have normalised (T : FormTower ι ρ) (hT : T.IsAsymmetric) := (matching K p g ι ρ T hg hp hρ hT).1
  have limit (T : FormTower ι ρ) := ((towers K p g ι ρ hg hp hρ).1 T).2
  obtain ⟨curve, tower, injective⟩ := bijection K p g ι ρ (by omega) hp hρ
  refine ⟨fun T hT => ?_, fun C ⟨Φ, hC, lies, hΦ⟩ => ?_,
    fun T T' C C' hT hT' => injective T T' C C' (normalised T hT) (normalised T' hT')⟩
  · obtain ⟨C, ⟨Φ, hC, lies⟩, h⟩ := curve T (normalised T hT)
    exact ⟨C, ⟨Φ, hC, lies, (limit T Φ (isLimit_of_produces h hC)).2 hT⟩, h⟩
  · obtain ⟨T, -, h⟩ := tower C ⟨Φ, hC, lies⟩
    exact ⟨T, (limit T Φ (isLimit_of_produces h hC)).1 hΦ, h⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms
