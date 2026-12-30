import Gln.GaussianModel.FiniteCovers.Assembly.CuspForms
import Gln.GaussianModel.FiniteCovers.Assembly.Purity.FiniteImage
import Gln.GaussianModel.FiniteCovers.Assembly.Purity.PurityTheorem
import Gln.GaussianModel.FiniteCovers.Diffusion.Covers
import Gln.GaussianModel.FiniteCovers.Rigidity.Statement
import Gln.GaussianModel.FiniteCovers.CuspForms.Frobenius
import Gln.GaussianModel.FiniteCovers.CuspForms.InfinitesimalCharacter
import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.ClassicalAdelicCorrespondence

namespace FiniteCoverTheory.Main
open Statement

theorem setting : Covers.Setting := Join.setting

theorem stage_exists : Always fun Z N _ => ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Sheaves L) (_ : GaussianFoundations.Places L) (S : Stage L Z),
    LanglandsGroupTheory.IsMorphism S.E.toCover N (.id Z) := fun _ _ _ _ _ _ _ h abs _ =>
  have ⟨L, _, _, _, S, _, m, _⟩ := Join.exists_stage h abs; ⟨L, _, _, _, S, m⟩

theorem frobenius_exists : FrobeniusExists := Forms.frobenius_exists

theorem classical_to_adelic_eigenforms : AutomorphicFormDictionary := Rational.dictionary

theorem examples : Examples := Rational.examples

theorem coversHaveVanishingQuadraticPart : NoCoverHasDiffusion := covers_have_vanishing_quadratic_part

theorem purity : Covers.Purity := Join.purity

theorem no_legs : Covers.NoLegs := Join.noLegs

theorem no_flow : Covers.NoFlow := Join.noFlow

theorem generation : Covers.Generation := Join.generation

theorem finite_groups : FiniteGroups := Join.finiteGroups no_legs

end FiniteCoverTheory.Main
