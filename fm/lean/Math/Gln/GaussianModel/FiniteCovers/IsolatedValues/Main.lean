import Gln.GaussianModel.FiniteCovers.IsolatedValues.PrimePowers
import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.Main
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Main
import Gln.GaussianModel.FiniteCovers.Square.GaussianModel

namespace FiniteCoverTheory
open GaussianFoundations Filter Isolation

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z]

theorem Isolation.Scene.rules {P : Plane L Z} (S : Scene P) : ∀ᶠ C in atTop, ∀ M, Rules P.toLocal S.f S.a (S.strength M) C := by
  filter_upwards [eventually_ge_atTop 2, S.lemma71, S.proposition74, S.proposition75, S.proposition81, S.proposition81Long] with C two a b c d e M
  exact ⟨two, a M, b M, c M, d M, e M⟩

namespace Plane
variable (P : Plane L Z) (noDiffusion : HasNoDiffusionPart P.energy P.ι) {R : Rep Z} (algebraic : R.IsAlgebraic P.ι) (cheap : R.a ≠ 0 → LegsAreBounded P)
include noDiffusion algebraic cheap

theorem exists_scene (φ : ℂ →ₗ[ℝ] ℝ) (ne : (fun z => φ (R.tr z)) ≠ 0) : ∃ S : Scene P, S.a = R.a ∧ S.f = fun z => φ (R.tr z) := by
  obtain ⟨F, a, f, p⟩ := exists_coef algebraic φ ne
  obtain ⟨G, d⟩ := P.exists_gauss P.countable_sites
  exact ⟨⟨F, G, d, noDiffusion, p, fun n => cheap (a ▸ n) G F d p⟩, a, f⟩

theorem hasRules : R.HasRules P.toLocal := fun φ ne => by
  obtain ⟨S, a, f⟩ := P.exists_scene noDiffusion algebraic cheap φ ne
  obtain ⟨C, h⟩ := S.rules.exists
  exact ⟨_, C, a ▸ f ▸ h fun _ => Classical.arbitrary _⟩

end Plane
end FiniteCoverTheory
