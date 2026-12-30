import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Main
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Ample
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Main
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Main
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Main
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Continuity
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Faltings
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Immersion
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.LargeDerivatives
import Gln.AnabelianGeometry.TeichmullerForms.Theta.PeriodMapFunctionals
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms

theorem spectralDecomposition_of_library [Rigidity.RiemannExistence] (faltings : AbelianUniformBounds.LatticeUniformBounds)
    (orbits : Hecke.OrbitInputs) : SpectralDecomposition := by
  refine Rigidity.spectralDecomposition_of fun g p P hg hp hP => ?_
  have := Fact.mk hp
  have hF (n : ℕ) := Siegel.Galois.faltings_of_lattices p (Fin n) (Fin n) faltings
  have hθ : Hecke.ThetaInputs p := ⟨fun _ => Siegel.transformation _ _, fun _ => Siegel.uniqueness _ _,
    fun _ => Siegel.immersion _ _, fun _ => Siegel.continuity _ _⟩
  exact Moduli.eventually_evaluationsSpan hg hP (Rigidity.MochizukiProPIsomorphism.holds p) (Moduli.canonicalIsAmple hθ)
    (Transfer.transferTheorem p)
    (fun _ => ⟨hθ.transformation, hθ.uniqueness, hθ.continuity, hF, fun A => A.evaluationsSpan,
      fun A => Siegel.largeDerivatives A⟩)
    (Prym.hasPrymLevels hg hP) (Hecke.hasBaseLevels orbits hF hg hP)

end MainClauses.AnabelianReciprocity.Forms
