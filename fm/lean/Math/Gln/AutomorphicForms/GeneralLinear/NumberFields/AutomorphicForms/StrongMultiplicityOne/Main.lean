import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.InvariantMeasure
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Regularity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Vectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Classes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Twists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.HilbertSpace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Irreducibility
namespace GeneralLinearForms.MultOne
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem s_perp (hn : 0 < n) : St_perp k n := orthogonality_of_regularity hn (reg hn)
theorem bipolarKernelExistence_holds (hn : 0 < n) : BipolarKernelExistence k n := bipolarKernelExistence_of_regularity hn (reg hn) (s_perp hn)
theorem s_vecs (hn : 0 < n) : St_vecs k n := vcs hn (inv hn) (reg hn) (s_perp hn) (bipolarKernelExistence_holds hn)
theorem s_main (hn : 0 < n) : St_main k n := main hn (s_perp hn) (s_vecs hn) (cls hn (reg hn) (s_perp hn) (bipolarKernelExistence_holds hn))
theorem hilbertSpaceRealization (hn : 0 < n) : HilbertSpaceRealization₂ k n := hil hn (reg hn)

theorem multiplicityOne : End := fun k _ _ n hn =>
  have := Main.Top.s_Ra_adelesLocallyCompact k
  ⟨let ⟨μ, _, h, _⟩ := inv (k := k) hn; ⟨μ, (h μ).2 rfl, fun ν e => (h ν).1 e⟩, (s_main hn).2, irr hn (inv hn) (s_perp hn) (bipolarKernelExistence_holds hn) (s_vecs hn) (s_main hn) (hilbertSpaceRealization hn)⟩
end GeneralLinearForms.MultOne
