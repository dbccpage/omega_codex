import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobeniusExtension

noncomputable section

namespace PadicSections
namespace G

open ProfiniteFrobeniusOnConstants ProfiniteFrobeniusExtension

theorem constantDegreeSurjective_holds : PadicSections.G.ConstantDegreeSurjective := by
  intro p _ a
  obtain ⟨ψ, hψ⟩ := exists_psi p a
  let g : LL p →ₐ[PrimeRatFuncField p] LL p := { ψ with commutes' := psi_fix p a ψ hψ }
  let e : LL p ≃ₐ[PrimeRatFuncField p] LL p := AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  refine ⟨e, ?_⟩
  intro n c hc hn
  exact psi_deg p a ψ hψ c hc n hn

end G
end PadicSections
