import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FormAndRepresentation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.l1b
variable {K : Type} [Field K] [NumberField K]

theorem model (f : RamanujanSelberg.Form K) : ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin f.n), π.Unitary ∧
    ∀ v a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.satR π v = a ∧ ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc v) α ∧ AutomorphicRepresentationsGL.ms α = a := by
  obtain ⟨⟨⟨N, π⟩, hN, hU⟩, hn, hs, -⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  have hNf : N = f.n := hn
  subst hNf
  refine ⟨π, hU, fun v a h => ?_⟩
  obtain ⟨s, e⟩ : (π.loc v).Sph ∧ RamanujanSelberg.satR π v = a := hs v a h
  refine ⟨e, ?_⟩
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex (RankinSelbergTheory.HeckeEigenvalueBound.isLoc π v).1 s
  have : ∃ β, AutomorphicRepresentationsGL.HeckeM (π.loc v) β ∧ RamanujanSelberg.satR π v = AutomorphicRepresentationsGL.ms β :=
    Classical.epsilon_spec (p := fun t => ∃ β, AutomorphicRepresentationsGL.HeckeM (π.loc v) β ∧ t = AutomorphicRepresentationsGL.ms β) ⟨_, α, hα, rfl⟩
  obtain ⟨β, hβ, eβ⟩ := this
  exact ⟨β, hβ, eβ.symm.trans e⟩


end ArtinGaloisProofs.l1b
