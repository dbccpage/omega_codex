import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.FinitenessOverCMFields
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.CuspidalSpan
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness
open DworkFamily.St
def PairsW {k : Fld} [NumberField k] {N : ℕ} (F : RamanujanSelberg.G k N → ℂ) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) : Prop :=
  ∃ (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N) (μ : _) (D : _), RamanujanSelberg.IsAdelicModelComparison e ∧ RamanujanSelberg.PairsWithCuspidal (fun x => F (e.symm x)) π μ D ∧
    ∃ ψ ∈ π.fin, RamanujanSelberg.ipK μ D (fun x => F (e.symm x)) ψ ≠ 0

def PairFin : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ),
  0 < N → Sp.Adm Sg F → RamanujanSelberg.IsCuspForm F → ∃ Λ : Finset (RamanujanSelberg.Pl k → Multiset ℂ), (∀ s ∈ Λ, ∀ w ∉ Sg, (s w).card = N) ∧
    ∀ π, PairsW F π → ∃ s ∈ Λ, ∀ w ∉ Sg, RamanujanSelberg.satR π w = s w
end ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness
