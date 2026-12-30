import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.InducedSubquotients
namespace ArtinSoluble.X.PrincipalBernsteinBlock
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)} {n : ℕ} (𝔤 : Fam n v) {V : Type} [AddCommGroup V] [Module ℂ V]

def InFam (π : Representation ℂ (GL (Fin n) (Fv F v)) V) : Prop := ∃ z, LocalHarmonicAnalysis.Jac.SubQ ((L0 𝔤).X (sz 𝔤 z)) π

structure Princ (E : Set ℂ) : Prop where
  borel : Function.Injective 𝔤.β.blk
  line : ∀ i, Module.finrank ℂ (𝔤.δ i).V = 1
  val : ∀ i, ∀ g ∈ IntegralGLSubgroup v (𝔤.β.B i), ∃ z ∈ E, (𝔤.δ i).π g = z • 1

end ArtinSoluble.X.PrincipalBernsteinBlock
