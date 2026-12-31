import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.AnticyclotomicSystem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.Cycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Layers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.HypothesisDefs
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Charts Function
open Rep (Chain Indep GModel LModel)
open ArtinSoluble.R.Red (marksK baseFieldRows)
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} [X.Principal] {B : D.Layer} {Q : Finset D.Probe} {M : SliceTheory.Meas X} {b : Bool}
  {κ A : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] [CommRing A] [Algebra κ A]

variable (M b) in
abbrev Gal := Fam.GalSys D X.V b fun T h t => Edge.spec _ (Ideal.Quotient.mk X.𝔓) (M.Θ t b .K ⟨T, h.out⟩)

structure IsGauss (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar κ) : Prop where
  inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ)
  iw : ∃ π : Cl D.K.toSubgroup x.T.S →ₜ* D.Γ, (∀ g, π (toCl _ _ g) = D.toΓ g) ∧ ∀ a, x.iwasawaTwist a = algebraMap _ κ (Iwasawa.push X.Λbar π a)

abbrev tw (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar κ) (η : B.Gal →* A) : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar A :=
  (x.map (algebraMap κ A)).mul fun g => η (B.toGal (ArtinSoluble.Lines.inK _ g))

abbrev up (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar A) : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ A := ⟨x.T, x.f.comp (Edge.spec _ (Ideal.Quotient.mk X.𝔓))⟩

def cyc (G : Gal M b) (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar A) (k : Bool × Fin (rK D.toR)) : Chain D.K A (ZMod p) := (G.c x.T.S k).map x.f

end ArtinSoluble.L.LagrangianBundles.Tr
