import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.BlockEmbedding
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.RightInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.ColumnAutomorphism
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k]

theorem haar_sig (g : GlobalChoices k) (N r : ℕ) (hr : 2 * r ≤ N) (hN : 2 * r < N) (p : RamanujanSelberg.G k r)
    (hp1 : ∀ i j, (p.val i j).1 = if i = j then 1 else 0) (hpK : ∀ v, cpt v p ∈ RamanujanSelberg.KO v r)
    (F : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) → ℂ) :
    ∫ b, F (sig g N r hr p b) ∂(muH g N r) = ∫ b, F b ∂(muH g N r) := by
  have : g.μ.IsAddHaarMeasure := g.hμ.1
  obtain ⟨e, he, hmp⟩ := ArtinGaloisProofs.SliceMinorEstimates.invM k g.μ g.hμ.1 N r hN p hp1 hpK
  have hE := ArtinGaloisProofs.SliceMinorEstimates.prod_map_right (Measure.pi fun _ : QL.InertMiddleCoordinates N r => g.μm) (Measure.pi fun _ => g.μ) e hmp
  let E := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c)) e
  have hE' : MeasurePreserving E (muH g N r) (muH g N r) := hE
  conv_rhs => rw [← hE'.integral_comp']
  congr 1
  funext b
  congr 1
  exact Prod.ext rfl (congrFun he b.2).symm

end ArtinGaloisProofs.SliceLevelBound
