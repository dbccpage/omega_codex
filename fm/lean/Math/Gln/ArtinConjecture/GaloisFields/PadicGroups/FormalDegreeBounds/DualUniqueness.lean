import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.ProductAsymptotic
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part02
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass.DualRepresentationUniqueness₂
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift

theorem iso_of_isDual_of_isDual {x : LocalCorrespondence.LF} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ σ τ : Rp (GLv ι x.v)} (g : ρ.Good) (g1 : σ.Good)
    (g2 : τ.Good) (h1 : AutomorphicRepresentationsGL.IsDual ρ σ) (h2 : AutomorphicRepresentationsGL.IsDual ρ τ) : AutomorphicRepresentationsGL.IsIsomorphicRep σ τ := by
  have i := sd_irr LocalHarmonicAnalysis.GelfandKazhdan.small_GL (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL _ ρ.π g.1 g.2) g.2
  have k : ∀ σ : Rp (GLv ι x.v), σ.Good → AutomorphicRepresentationsGL.IsDual ρ σ → AutomorphicRepresentationsGL.IsIsomorphicRep σ ⟨_, sub ρ.π.dual _ (sd_inv ρ.π)⟩ := fun σ gσ ⟨B, h0, hinv⟩ => by
    have e : ∀ g y', ρ.π.dual g (B.flip y') = B.flip (σ.π g y') := fun g y' => LinearMap.ext fun y => by
      simpa [pi_inv', Module.Dual.transpose_apply] using (hinv g (ρ.π g⁻¹ y) y').symm
    let T : σ.Y →ₗ[ℂ] sd ρ.π := B.flip.codRestrict _ fun y' => (smooth_iff.1 gσ.1 y').mono fun g h => by rw [e, h]
    exact AutomorphicRepresentationsGL.Red.repIso_of_intertwiner_ne_zero gσ ⟨sd_smooth _, i⟩ (T := T) (fun g y _ => Subtype.ext (e g y).symm) fun z =>
      h0 (LinearMap.ext₂ fun y y' => LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun z y')) y)
  exact AutomorphicRepresentationsGL.ZelevinskyClassification.tr (k σ g1 h1) (AutomorphicRepresentationsGL.ZelevinskyClassification.sy (k τ g2 h2))

end ArtinGaloisProofs.SplitPlacesMass.DualRepresentationUniqueness₂

namespace ArtinGaloisProofs.SplitPlacesMass

theorem dual_iso {x : LocalCorrespondence.LF} {n : ℕ} {σ τ τ' : LocalCorrespondence.Irr x n} (h : σ.IsDual τ) (h' : σ.IsDual τ') : τ.Iso τ' :=
  (LocalCorrespondence.generic_induced_data_holds.iso x n τ τ').2 (DualRepresentationUniqueness₂.iso_of_isDual_of_isDual (LocalCorrespondence.generic_induced_data_holds.good x n σ) (LocalCorrespondence.generic_induced_data_holds.good x n τ) (LocalCorrespondence.generic_induced_data_holds.good x n τ')
    ((LocalCorrespondence.generic_induced_data_holds.dual x n σ τ).1 h) ((LocalCorrespondence.generic_induced_data_holds.dual x n σ τ').1 h'))

end ArtinGaloisProofs.SplitPlacesMass
