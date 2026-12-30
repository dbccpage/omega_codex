import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace ArtinGaloisProofs.DualRepresentationUniqueness
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift

variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem dual_uniq_v {ρ σ τ : Rp (GLv ι v)} (g : ρ.Good) (g1 : σ.Good) (g2 : τ.Good) (h1 : AutomorphicRepresentationsGL.IsDual ρ σ)
    (h2 : AutomorphicRepresentationsGL.IsDual ρ τ) : IsIsomorphicRep σ τ := by
  have i := sd_irr LocalHarmonicAnalysis.GelfandKazhdan.small_GL (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL _ ρ.π g.1 g.2) g.2
  have k : ∀ σ : Rp (GLv ι v), σ.Good → AutomorphicRepresentationsGL.IsDual ρ σ → IsIsomorphicRep σ ⟨_, sub ρ.π.dual _ (sd_inv ρ.π)⟩ :=
      fun σ gσ ⟨B, h0, inv⟩ => by
    have e : ∀ g y', ρ.π.dual g (B.flip y') = B.flip (σ.π g y') := fun g y' => LinearMap.ext fun y => by
      simpa [pi_inv', Module.Dual.transpose_apply] using (inv g (ρ.π g⁻¹ y) y').symm
    let T : σ.Y →ₗ[ℂ] sd ρ.π := B.flip.codRestrict _ fun y' => (smooth_iff.1 gσ.1 y').mono fun g h => by rw [e, h]
    exact Red.repIso_of_intertwiner_ne_zero gσ ⟨sd_smooth _, i⟩ (T := T) (fun g y _ => Subtype.ext (e g y).symm) fun z =>
      h0 (LinearMap.ext₂ fun y y' => LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun z y')) y)
  exact AutomorphicRepresentationsGL.ZelevinskyClassification.tr (k σ g1 h1) (AutomorphicRepresentationsGL.ZelevinskyClassification.sy (k τ g2 h2))

variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev rp (σ : LocalCorrespondence.Irr x n) : Rp (GLv (Fin n) x.v) := ⟨σ.V, σ.π⟩

theorem good (σ : LocalCorrespondence.Irr x n) : (rp σ).Good := by
  refine ⟨σ.smooth, ?_⟩
  have h := σ.irr
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra c
    rw [not_nontrivial_iff_subsingleton] at c
    have : Subsingleton σ.V := c
    exact (h.toNontrivial.exists_pair_ne).elim fun a ⟨b, e⟩ =>
      e (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  · rcases h.eq_bot_or_eq_top ⟨W, fun g v hv => hW g v hv⟩ with e | e
    · exact .inl (congrArg Subrepresentation.toSubmodule e)
    · exact .inr (congrArg Subrepresentation.toSubmodule e)

theorem irr_dual_uniq {σ τ τ' : LocalCorrespondence.Irr x n} (h : σ.IsDual τ) (h' : σ.IsDual τ') : τ.Iso τ' := by
  obtain ⟨e, he⟩ := dual_uniq_v (good σ) (good τ) (good τ') h h'
  exact ⟨e, fun g a => by simpa using (he g a).symm⟩

end ArtinGaloisProofs.DualRepresentationUniqueness
