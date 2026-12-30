import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.IrreducibleBounded
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalProperties
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLanglandsHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.EllipticSupercuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.IrreducibleWeilDeligne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Main
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentUniqueness
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.SatakeReciprocity
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.CyclicBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.IntegralExponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.locBddS
open LocalCorrespondence (lf)
open ArtinGalois.Aut

theorem x2 (hLLC : LocalCorrespondence.LLC) (L : ArtinGalois.AutomorphicParameterComparison.Lent) : ArtinGalois.TopN2.X2 :=
  ⟨hLLC, L.ck.1, L.ck.2.1, fun a ε r h => (L.fn.1.2.2 a ε r h).1⟩

theorem frob (hLLC : LocalCorrespondence.LLC) (x : LocalCorrespondence.LF) : ∃ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 := (hLLC.2.1.1 x).2.2

theorem ellsc (hLE : ArtinGalois.TopN.LocExists) : ArtinGalois.AutomorphyLiftingGlobalData.EllipticIsSupercuspidal := by
  intro k _ _ f e w hsph hE
  obtain ⟨he2, ϖ, ψ₀, β, φ', hϖ, hψ₀, hβ, hspan, hne, hiso⟩ := hE
  have hc' : RamanujanSelberg.IsCuspForm φ' := ArtinGaloisProofs.SatakeLocalReciprocity.cusp_span f.cusp hspan hne
  have hs' := ArtinGaloisProofs.SatakeLocalReciprocity.sat_span hspan
  have hsph' : ArtinGalois.Aut.Sph φ' := ArtinGaloisProofs.SatakeLocalReciprocity.sph_of hsph hs'
  obtain ⟨σ, hσ⟩ := hLE k f.n φ' w hc' hsph'
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down k ⟨f.n, f.pos, φ', hc'⟩
  have hop := ArtinGaloisProofs.SatakeLocalReciprocity.smooth_ell he2 ϖ ψ₀ β φ' hϖ hiso
  obtain ⟨y, hy0, hA⟩ := hL.1 w hop
  have hyθ : ∀ (X : Matrix (Fin f.n) (Fin f.n) (w.adicCompletionIntegers k)) (g : GL (Fin f.n) (w.adicCompletion k)),
      g.val = 1 + ϖ.val ^ (e - 1) • X.map (fun y => (y : w.adicCompletion k)) →
      (π.loc w).π g y = ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue _))) • y := by
    intro X g hg
    have := hA (Fin 2) ![1, -((ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue _))) : ℂ))] ![g, 1]
      (fun x => by simp [Fin.sum_univ_two, hiso X g hg x])
    simpa [Fin.sum_univ_two, sub_eq_zero, ← sub_eq_add_neg] using this
  obtain ⟨E, hEq⟩ := RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds f.pos hsph' hσ.2 π hL
  have hEll : ArtinGalois.EllipticPrimeRank.Ell e σ := by
    refine ⟨he2, ϖ, ψ₀, β, E.symm y, hϖ, hψ₀, hβ, fun h => hy0 ((E.apply_symm_apply y).symm.trans ((congrArg E h).trans (map_zero E))), fun X g hg => ?_⟩
    apply E.injective
    have h1 : E (σ.π g (E.symm y)) = (π.loc w).π g (E (E.symm y)) := hEq g (E.symm y)
    rw [h1, LinearEquiv.apply_symm_apply, hyθ X g hg]
    exact ((E.map_smul _ _).trans (congrArg _ (E.apply_symm_apply y))).symm
  exact ⟨σ, ArtinGaloisProofs.SatakeLocalReciprocity.loc_of hsph' f.cusp (ArtinGaloisProofs.SatakeLocalReciprocity.sat_back hsph hne hs') hσ,
    ArtinGalois.EllipticPrimeRank.ellipticSupercuspidalAllRanks_holds f.n f.pos (lf w) e σ hEll⟩

end ArtinGaloisProofs.locBddS
