import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.CuspidalSpan
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.OpenStabilizer
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.SatakeInSpan
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SatakeLocalReciprocity
open LocalCorrespondence (lf)

section glob
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem sat_back {φ χ : RamanujanSelberg.G F n → ℂ} (hφ : ArtinGalois.Aut.Sph φ) (h0 : χ ≠ 0)
    (hχ : ∀ᶠ u in Filter.cofinite, ∀ b, RamanujanSelberg.Sat u φ b → RamanujanSelberg.Sat u χ b) :
    ∀ᶠ u in Filter.cofinite, ∀ b, RamanujanSelberg.Sat u χ b → RamanujanSelberg.Sat u φ b := by
  filter_upwards [hφ, hχ] with u ⟨a, ha⟩ h1
  intro b hb
  have e := sat_unique h0 hb (h1 a ha)
  subst e
  exact ha

end glob


theorem ellipticIsSupercuspidal_of_locExists (hLE : ArtinGalois.TopN.LocExists) (hE1 : ArtinGalois.EllipticPrimeRank.E1) : ArtinGalois.AutomorphyLiftingGlobalData.EllipticIsSupercuspidal := by
  intro k _ _ f e w hsph hE
  obtain ⟨he2, ϖ, ψ₀, β, φ', hϖ, hψ₀, hβ, hspan, hne, hiso⟩ := hE
  have hc' : RamanujanSelberg.IsCuspForm φ' := cusp_span f.cusp hspan hne
  have hs' := sat_span hspan
  have hsph' : ArtinGalois.Aut.Sph φ' := sph_of hsph hs'
  obtain ⟨σ, hσ⟩ := hLE k f.n φ' w hc' hsph'
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down k ⟨f.n, f.pos, φ', hc'⟩
  have hop := smooth_ell he2 ϖ ψ₀ β φ' hϖ hiso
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
  obtain ⟨c, C, -, -, h1, -⟩ := hE1 f.n f.pos (lf w)
  exact ⟨σ, loc_of hsph' f.cusp (sat_back hsph hne hs') hσ, (h1 e σ hEll).1⟩

end ArtinGaloisProofs.SatakeLocalReciprocity
