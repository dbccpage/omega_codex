import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EllipticLocal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.EllipticSupercuspidal
set_option autoImplicit false
open scoped Classical
open NumberField
noncomputable section
namespace ArtinGaloisProofs.ellLoc
open LocalCorrespondence (lf)
open ArtinGaloisProofs.SatakeLocalReciprocity

theorem loc_span {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F} {φ χ : RamanujanSelberg.G F n → ℂ}
    {σ : LocalCorrespondence.Irr (lf v) n} (hχ : ArtinGalois.Aut.Sph χ)
    (hb : ∀ᶠ u in Filter.cofinite, ∀ b, RamanujanSelberg.Sat u χ b → RamanujanSelberg.Sat u φ b) (h : ArtinGalois.Aut.Loc v φ σ) :
    ArtinGalois.Aut.Loc v χ σ := by
  obtain ⟨-, T, hT0, hTe, hTc⟩ := h
  refine ⟨hχ, T, hT0, hTe, fun y hy => ⟨(hTc y hy).1, ?_⟩⟩
  filter_upwards [(hTc y hy).2, hb] with u h1 h2
  exact fun a ha => h1 a (h2 a ha)

theorem ell_loc : ArtinGalois.EntirenessBoundedConductor.EllLoc := by
  intro k _ _ f e w σ hsph hE hσ
  obtain ⟨he2, ϖ, ψ₀, β, φ', hϖ, hψ₀, hβ, hspan, hne, hiso⟩ := hE
  have hc' : RamanujanSelberg.IsCuspForm φ' := cusp_span f.cusp hspan hne
  have hs' := sat_span hspan
  have hsph' : ArtinGalois.Aut.Sph φ' := sph_of hsph hs'
  have hσ' : ArtinGalois.Aut.Loc w φ' σ := loc_span hsph' (sat_back hsph hne hs') hσ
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
  obtain ⟨E, hEq⟩ := RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds f.pos hsph' hσ'.2 π hL
  refine ⟨he2, ϖ, ψ₀, β, E.symm y, hϖ, hψ₀, hβ, fun h => hy0 ((E.apply_symm_apply y).symm.trans ((congrArg E h).trans (map_zero E))), fun X g hg => ?_⟩
  apply E.injective
  have h1 : E (σ.π g (E.symm y)) = (π.loc w).π g (E (E.symm y)) := hEq g (E.symm y)
  rw [h1, LinearEquiv.apply_symm_apply, hyθ X g hg]
  exact ((E.map_smul _ _).trans (congrArg _ (E.apply_symm_apply y))).symm

end ArtinGaloisProofs.ellLoc

theorem ArtinGalois.EntirenessBoundedConductor.ellLocN_holds : ArtinGalois.EntirenessBoundedConductor.EllLocN := by
  unfold ArtinGalois.EntirenessBoundedConductor.EllLocN
  exact fun _ => ArtinGaloisProofs.ellLoc.ell_loc
