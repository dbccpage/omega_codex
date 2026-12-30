import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.ValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.EulerProductConvergence
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.CharacterRestriction
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.TotallyComplexField
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ModulusAboveP
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.PadicAvatar
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.FrobeniusValue
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.UniformiserDensity
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.Algebraicity
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.Shift
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsLemmas.LocalGammaComparison
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

theorem padicEmb_unif (ι : ℂ →+* ℂ_[p]) {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}
    (hw : (p : 𝓞 K) ∉ w.asIdeal) {y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ} (hy : ArtinAllFieldsProofs.Z.IsUnif K w y) (σ : K →+* ℂ) :
    ArtinSoluble.Z.K.padicEmb ι σ y.val = 1 := by
  obtain ⟨w', hσ, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι σ
  have hne : w' ≠ w := fun e => hw (e ▸ (ArtinSoluble.Z.K.exists_induces ι w').1 ⟨σ, hσ⟩)
  obtain ⟨e, -, -, -, he⟩ := ArtinSoluble.Z.K.padicEmb_spec hσ
  rw [he, hy.2 w' hne, map_one]

theorem exists_hecke {B : Base p} {π π' : Form} {S : Set QPlace} {χ' : GQ → ℂ_[p]} {rec χ}
    (h : ArtinAllFieldsProofs.Z.G.CriticalValueSituation B π π' S χ' rec χ) :
    ∃ η k, π'.IsHecke η k ∧ ArtinAllFieldsProofs.Z.IsAlg B.ι χ k ∧ ∀ y, ArtinAllFieldsProofs.Z.sm B.ι χ k y = B.ι (η.χ (1, y)) := by
  obtain ⟨η, k, hη, iav⟩ := (ArtinAllFieldsLemmas.PartialEulerProduct.isPadicAvatar_twist_of_trivial h.triv h.char h.twist).exists_hecke
  have cS : IsChar π'.G S χ' := h.twist.field.symm ▸ h.char
  have md : B.IsModulus false π'.G S (B.P false) := h.twist.field.symm ▸ h.modulus
  have tc := (ArtinAllFieldsProofs.Z.G.extensionOfBaseTotallyComplexAllPrimes_holds p B π'.K (show π'.G ≤ B.E from h.twist.field.symm ▸ h.le)).2
  have ab := ArtinAllFieldsProofs.Z.G.levelAboveAll_holds p B π'.K S (B.P false) md
  have hu : ∀ w, w ∉ ArtinAllFieldsProofs.Z.G.levelOf π'.K S → η.Unr w := by
    intro w hw
    obtain ⟨v, rfl⟩ := ArtinSoluble.C.Zeta.place_surjective_of_field π'.K w
    have hv : v ∉ S := fun m => hw ⟨v, m, rfl⟩
    exact (iav.unr_iff (ArtinAllFieldsLemmas.PartialEulerProduct.char_ne h.modulus hv)).2 (cS.unr v hv)
  obtain ⟨near, χη, cη, eη⟩ := ArtinAllFieldsProofs.Z.G.heckePadicAll_holds p B.ι π'.K tc _ ab η k hη.alg hu
  obtain ⟨χc, cc, ec⟩ := ArtinAllFieldsProofs.Z.G.adelicCharOfGaloisCharAllPrimes_holds p π'.K S rec h.isRec χ' cS
  have e₁ : χc = χ := MonoidHom.ext fun g => Units.ext ((ec g).trans (h.read g).symm)
  subst e₁
  have e₂ : χc = χη := by
    refine ArtinAllFieldsProofs.Z.G.denseRecAll_holds p π'.K S md.finS rec h.isRec _ _ cc cη fun w hw hp y hy => Units.ext ?_
    rw [ec, ArtinAllFieldsProofs.Z.G.frobValAll_holds p B.ι π'.K S md.finS rec h.isRec η χ' iav cS w hw hp y hy, eη,
      Finset.prod_eq_one (fun σ _ => by rw [padicEmb_unif B.ι hp hy σ, one_zpow]), mul_one]
  subst e₂
  exact ⟨η, k, hη, ArtinAllFieldsProofs.Z.G.algOfEqAll_holds p B.ι π'.K _ η k χc near eη⟩

theorem tendsto_far_add (r : ℝ) : Tendsto (fun s : ℂ => s + r) ArtinAllFieldsProofs.Z.far ArtinAllFieldsProofs.Z.far := by
  simpa using ArtinAllFieldsLemmas.GammaFactorShift.tendsto_far (-r)

theorem loc_continuous {K : Type} [Field K] [NumberField K] (η : AutomorphicRepresentationsGL.Hecke K) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) :
    Continuous (η.loc w) := by
  exact AutomorphicRepresentationsGL.Hecke.loc_cont η w

end ArtinAllFieldsLemmas.LocalGammaComparison

open ArtinSoluble ArtinSoluble.Z in
theorem ArtinAllFieldsProofs.Z.G.gammaFactorsReductionAllPrimes_holds : ArtinAllFieldsProofs.Z.G.GammaFactorsReductionAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.GammaFactorsReductionAllPrimes ArtinAllFieldsProofs.Z.G.GammaFactorsReduction ArtinAllFieldsProofs.Z.G.GammaFactorsAgree
  intro p _ _ wtU smE gC hLX gT gS B π π' S χ' rec χ h k hk v _
  obtain ⟨η, k', hη, halg, hsm⟩ := ArtinAllFieldsLemmas.LocalGammaComparison.exists_hecke h
  obtain rfl := wtU B.ι π'.K _ χ k k' hk halg
  obtain ⟨a, ε, r, V, V', Φ, ψ, hL, hdet, hdual, hdeg, hψ, heq⟩ := hLX π' η k hη (π'.pl v)
  have e1 : ∀ s, ArtinAllFieldsProofs.Z.gamma (π'.pl v) (ArtinAllFieldsProofs.Z.smoothCharacterAt B.ι (ArtinAllFieldsProofs.Z.G.levelOf π'.K S) χ k (π'.pl v)) s =
      ArtinAllFieldsProofs.Z.gamma (π'.pl v) (ArtinAllFieldsProofs.Z.X.quasiCharacterFun (η.loc (π'.pl v))) s :=
    gC π'.K (π'.pl v) _ _ fun x hx => by
      rw [smE B.ι π'.K _ χ k η hsm _ x hx, ArtinAllFieldsProofs.Z.X.quasiCharacterFun, dif_neg hx]
  have e2 := gT π'.K (π'.pl v) a ε r hL ((Form.FC.unit η π'.x).loc (π'.pl v))
    (ArtinAllFieldsLemmas.LocalGammaComparison.loc_continuous _ _) π'.f.n hη.rank V V' Φ ψ hdet hdual hdeg hψ
  have e3 := gS π'.K η π'.x (π'.pl v)
  filter_upwards [(ArtinAllFieldsLemmas.LocalGammaComparison.tendsto_far_add π'.x).eventually e2, e3] with s a2 a3
  rw [e1 s, heq s, ← a3]
  exact a2.symm
