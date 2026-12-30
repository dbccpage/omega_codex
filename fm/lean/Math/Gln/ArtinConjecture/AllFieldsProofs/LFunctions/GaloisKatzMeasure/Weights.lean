import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.ValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.CharacterRestriction
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PadicEmbeddings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsLemmas.CriticalWeightComparison
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G

variable {p : ℕ} [Fact p.Prime]

theorem padicEmb_one {K : Type} [Field K] [NumberField K] (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) (y : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)
    (hy : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal → y w = 1) : ArtinSoluble.Z.K.padicEmb ι σ y = 1 := by
  obtain ⟨w, h, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
  obtain ⟨e, -, -, -, he⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec h
  have hw : (p : 𝓞 K) ∈ w.asIdeal := (ArtinSoluble.Z.K.Ad.exists_induces ι w).1 ⟨σ, h⟩
  rw [he, hy w hw, map_one]

theorem unr_off {ι : ℂ →+* ℂ_[p]} {K : IntermediateField ℚ Qb} [NumberField K] {S : Set QPlace}
    {η : AutomorphicRepresentationsGL.Hecke K} {χ' : GQ → ℂ_[p]} (a : IsPadicAvatar₂ ι η χ') (hc : IsChar K.fixingSubgroup S χ')
    (ab : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ levelOf K S) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K)
    (hw : w ∉ levelOf K S) : η.Unr w := by
  obtain ⟨v, hv⟩ := C.Zeta.place_surjective_of_field K w
  subst hv
  have hS : v ∉ S := fun m => hw ⟨v, m, rfl⟩
  have hp : v.char ≠ p := fun e => hw (ab _ (show algebraMap (𝓞 K) AlgebraicIntegers₃ (p : 𝓞 K) ∈ v.ideal by
    rw [map_natCast, ← e]; exact v.char_mem))
  exact (a.unr_iff hp).2 fun i m I => hc.unr v hS i m I

theorem brValWt (hSA : CriticalTwistAvatar (p := p)) (hLA : LevelAbove (p := p)) (hHP : HeckePadic (p := p))
    (hFV : FrobVal (p := p)) (hDR : DenseRec (p := p)) (hAE : AlgOfEq (p := p)) (hCI : CritIff (p := p))
    (hPE : PerEq (p := p)) (hOE : OmegaEq (p := p)) (hBS : ExtensionOfBaseTotallyComplex (p := p)) : CriticalWeightsAgree (p := p) := by
  intro B π π' S χ' rec χ s _ h
  let := algOf B h
  have hG : π'.G = π.G := s.twist.field
  have hchar : IsChar π'.K.fixingSubgroup S χ' := by
    show IsChar π'.G S χ'
    rw [hG]; exact s.char
  have hmod : B.IsModulus false π'.K.fixingSubgroup S (B.P false) := by
    show B.IsModulus false π'.G S (B.P false)
    rw [hG]; exact s.modulus
  have htc : IsTotallyComplex π'.K :=
    (hBS B π'.K (show π'.G ≤ B.E.toSubgroup by rw [hG]; exact s.le)).2
  obtain ⟨η, k, hk, a⟩ := (hSA B π π' S χ' rec χ s).exists_hecke
  have ab := fun w hw => hLA B π'.K S (B.P false) hmod w hw
  obtain ⟨hnear, χη, hcη, heq⟩ := hHP B.ι π'.K htc (levelOf π'.K S) ab η k hk.alg (unr_off a hchar ab)
  obtain ⟨χ₀, hc₀, hr₀⟩ := ArtinAllFieldsLemmas.GaloisToAdelicCharacter.brChar π'.K S rec s.isRec χ' hchar
  have hχ₀ : χ = χ₀ := MonoidHom.ext fun g => Units.ext ((s.read g).trans (hr₀ g).symm)
  have hc : ArtinAllFieldsProofs.Z.Cont (G := ArtinAllFieldsProofs.Z.Gal π'.K (levelOf π'.K S)) χ := hχ₀ ▸ hc₀
  have hχ : χ = χη := hDR π'.K S hmod.finS rec s.isRec χ χη hc hcη fun w hw hwp y hy => Units.ext (by
    rw [s.read, hFV B.ι π'.K S hmod.finS rec s.isRec η χ' a hchar w hw hwp y hy, heq y,
      Finset.prod_eq_one fun σ _ => ?_, mul_one]
    rw [padicEmb_one B.ι σ y.val fun w' hw' => hy.2 w' fun e => hwp (e ▸ hw'), one_zpow])
  subst hχ
  refine ⟨k, ⟨(hAE B.ι π'.K _ η k χ hnear heq).1, (hCI B π' k h hk.weights).1 s.critical⟩, ?_⟩
  have hΩ : B.Ω = ArtinAllFieldsProofs.Z.Ω B.ι (fieldE B) (embE B) := s.period.trans (hOE B).symm
  rw [hΩ]
  exact hPE B π' k h hk.weights

end ArtinAllFieldsLemmas.CriticalWeightComparison

theorem ArtinAllFieldsProofs.Z.G.criticalWeightsReductionAllPrimes_holds : ArtinAllFieldsProofs.Z.G.CriticalWeightsReductionAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.CriticalWeightsReductionAllPrimes ArtinAllFieldsProofs.Z.G.CriticalWeightsReduction
  intro p _ hSA hLA hHP hFV hDR hAE hCI hPE hOE hBS _
  exact ArtinAllFieldsLemmas.CriticalWeightComparison.brValWt hSA hLA hHP hFV hDR hAE hCI hPE hOE hBS
