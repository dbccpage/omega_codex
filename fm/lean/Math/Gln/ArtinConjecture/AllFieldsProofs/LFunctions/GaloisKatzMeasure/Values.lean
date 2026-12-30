import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

open NumberField IsDedekindDomain Filter
open ArtinSoluble ArtinSoluble.Z
open scoped Classical

namespace ArtinAllFieldsLemmas.CriticalValueComparison

variable {p : ℕ} [Fact p.Prime]

theorem exists_galois_toC_eq_embedding (K : IntermediateField ℚ Qb) (σ : K →+* ℂ) :
    ∃ g : GQ, ∀ x : K, Qb.toC (g (x : Qb)) = σ x := by
  let ψ : Qb →+* ℂ :=
    letI := σ.toAlgebra
    (IsAlgClosed.lift : Qb →ₐ[K] ℂ).toRingHom
  have hψ : ∀ x : K, ψ (x : Qb) = σ x := fun x => by
    let _ := σ.toAlgebra
    exact (IsAlgClosed.lift : Qb →ₐ[K] ℂ).commutes x
  let _ : Algebra Qb ℂ := Qb.toC.toAlgebra
  refine ⟨AlgEquiv.ofBijective (ψ.toRatAlgHom.restrictNormal Qb)
    (Algebra.IsAlgebraic.algHom_bijective _), fun x => ?_⟩
  exact (ψ.toRatAlgHom.restrictNormal_commutes Qb (x : Qb)).trans (hψ x)

theorem mem_E_iff (B : Base p) (g : GQ) : g ∈ B.E ↔ ∀ x : ArtinAllFieldsProofs.Z.G.fieldE B, g (x : Qb) = x := by
  refine ⟨fun h x => x.2 ⟨g, h⟩, fun h => ?_⟩
  have e := InfiniteGalois.fixingSubgroup_fixedField
    (k := ℚ) (K := Qb) ⟨B.E.toSubgroup, B.E.isClosed⟩
  exact e.le fun x => h x

theorem image_P (B : Base p) [NumberField (ArtinAllFieldsProofs.Z.G.fieldE B)] (π : Form) (h : ArtinAllFieldsProofs.Z.G.fieldE B ≤ π.K) :
    letI := ArtinAllFieldsProofs.Z.G.algOf B h
    π.pl '' B.P false = ArtinAllFieldsProofs.Z.P B.ι (ArtinAllFieldsProofs.Z.G.fieldE B) (ArtinAllFieldsProofs.Z.G.embE B) π.K := by
  letI := ArtinAllFieldsProofs.Z.G.algOf B h
  ext w
  constructor
  · rintro ⟨v, ⟨g, hg, hv⟩, rfl⟩
    refine ⟨Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap π.K Qb)), ?_, fun x => hv (algebraMap (𝓞 π.K) AlgebraicIntegers₃ x)⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, RingHom.ext fun x => ?_⟩
    exact congrArg Qb.toC ((mem_E_iff B g).1 (hg.2 rfl) x)
  · rintro ⟨σ, hσ, hw⟩
    obtain ⟨g, hg⟩ := exists_galois_toC_eq_embedding π.K σ
    have gE : g ∈ B.E := (mem_E_iff B g).2 fun x => Qb.toC.injective
      ((hg ⟨x.1, h x.2⟩).trans (RingHom.congr_fun (Finset.mem_filter.1 hσ).2 x))
    have hmem : B.inducedPlace g ∈ B.P false := (B.placesOf_eq _).ge ⟨g, iff_of_true gE rfl, rfl⟩
    refine ⟨B.inducedPlace g, hmem, HeightOneSpectrum.ext (Ideal.ext fun x => ?_)⟩
    obtain ⟨g', e, hv⟩ := (B.placesOf_eq {g}).ge ⟨g, rfl, rfl⟩
    obtain rfl : g' = g := e
    exact (hv (algebraMap (𝓞 π.K) AlgebraicIntegers₃ x)).trans ((hg (x : π.K)).symm ▸ (hw x).symm)

theorem finite_P (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ)
    (K : Type) [Field K] [NumberField K] [Algebra E K] : (ArtinAllFieldsProofs.Z.P ι E ιE K).Finite := by
  refine ((ArtinAllFieldsProofs.Z.Φ E ιE K).finite_toSet.biUnion
    (t := fun σ => {w : ArtinAllFieldsProofs.Z.FinitePlaceType K | ArtinSoluble.Z.K.Induces ι σ w}) fun σ _ => ?_).subset ?_
  · exact Set.Subsingleton.finite fun a ha b hb =>
      HeightOneSpectrum.ext (Ideal.ext fun x => (ha x).trans (hb x).symm)
  · rintro w ⟨σ, hσ, hw⟩
    exact Set.mem_biUnion hσ hw

theorem exists_bound {P : ℂ → Prop} (h : ∀ᶠ s in ArtinAllFieldsProofs.Z.far, P s) : ∃ c : ℝ, ∀ s : ℂ, c < s.re → P s := by
  obtain ⟨c, hc⟩ := eventually_atTop.1 (eventually_comap.1 h)
  exact ⟨c, fun s hs => hc s.re hs.le s rfl⟩

theorem values : ArtinAllFieldsProofs.Z.G.CriticalValuesReduction (p := p) := by
  intro hE hG B π π' S χ' rc χ hsit _ h k
  letI := ArtinAllFieldsProofs.Z.G.algOf B h
  intro hcrit hper F hF hev
  have eP := image_P B π' h
  have fin : (π'.pl '' B.P false).Finite := eP ▸ finite_P _ _ _ _
  have hg : ∀ᶠ s in ArtinAllFieldsProofs.Z.far, ∀ w ∈ π'.pl '' B.P false,
      π'.gamma w s = ArtinAllFieldsProofs.Z.gamma w (ArtinAllFieldsProofs.Z.smoothCharacterAt B.ι (ArtinAllFieldsProofs.Z.G.levelOf π'.K S) χ k w) s := by
    refine fin.eventually_all.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hG B π π' S χ' rc χ hsit k hcrit.1 v hv
  obtain ⟨c, hc⟩ := exists_bound ((hev.and (hE B π π' S χ' rc χ hsit)).and hg)
  have hb : π'.IsBracket S (B.P false) F := by
    refine ⟨hF, c, fun s hs => ?_⟩
    obtain ⟨⟨a, b⟩, d⟩ := hc s hs
    refine ⟨_, b, a.trans (congrArg (ArtinAllFieldsProofs.Z.PartialLFunction₂ B.ι (ArtinAllFieldsProofs.Z.G.levelOf π'.K S) χ s * ·) ?_)⟩
    exact finprod_mem_congr eP.symm fun w hw => by rw [d w hw]
  refine ⟨hb, ?_⟩
  rw [Form.Val, ArtinSoluble.Z.PartialLFunctionIdentity.bracket_eq hb, hper]

end ArtinAllFieldsLemmas.CriticalValueComparison

theorem ArtinAllFieldsProofs.Z.G.criticalValuesReductionAllPrimes_holds : ArtinAllFieldsProofs.Z.G.CriticalValuesReductionAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.CriticalValuesReductionAllPrimes
  intro p _
  exact ArtinAllFieldsLemmas.CriticalValueComparison.values
