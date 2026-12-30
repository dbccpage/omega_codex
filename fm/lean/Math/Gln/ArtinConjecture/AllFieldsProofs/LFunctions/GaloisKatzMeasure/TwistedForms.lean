import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.ValueStatements
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsLemmas.TrivialFormTwist
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G

variable {p : ℕ} [Fact p.Prime]

theorem smoothPart_eq_of_uniformiser {K : Type} [Field K] [NumberField K] {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (ι : ℂ →+* ℂ_[p])
    (χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (hw : (p : 𝓞 K) ∉ w.asIdeal)
    {y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ} (hy : ArtinAllFieldsProofs.Z.IsUnif K w y) :
    ArtinAllFieldsProofs.Z.sm ι χ k y = (χ (ArtinAllFieldsProofs.Z.cls K S y) : ℂ_[p]) := by
  unfold ArtinAllFieldsProofs.Z.sm
  rw [Finset.prod_eq_one, mul_one]
  intro σ _
  obtain ⟨u, hu, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι σ
  obtain ⟨e, -, -, -, he⟩ := ArtinSoluble.Z.K.padicEmb_spec hu
  have hne : u ≠ w := fun h => hw (h ▸ (ArtinSoluble.Z.K.exists_induces ι u).1 ⟨σ, hu⟩)
  rw [he, hy.2 u hne, map_one, one_zpow]

theorem triv_H (ι : ℂ →+* ℂ_[p]) {π : Form} (h : IsTriv π) (v : QPlace) : π.H ι v = 1 - X := by
  rw [Form.H, h.2 v]; simp

theorem above_mem {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ} {K : Type} [Field K] [NumberField K]
    [Algebra E K] {ι : ℂ →+* ℂ_[p]} {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (hS : ArtinAllFieldsProofs.Z.IsLevel ι E ιE K S) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K)
    (hw : (p : 𝓞 K) ∈ w.asIdeal) : w ∈ S := by
  obtain ⟨σ, hσ⟩ := (ArtinSoluble.Z.K.exists_induces ι w).2 hw
  by_cases h : σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K
  · exact hS.P_sub ⟨σ, h, hσ⟩
  · exact hS.ConjugatePlaces_subset ⟨σ, h, hσ⟩

theorem main : CriticalTwistReduction (p := p) := by
  intro hChar hSm hHecke hAv _ _ hCrit hSetup hLevel B hstd π S htriv hle hmod _ h rec hrec χ hχ k hk
  let _ := algOf B h
  obtain ⟨-, htc⟩ := hSetup B π.K hle
  have hL := hLevel B π.K h S hmod
  have hfin : IsFinitePlaceSet π.K.fixingSubgroup S := hmod.finS
  obtain ⟨χ', hc, hread⟩ := hChar π.K S hfin rec hrec χ hχ
  obtain ⟨η, halg, hη⟩ := hHecke B.ι π.K htc (levelOf π.K S) χ k
    (hSm B.ι π.K (levelOf π.K S) hL.finite (above_mem hL) χ k hχ hk.1)
  have hav : IsPadicAvatar₂ B.ι η χ' := hAv B.ι π.K S hfin rec hrec η (-k) halg χ' hc
    (fun w _ hp y hy => by rw [← hread, hη y, smoothPart_eq_of_uniformiser B.ι χ k hp hy])
  have hH := Form.isHecke_ofHecke halg
  have ha : (Form.ofHecke halg).IsPadicAvatar B.ι χ' := hH.isPadicAvatar_iff.2 hav
  refine ⟨χ', Form.ofHecke halg, hc, hread, ⟨rfl, ⟨Form.ofHecke halg, rfl, ha⟩, ?_⟩, ?_⟩
  · refine ha.frob.mono fun v f φ hφ => ?_
    rw [f φ hφ, triv_H B.ι htriv v]
    simp
  · exact (hCrit B (Form.ofHecke halg) k h (fun σ => hH.weights σ)).2 hk.2

end ArtinAllFieldsLemmas.TrivialFormTwist

theorem ArtinAllFieldsProofs.Z.G.criticalTwistReductionAllPrimes_holds : ArtinAllFieldsProofs.Z.G.CriticalTwistReductionAllPrimes := by
  intro p hp
  exact ArtinAllFieldsLemmas.TrivialFormTwist.main
