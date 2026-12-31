import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.Factorisation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt

section pl
variable {k : Fld} [NumberField k] [IsCMField k]

def σO : 𝓞 k ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv (IsCMField.complexConj k).toRingEquiv

theorem σO_coe (x : 𝓞 k) : ((σO x : 𝓞 k) : k) = IsCMField.complexConj k (x : k) := rfl

def cw (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Pl k :=
  ⟨Ideal.map (σO (k := k)) w.asIdeal, Ideal.map_isPrime_of_equiv _,
    (Ideal.map_eq_bot_iff_of_injective (σO (k := k)).injective).not.2 w.ne_bot⟩

theorem isConjugatePlace_cw (w : RamanujanSelberg.Pl k) : UnitaryTraceFormula.IsConjugatePlace w (cw w) := by
  intro x y hy
  have e : y = σO x := by
    apply RingOfIntegers.ext
    rw [hy, σO_coe]
  subst e
  show x ∈ w.asIdeal ↔ σO x ∈ Ideal.map (σO (k := k)) w.asIdeal
  rw [Ideal.mem_map_of_equiv]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨x', hx', e⟩
    rwa [← (σO (k := k)).injective e]

theorem conjPl_unique {w w₁ w₂ : RamanujanSelberg.Pl k} (h₁ : UnitaryTraceFormula.IsConjugatePlace w w₁) (h₂ : UnitaryTraceFormula.IsConjugatePlace w w₂) : w₁ = w₂ := by
  have hI : w₁.asIdeal = w₂.asIdeal := by
    ext y
    have e : ((y : 𝓞 k) : k) = IsCMField.complexConj k (((σO (k := k)).symm y : 𝓞 k) : k) := by
      rw [← σO_coe, RingEquiv.apply_symm_apply]
    rw [← h₁ _ y e, h₂ _ y e]
  cases w₁; cases w₂
  simp only at hI
  subst hI
  rfl

theorem conjPl_symm {w w' : RamanujanSelberg.Pl k} (h : UnitaryTraceFormula.IsConjugatePlace w w') : UnitaryTraceFormula.IsConjugatePlace w' w := by
  intro x y hy
  have e : ((x : 𝓞 k) : k) = IsCMField.complexConj k ((y : 𝓞 k) : k) := by
    rw [hy, IsCMField.complexConj_apply_apply]
  exact (h y x e).symm

theorem conjOf_eq (w : RamanujanSelberg.Pl k) : conjOf w = cw w := by
  unfold conjOf
  have h : ∃ w', UnitaryTraceFormula.IsConjugatePlace w w' := ⟨cw w, isConjugatePlace_cw w⟩
  rw [dif_pos h]
  exact conjPl_unique h.choose_spec (isConjugatePlace_cw w)

theorem conjOf_conjOf (w : RamanujanSelberg.Pl k) : conjOf (conjOf w) = w := by
  rw [conjOf_eq, conjOf_eq]
  exact (conjPl_unique (isConjugatePlace_cw (cw w)) (conjPl_symm (isConjugatePlace_cw w)))
end pl

theorem chosenPlacesDisjointSplit_holds : ChosenPlacesDisjointSplit := by
  intro H k _ _ k' L K _ _ hS T gc hB g n O hn
  refine ⟨fun v v' hne => ?_, fun Tw hTw v hv => ?_⟩
  · have a1 : v.1 ≠ v'.1 := fun h => hne (Subtype.ext h)
    have a2 : v.1 ≠ conjOf v'.1 := by
      intro h
      have h' : conjOf v.1 = v'.1 := by rw [h, conjOf_conjOf]
      have c1 : ¬ WellOrderingRel v'.1 v.1 := by have := v.2; rwa [Chosen, h'] at this
      have c2 : ¬ WellOrderingRel v.1 v'.1 := by have := v'.2; rwa [Chosen, ← h] at this
      rcases trichotomous_of WellOrderingRel v.1 v'.1 with h3 | h3 | h3
      · exact c2 h3
      · exact a1 h3
      · exact c1 h3
    have a3 : conjOf v.1 ≠ v'.1 := by
      intro h
      apply a2
      rw [← h, conjOf_conjOf]
    have a4 : conjOf v.1 ≠ conjOf v'.1 := by
      intro h
      apply a1
      have := congrArg conjOf h
      rwa [conjOf_conjOf, conjOf_conjOf] at this
    exact ⟨a1, a2, a3, a4⟩
  · have hv' : v.1 ∈ Tw.S := by
      have : v ∈ Finset.subtype Chosen Tw.S := hv
      exact Finset.mem_subtype.1 this
    have hsp : IsSplitPlace k v.1 := by
      rcases Finset.mem_union.1 hv' with h | h
      · exact (Tw.splitD _ h).1
      · exact (Tw.splitF _ h).1
    show conjOf v.1 ≠ v.1
    rw [conjOf_eq]
    exact hsp _ (isConjugatePlace_cw v.1)
end ArtinGaloisProofs.MeanTestSpectralIdentity
