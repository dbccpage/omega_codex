import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.IdeleCharacter
set_option autoImplicit false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.GaloisCharOfHecke
variable {k : Fld} [NumberField k] {M : Type} [CommGroup M] {S : Finset (HeightOneSpectrum (𝓞 k))}
  {χ : ∀ w : HeightOneSpectrum (𝓞 k), (w.adicCompletionIntegers k)ˣ →* M}

lemma infinite_mem_unitIdeles (x : ({w : InfinitePlace k // w.IsReal} → ℝˣ) × ({w : InfinitePlace k // w.IsComplex} → ℂˣ)) :
    ((x, 1) : IdeleGroup₄ k) ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k))) :=
  mem_idelesUnitOutside₂.2 fun v _ => by rw [ideleComponent_infinite_eq_one₂, Units.val_one, map_one]

lemma unitIdeleCharacter_infinite (x : ({w : InfinitePlace k // w.IsReal} → ℝˣ) × ({w : InfinitePlace k // w.IsComplex} → ℂˣ)) :
    unitIdeleCharacter S χ ⟨(x, 1), infinite_mem_unitIdeles x⟩ = 1 := by
  rw [unitIdeleCharacter_apply]
  refine Finset.prod_eq_one fun w _ => ?_
  have : evU w ⟨((x, 1) : IdeleGroup₄ k), infinite_mem_unitIdeles x⟩ = 1 := Subtype.ext (ideleComponent_infinite_eq_one₂ w x)
  rw [this, map_one, map_one]

lemma mu_inf (hU : IsTrivialOnGlobalUnits S χ)
    (x : ({w : InfinitePlace k // w.IsReal} → ℝˣ) × ({w : InfinitePlace k // w.IsComplex} → ℂˣ)) :
    mu hU ((x, 1) : IdeleGroup₄ k) = 1 := by
  rw [mu_eq_unitIdeleCharacter_pow hU _ (infinite_mem_unitIdeles x), unitIdeleCharacter_infinite, one_pow]

lemma continuous_unitIdeleCharacter [TopologicalSpace M] [ContinuousMul M] (hc : ∀ w, Continuous (χ w)) :
    Continuous (unitIdeleCharacter S χ) := by
  have : (unitIdeleCharacter S χ : IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k))) → M) = fun a => ∏ w ∈ S, χ w (uo w (evU w a)) :=
    funext (unitIdeleCharacter_apply S χ)
  rw [this]
  exact continuous_finsetProd _ fun w _ => (hc w).comp ((continuous_uo w).comp (continuous_evU₃ w))

lemma mu_cont [TopologicalSpace M] [IsTopologicalGroup M] (hU : IsTrivialOnGlobalUnits S χ) (hc : ∀ w, Continuous (χ w)) :
    Continuous (mu hU) := by
  refine continuous_of_continuousAt_one _ ?_
  have hon : ContinuousOn (mu hU) (IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k))) : Set (IdeleGroup₄ k)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k))) : Set (IdeleGroup₄ k)).domRestrict (mu hU) =
        fun a => unitIdeleCharacter S χ a ^ (ClassFieldsTheory.H.ZZ k).index := funext fun a => mu_eq_unitIdeleCharacter_pow hU a a.2
    rw [this]
    exact (continuous_unitIdeleCharacter hc).pow _
  exact hon.continuousAt ((isOpen_idelesUnitOutside _).mem_nhds (one_mem _))

lemma val_unit (w : HeightOneSpectrum (𝓞 k)) (b : (w.adicCompletionIntegers k)ˣ) :
    Valued.v (((b : w.adicCompletionIntegers k) : FinitePlaceCompletion w)) = 1 := by
  have h1 : Valued.v (((b : w.adicCompletionIntegers k) : FinitePlaceCompletion w)) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (b : w.adicCompletionIntegers k).2
  have h2 : Valued.v ((((b⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : FinitePlaceCompletion w)) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 ((b⁻¹ : (w.adicCompletionIntegers k)ˣ) :
      w.adicCompletionIntegers k).2
  have h3 : Valued.v (((b : w.adicCompletionIntegers k) : FinitePlaceCompletion w)) *
      Valued.v ((((b⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : FinitePlaceCompletion w)) = 1 := by
    rw [← map_mul, show ((b : w.adicCompletionIntegers k) : FinitePlaceCompletion w) *
        (((b⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : FinitePlaceCompletion w) =
        (((b * b⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : FinitePlaceCompletion w) from rfl, mul_inv_cancel]
    simp
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have := mul_lt_one_of_lt_of_le hlt h2
  rw [h3] at this
  exact lt_irrefl _ this

abbrev tK (w : HeightOneSpectrum (𝓞 k)) : (w.adicCompletionIntegers k)ˣ →* (w.adicCompletion k)ˣ :=
  Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom

lemma atF_mem_unitIdeles (w : HeightOneSpectrum (𝓞 k)) (c : (FinitePlaceCompletion w)ˣ) (hc : Valued.v (c : FinitePlaceCompletion w) = 1) :
    atF w c ∈ IdelesUnitOutside₂ (∅ : Set (HeightOneSpectrum (𝓞 k))) :=
  mem_idelesUnitOutside₂.2 fun v _ => by
    rw [coe_ideleComponent₃]
    by_cases h : v = w
    · subst h; rw [(localIdele_spec v c).2.1]; exact hc
    · rw [(localIdele_spec w c).2.2 v h]; simp

lemma mu_localUnit_eq_pow (hU : IsTrivialOnGlobalUnits S χ) (hS : ∀ w ∉ S, χ w = 1) (w : HeightOneSpectrum (𝓞 k))
    (b : (w.adicCompletionIntegers k)ˣ) : mu hU (atF w (tK w b)) = χ w b ^ (ClassFieldsTheory.H.ZZ k).index := by
  have hc1 : Valued.v ((tK w b : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = 1 := val_unit w b
  rw [mu_eq_unitIdeleCharacter_pow hU _ (atF_mem_unitIdeles w _ hc1)]
  congr 1
  rw [unitIdeleCharacter_apply]
  have hv : ∀ v ∈ S, v ≠ w → χ v (uo v (evU v ⟨_, atF_mem_unitIdeles w _ hc1⟩)) = 1 := fun v _ hv => by
    have : evU v ⟨_, atF_mem_unitIdeles w _ hc1⟩ = 1 := Subtype.ext (Units.ext (by
      show ((evI v (atF w (tK w b)) : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) = ((1 : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v)
      rw [coe_ideleComponent₃, (localIdele_spec w _).2.2 v hv, Units.val_one]))
    rw [this, map_one, map_one]
  have hw : uo w (evU w ⟨_, atF_mem_unitIdeles w _ hc1⟩) = b := Units.ext (Subtype.ext (by
    show ((evI w (atF w (tK w b)) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = ((b : w.adicCompletionIntegers k) : FinitePlaceCompletion w)
    rw [coe_ideleComponent₃, (localIdele_spec w _).2.1]
    rfl))
  by_cases hmem : w ∈ S
  · rw [Finset.prod_eq_single_of_mem w hmem hv, hw]
  · rw [Finset.prod_eq_one fun v hv' => hv v hv' fun e => hmem (e ▸ hv'), hS w hmem]
    rfl

end ArtinGaloisProofs.GaloisCharOfHecke
