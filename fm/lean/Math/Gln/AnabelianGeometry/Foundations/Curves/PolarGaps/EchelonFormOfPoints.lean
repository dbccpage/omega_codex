import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.EchelonForm
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.PolarFunctionsStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.ResidueReduction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D1EG3
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}
theorem exists_isPivotGapEchelonDatum (h0 : L0) (X : DiscExpansionDatum M k τ r) (hfin : (PivotSet X)ᶜ.Finite) (hL : ∀ p ∈ PivotSet X, ∃ g, IsRegularOffDiscs X g ∧
    HasFinitePolarPart X g ∧ (∀ j i, X.e g j i ∈ IntegerSubring₃ k) ∧ (∀ j i, ‖X.e g j i‖ ≤ 1) ∧ po (X.e g) p = 1 ∧
    ∀ p' ∈ PivotSet X, PolarIndexOrder p < PolarIndexOrder p' → po (X.e g) p' = 0) : ∃ Γ fn, IsPivotGapEchelonDatum X Γ fn := by
  have hred := exists_reduced_pivot_function h0 X hL
  have hred2 : ∀ p ∈ PivotSet X, ∃ f, IsIntegralPolarFunction X f ∧ X.e f 0 0 = 0 ∧
      ∀ p' ∈ PivotSet X, po (X.e f) p' = if p' = p then 1 else 0 := by
    intro p hp
    obtain ⟨f, hf, hf1, hf0⟩ := hred _ p hp rfl
    obtain ⟨k', hk'⟩ := echelonSpanning_alg X f
    obtain ⟨c, hc, _⟩ := hk' 0 0
    refine ⟨f - algebraMap Ω F c, isIntegralPolarFunction_sub h0 X hf
      (isIntegralPolarFunction_const X c (hc ▸ hf.2.2.1 0 0) (hc ▸ hf.2.2.2 0 0)), ?_, fun p' hp' => ?_⟩
    · rw [echelonSpanning_sub h0, X.xp.1 c]
      simp [hc]
    · have hpo : po (X.e (f - algebraMap Ω F c)) p' = po (X.e f) p' := by
        unfold po
        rw [echelonSpanning_sub h0, X.xp.1 c]
        have : -((p'.2 : ℤ) + 1) ≠ 0 := by omega
        simp only [Pi.sub_apply]
        rw [if_neg this, sub_zero]
      rw [hpo]
      split_ifs with h
      · rw [h]; exact hf1
      · exact hf0 p' hp' h
  choose! fn0 hfn0 using hred2
  have hmem : ∀ p, p ∉ hfin.toFinset ↔ p ∈ PivotSet X := fun p => by simp
  have hz := isIntegralPolarFunction_zero h0 X
  refine ⟨hfin.toFinset, fun p => if p ∈ PivotSet X then fn0 p else 0, ?_⟩
  unfold IsPivotGapEchelonDatum IsEchelonDatum
  refine ⟨⟨fun p => ?_, fun p hp => ?_, fun p => ?_, fun p' hp' p hp => ?_, fun p j i => ?_, fun p j i => ?_,
    fun p => ?_⟩, fun a ha h1 hoff => norm_polar_coeff_lt_one_of_pivots h0 X a ha h1 (fun p hp => hoff p ((hmem p).2 hp))⟩
  · dsimp only; split_ifs with h
    · exact (hfn0 p h).1.1
    · exact hz.1
  · have h : p ∉ PivotSet X := fun h => (hmem p).2 h hp
    dsimp only; rw [if_neg h]; exact discExpansion_zero h0 X
  · dsimp only; split_ifs with h
    · exact (hfn0 p h).2.1
    · rw [discExpansion_zero h0 X]; rfl
  · rw [hmem] at hp' hp
    dsimp only; rw [if_pos hp]; exact (hfn0 p hp).2.2 p' hp'
  · dsimp only; split_ifs with h
    · exact (hfn0 p h).1.2.2.1 j i
    · exact hz.2.2.1 j i
  · dsimp only; split_ifs with h
    · exact (hfn0 p h).1.2.2.2 j i
    · exact hz.2.2.2 j i
  · dsimp only; split_ifs with h
    · exact (hfn0 p h).1.2.1
    · exact hz.2.1
end D1EG3
def GapsGivenPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) Q, IsDiscPlaceParametrization X Q → ∃ Γ fn, IsPivotGapEchelonDatum X Γ fn
theorem gapsGivenPoints_isAwayFromConstantTerms (h0 : L0) (hF : FinitelyManyGaps) (hL : PivotLiftGivenPoints) : GapsGivenPoints := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X Q hQ
  exact exists_isPivotGapEchelonDatum h0 X (hF l Ω κ F b M k τ hG r X) (hL l Ω κ F b M k τ hG r X Q hQ)
theorem existsGapPolarDatum_of4 (hP : PointsOverDiscs) (hE : GapsGivenPoints) (hM : ExpansionMultiplicative) (hR : ResidueSumGivenPoints) (hS : RegularOffDiscsEchelonExpansion) (hA : EchelonSumRegularOffDiscs) : ExistsGapPolarDatum := by
  intro l _ Ω κ F _ _ _ _ b M k τ hAc hG
  obtain ⟨k₀, hk₀⟩ := hP l Ω κ F b M k τ hAc hG
  refine ⟨k₀, fun k' hk' r X => ?_⟩
  obtain ⟨Q, hQ⟩ := hk₀ k' hk' r X
  obtain ⟨Γ, fn, h2⟩ := hE l Ω κ F b M k' τ hG r X Q hQ
  have h := h2.1
  exact ⟨DatumOfEchelon X Γ fn h (fun p p' => hM l Ω κ F b M k' τ hG r X _ _ (h.2.2.2.2.2.2 p) (h.2.2.2.2.2.2 p'))
    (fun p p' => hR l Ω κ F b M k' τ hG r X Q hQ _ _ (h.1 p) (h.1 p') (h.2.2.2.2.2.2 p) (h.2.2.2.2.2.2 p'))
    (hS l Ω κ F b M k' τ hG r X Γ fn h2), fn, fun p => rfl,
    fun a => ⟨hA l Ω κ F b M k' τ hG r X Γ fn h2 a, hS l Ω κ F b M k' τ hG r X Γ fn h2 a⟩⟩
end PadicSections.G.LocalCurveModels
