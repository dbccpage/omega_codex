import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.CharacterTwist
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.DegreeOneSection

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def SectionNonzeroAtFixedTranslate : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ (n : ℕ) (A : T.M) (f : T.M → Ω), 2 ≤ n → T.IsFixedOverSubfield L A →
    f ∈ T.Sec L n A → f ≠ 0 → ∀ F : Finset T.M, ∃ Y, T.IsFixedOverSubfield L Y ∧ ∀ X ∈ F, f (X + Y) ≠ 0

theorem translationStabilizer_of_sectionNonzeroAtFixedTranslate (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hPt : SectionNonzeroAtFixedTranslate) : S1 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L hL n A f hn hA hf hf0 t η a hfa
  obtain ⟨L', hL', hle, ht⟩ := ThetaSectionValuesAtFixedPoints.exists_closed_extension_isRationalPoint hp hU T hT L hL t
  have hfL' := (hS0b p K k Ω hp hU h T hT L hL n A f hn hA hf).2.1 L' hL' hle
  have hAL' : T.IsFixedOverSubfield L' A := fun σ hσ => hA σ (fun c hc => hσ c (hle hc))
  have hψ := CharacterTwistedTheta.character_mul_theta_mem_degreeOneSections hS0a hS0b hS0c hp hU T hT L' hL' hn hAL' hfL' ht η a hfa
    (hPt p K k Ω hp hU h T hT L' hL' n A f hn hAL' hfL' hf0)
  obtain ⟨b, -, hb⟩ := hT.o10 L' (n • t) _ hL' (fun σ hσ => by rw [smul_comm, ht σ hσ]) hψ
  exact AdditiveCharacterUnits.nsmul_mem_lattice_of_twist_eq_translate hp T hT n t η b (fun X => hb X)

end PadicSections.G.ThetaVarieties
