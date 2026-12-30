import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldDescent.Main

noncomputable section

namespace PadicSections
namespace G

def IsOrderTwentyOneChar {F : Type} [Field F] (χ : F → AlgebraicClosure ℚ) : Prop :=
  χ 0 = 0 ∧ χ 1 = 1 ∧ (∀ a b, χ (a * b) = χ a * χ b) ∧ ∀ a, a ≠ 0 → (χ a = 1 ↔ a ^ 3 = 1)

def TwistedKloostermanSum {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) (t : F) :
    AlgebraicClosure ℚ :=
  ∑ x : F, ψ (x + t * x⁻¹) * χ x

def NormalizedKloostermanSq {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) (a : F) :
    AlgebraicClosure ℚ :=
  TwistedKloostermanSum ψ χ (a ^ 21) ^ 2 / (64 * χ (a ^ 21))

def ArtinSchreierIsotypicFamily : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 →
  ∀ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar 2 ψ → IsOrderTwentyOneChar χ → ∀ c d : F, d ≠ 0 →
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E)
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E), IsIntegralUnramifiedOffInfty l V ∧
    ∀ t₀ : F, c + d * t₀ ≠ 0 → ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w →
        algebraMap E (AlgebraicClosure E) (HE.tau V g) = ι (NormalizedKloostermanSq ψ χ (c + d * t₀))

def KloostermanSumValues : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 →
  ∀ (PP : ValuationSubring (AlgebraicClosure ℚ)),
    PP.valuation ((2 : ℕ) : AlgebraicClosure ℚ) < 1 →
  ∃ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar 2 ψ ∧ IsOrderTwentyOneChar χ ∧
    ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧ NormalizedKloostermanSq ψ χ 1 ∈ PP ∧ NormalizedKloostermanSq ψ χ g ∉ PP

def UnramifiedRepCharTwo : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
  ∀ (F : Type) [Field F] [Finite F] [CharP F 2]
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E), IsIntegralUnramifiedOffInfty l V →
    (∀ (w₀ w₁ : ValuationSubring (HE.Cl (RatFunc F))) (g₀ g₁ : HE.GK (RatFunc F)),
      w₀ ≠ ⊤ → w₁ ≠ ⊤ → w₀.valuation (HE.ratFuncVariableInClosure (F := F)) < 1 →
      w₁.valuation (HE.ratFuncVariableInClosure (F := F) - 1) < 1 → HE.FrobAt g₀ w₀ → HE.FrobAt g₁ w₁ →
      HE.tau V g₀ ≠ HE.tau V g₁) →
    HasFiniteInertiaAtInfty V

theorem hh2_of_leaves (hF : ArtinSchreierIsotypicFamily) (hS : KloostermanSumValues) (hI : UnramifiedRepCharTwo) : ArtinSchreierFamilyCharTwo := by
  intro l _ hl PP hPP
  apply rankTwoRepLevelCoverDescent_holds l 2 Nat.prime_two hl PP hPP
  letI : Fintype (GaloisField 2 6) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 6) = 64 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 6 (by norm_num)]; norm_num
  obtain ⟨ψ, χ, hψ, hχ, g, hg0, hg1, hT1, hTg⟩ := hS (GaloisField 2 6) hcard PP hPP
  obtain ⟨E, _, _, _, _, _, ι, V, hV, htau⟩ :=
    hF l hl (GaloisField 2 6) hcard ψ χ hψ hχ 1 (g - 1) (sub_ne_zero.2 hg1)
  have h0 : ∀ w : ValuationSubring (HE.Cl (RatFunc (GaloisField 2 6))), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := GaloisField 2 6)) < 1 → ∀ g', HE.FrobAt g' w →
      algebraMap E (AlgebraicClosure E) (HE.tau V g') = ι (NormalizedKloostermanSq ψ χ 1) := by
    intro w hw hv g' hg'
    have := htau 0 (by simp) w hw (by simpa using hv) g' hg'
    simpa using this
  have h1 : ∀ w : ValuationSubring (HE.Cl (RatFunc (GaloisField 2 6))), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := GaloisField 2 6) - 1) < 1 → ∀ g', HE.FrobAt g' w →
      algebraMap E (AlgebraicClosure E) (HE.tau V g') = ι (NormalizedKloostermanSq ψ χ g) := by
    intro w hw hv g' hg'
    have := htau 1 (by simpa using hg0) w hw (by simpa using hv) g' hg'
    simpa using this
  refine ⟨GaloisField 2 6, inferInstance, inferInstance, inferInstance, E, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ι, V, hV, ?_, ?_, ?_⟩
  · apply hI l hl (GaloisField 2 6) E V hV
    intro w₀ w₁ g₀ g₁ hw₀ hw₁ hv₀ hv₁ hg₀ hg₁ heq
    have a := h0 w₀ hw₀ hv₀ g₀ hg₀
    have b := h1 w₁ hw₁ hv₁ g₁ hg₁
    rw [heq] at a
    rw [a] at b
    exact hTg (ι.injective b ▸ hT1)
  · intro w hw hv g' hg'
    exact ⟨_, hT1, (h0 w hw hv g' hg').symm⟩
  · rintro w hw hv g' hg' ⟨y, hy, hey⟩
    rw [h1 w hw hv g' hg'] at hey
    exact hTg (ι.injective hey ▸ hy)

end G
end PadicSections
