import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
def ST : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => ∀ x : Ideal (𝓞 M), IsPlaceOver₃ m x → ((p : 𝓞 M) ∉ x ∨ ∃ (E : Type) (_ : Field E) (_ : NumberField E), IsGalois ℚ E ∧ Nonempty (E →+* M) ∧ NumberFieldCase₂.P3 p E) → IsPlaceWithInfiniteOrbit m K x
def ForallUnramifiedSubfields (T : ∀ (p _ : ℕ) [Fact p.Prime] (K N : Type) [Field K] [Field N] [Algebra K N], IntermediateField K N → Prop) : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N], p ≠ 2 → p ∣ m → m ≠ 0 →
    ∀ M ∈ ({NumberFieldCase₂.MaxUnramifiedOutside {v | (m : 𝓞 K) ∈ v} ⊥, NumberFieldCase₂.SolublePart (NumberFieldCase₂.MaxUnramifiedOutside {v | (m : 𝓞 K) ∈ v} ⊥)} : Set (IntermediateField K N)), T p m K N M
def MaximalUnramifiedClosed : Prop := ForallUnramifiedSubfields fun p m _ K N _ _ _ M => IsGalois K M ∧ IsUnramifiedOutsideWithRoot p m K M N ∧ (NumberFieldCase₂.SolubleExtensionThreePlaces p → ∃ (E : Type) (_ : Field E) (_ : NumberField E), IsGalois ℚ E ∧ Nonempty (E →+* M) ∧ NumberFieldCase₂.P3 p E)
def StatementsAtAllPlacesOver : Prop := ForallUnramifiedSubfields fun p m _ K N _ _ _ M => (∀ x x' : Ideal (𝓞 M), IsPlaceOver₃ m x → IsPlaceOver₃ m x' → x ≠ x' → ∀ g ∈ CyclotomicKernel p K M, g • x = x → g • x' = x' → ∀ V : OpenNormalSubgroup (M ≃ₐ[K] M), ∃ n, ¬ p ∣ n ∧ g ^ n ∈ V) ∧
  ∀ w : Ideal (𝓞 N), IsPlaceOver₃ m w → ContinuousCharactersModN p (stabilizer (N ≃ₐ[M] N) w) = {1}
theorem statementsAtAllPlacesOver_of (ha : DecompositionGroupsMeetPrimeToP) (hb : CompletionsNoCyclicDegreeP) (st : ST) (uc : MaximalUnramifiedClosed) (hc : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → NumberFieldCase₂.SolubleExtensionThreePlaces p) : StatementsAtAllPlacesOver := by
  intro p m _ K N _ _ _ _ _ p2 pm m0 M i
  obtain ⟨_, cs, e⟩ := uc p m K N p2 pm m0 M i
  have s := fun x h => st p m K M N p2 pm m0 cs x h (.inr (e (hc p p2)))
  exact ⟨fun x x' a b => ha p m K M N p2 pm m0 cs x x' (s x a) (s x' b), fun w a => hb p m K M N p2 pm m0 cs w a.1
    (s _ ⟨have := a.1; CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w, by simpa using a.2⟩)⟩
def OfS : Prop := ClosedFieldProperties → LocalPowersAndCharacters → ST
end ProPGrothendieck.RestrictedRamification
