import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part28

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Val IsPrincipalDivisorOf Fx)
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ)
def IsPowFixedConstantSize (g : Ω ≃+* Ω) (n : ℕ) (x : ℝ) : Prop := ∃ c ≠ 0, g c = c ∧ x = ‖b.j c‖ ^ n
def IsSizeAtPlace (s : ConstantPreservingAut₃ Ω F) (n : ℕ) (f : F) (Q : HPlace Ω F) (x : ℝ) : Prop := ∃ u, ∃ c ≠ 0, s.σ u = u ∧ Val Q (f * u ^ n) c ∧ x = ‖b.j c‖
def AutomorphismPredicateHolds (R : ConstantPreservingAut₃ Ω F → (Ω ≃+* Ω) → ℕ → F → Prop) : Prop := ∃ J, ∀ s g n f, OnK s g → (∀ c, ‖b.j (g c)‖ = ‖b.j c‖) → Fx J s → n ≠ 0 → s.σ f = f → HasDivisibleDivisor₂ Ω n f → R s g n f
end
def ForAllModels (T : ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ), GaussModel b F → Prop) : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] b M, T l Ω κ F b M
def SizesExistAndReciprocity : Prop := ForAllModels fun _ _ Ω _ F _ _ _ _ b _ => (∀ Q : HPlace Ω F, AutomorphismPredicateHolds b fun s g n f => ∃ x, IsSizeAtPlace b s n f Q x ∧ ∀ y, IsSizeAtPlace b s n f Q y → IsPowFixedConstantSize b g n (y / x)) ∧
  ∀ (h : F) (E : HDiv Ω F), IsPrincipalDivisorOf h E → AutomorphismPredicateHolds b fun s g n f => ∀ x : _ → ℝ, (∀ Q ∈ E.support, IsSizeAtPlace b s n f Q (x Q)) → IsPowFixedConstantSize b g n (E.prod fun Q m => x Q ^ m)
def DiscStatement₂ : Prop := ForAllModels fun _ _ _ _ _ _ _ _ _ b M => ∀ w Q Q', M.Gd w → M.PlaceReducesTo₂ Q w → M.PlaceReducesTo₂ Q' w → AutomorphismPredicateHolds b fun s g n f => ∀ x y, IsSizeAtPlace b s n f Q x → IsSizeAtPlace b s n f Q' y → IsPowFixedConstantSize b g n (y / x)
def RimStatement : Prop := ForAllModels fun _ _ Ω _ F _ _ _ _ b M => ∀ w : M.SpecialFibrePlace, ∃ (M' : GaussModel b F) (w₀ w₁ : M'.SpecialFibrePlace) (s : F) (c : Ω), c ≠ 0 ∧ ‖b.j c‖ < 1 ∧ M'.V w₀.1 = M.V w.1 ∧ (∀ x, M'.red w₀.1 x ∈ w₀.2.1 ↔ M.red w.1 x ∈ w.2.1) ∧ w₀.1 ≠ w₁.1 ∧
  (∀ w', M'.SameChartValues w₀ w' ↔ w' = w₀ ∨ w' = w₁) ∧ IsUnif w₀.2 (M'.red _ s) ∧ IsUnif w₁.2 (M'.red _ (c • s⁻¹)) ∧ ∀ Q, M'.PlaceReducesTo₂ Q w₀ → s ∈ Q.1 ∧ s⁻¹ ∈ Q.1
def OrderReadAtTwoPoints : Prop := ForAllModels fun _ _ _ _ _ _ _ _ _ b M => ∀ w : M.SpecialFibrePlace, ∃ Q Q' c, c ≠ 0 ∧ ‖b.j c‖ < 1 ∧ AutomorphismPredicateHolds b fun s g n f => ∀ o x y, M.IsResidueOrder f o → IsSizeAtPlace b s n f Q x → IsSizeAtPlace b s n f Q' y → IsPowFixedConstantSize b g n (y / x / ‖b.j c‖ ^ o w)
def FirstReductionStatement₃ : Prop := ForAllModels fun _ _ Ω _ F _ _ _ _ b _ => ∀ Q Q' : HPlace Ω F, ∃ N ≠ (0 : ℕ), N • df Q Q' ∈ ⨆ M : GaussModel b F, M.SameDiscClasses
def SecondReductionStatement₂ : Prop := ForAllModels fun _ _ _ _ _ _ _ _ _ b M => ∀ w : M.SpecialFibrePlace, ∃ c, c ≠ 0 ∧ ‖b.j c‖ < 1 ∧ AutomorphismPredicateHolds b fun _ g n f => ∀ o, M.IsResidueOrder f o → IsPowFixedConstantSize b g n (‖b.j c‖ ^ o w)
def ModelReductionImplications : Prop := (RimStatement → OrderReadAtTwoPoints) ∧ (SizesExistAndReciprocity → DiscStatement₂ → OrderReadAtTwoPoints → FirstReductionStatement₃ → SecondReductionStatement₂) ∧ (SecondReductionStatement₂ → ProPGrothendieck.MotivicMarkedExtensions.T1.Z.FixedClassOrdersAtSpecialPoint)
end ProPGrothendieck.PlaceModelReduction.L
