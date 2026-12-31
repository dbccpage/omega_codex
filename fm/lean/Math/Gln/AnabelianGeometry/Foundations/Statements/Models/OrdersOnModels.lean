import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)
section D
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
def GaussModel.IsResidueOrder (h : F) (s : M.SpecialFibrePlace → ℤ) : Prop := ∀ i, ∃ c E, IsPrincipalDivisorOf (M.red i (algebraMap Ω F c * h)) E ∧ ∀ W, s ⟨i, W⟩ = E W
def GaussModel.IsSupportedOverGoodPoints (E : HDiv Ω F) : Prop := ∀ Q ∈ E.support, ∃ w, M.Gd w ∧ M.PlaceReducesTo₂ Q w
def GaussModel.dg (E : HDiv Ω F) (i : Fin M.n) : ℤ := E.sum fun Q m => if ∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0
def GaussModel.ValuationRangeLe (M' : GaussModel b F) : Prop := Set.range M.V ⊆ Set.range M'.V
def HasDivisibleDivisor₂ (Ω : Type) [Field Ω] [Algebra Ω F] (p : ℕ) (f : F) : Prop := ∃ E : HDiv Ω F, IsPrincipalDivisorOf f (p • E)
def GaussModel.IsResiduallyPthPower (p : ℕ) (f : F) : Prop := ∀ i, ∃ h ≠ 0, (M.V i).valuation (h ^ p / f - 1) < 1
def GaussModel.HasLocalRoots (p : ℕ) : Prop := ∀ f, HasDivisibleDivisor₂ Ω p f → M.IsResiduallyPthPower p f → ∀ w, ∃ h, (∀ w', M.SameChartValues w w' → (M.V w'.1).valuation (h ^ p / f - 1) < 1) ∧ ∀ Q, M.PlaceReducesTo₂ Q w → h ^ p / f ∈ Q.1
def GaussModel.IsFlow₂ {A : Type} [AddCommGroup A] (s : M.SpecialFibrePlace → A) : Prop := (∀ w, M.Gd w → s w = 0) ∧ (∀ w, ∑ᶠ w' ∈ {w' | M.SameChartValues w w'}, s w' = 0) ∧ ∀ i, ∑ᶠ W, s ⟨i, W⟩ = 0
def GaussModel.IsSeminormal : Prop := ∀ u, u = M.t ∨ u = M.t⁻¹ → ∀ g : ∀ i, M.Fb i, (∀ w : M.SpecialFibrePlace, M.red w.1 u ∈ w.2.1 → ∃ c, ∀ w', M.SameChartValues w w' → Val w'.2 (g w'.1) c) →
  ∃ x ∈ IntegralOverChart b u, ∀ i, M.red i x = g i
def GaussModel.IsInheritedBadPlace (M' : GaussModel b F) (w' : M'.SpecialFibrePlace) : Prop := ∃ w : M.SpecialFibrePlace, ¬ M.Gd w ∧ M.V w.1 = M'.V w'.1 ∧ ∀ x, M.red w.1 x ∈ w.2.1 ↔ M'.red w'.1 x ∈ w'.2.1
def GaussModel.LargerModelsSeminormal : Prop := ∀ M' : GaussModel b F, M.ValuationRangeLe M' → M'.IsSeminormal ∧ (∀ i, M'.V i ∉ Set.range M.V → IsGenus κ (M'.Fb i) 0) ∧
  ∀ (N : ℕ) (s : M'.SpecialFibrePlace → ZMod N), M'.IsFlow₂ s → (∀ w, M.IsInheritedBadPlace M' w → s w = 0) → s = 0
end D
def GaussModelUnitStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (u : F) w Q (c : b.O), (∀ V, LiesOverGaussPoint₂ b u V → V ∈ Set.range M.V) → M.PlaceReducesTo₂ Q w → Val Q u c.1 → (∀ Q', M.PlaceReducesTo₂ Q' w → u ∈ Q'.1) ∧ ∀ w', M.SameChartValues w w' → u ∈ M.V w'.1
def M5x : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (t : F) (n : ℕ) (c r : Fin (n + 1) → Ω), IsFunField Ω F → Transcendental Ω t → (∀ i, r i ≠ 0) →
  ∃ t' ∈ Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1})), Transcendental Ω t' ∧
    ∀ V, LiesOverGaussPoint₂ b t' V ↔ ∃ i σ c', IsIsometryFixingField k σ ∧ b.j c' = σ (b.j (c i)) ∧ LiesOverGaussPoint₂ b ((t - algebraMap Ω F c') / algebraMap Ω F (r i)) V
def ValuesOutsideConstantValues : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (p : ℕ) (f : F) (ν : AbsoluteValue F ℝ), IsFunField Ω F → p.Prime → p ≠ l → IsNonarchimedean ν → (∀ c, ν (algebraMap Ω F c) = ‖b.j c‖) → f ≠ 0 →
  (∀ M : GaussModel b F, M.IsResiduallyPthPower p f) → ∃ h, ν (h ^ p / f - 1) < 1
def Lc : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (p : ℕ) (f : F), IsFunField Ω F → p.Prime → p ≠ l → HasDivisibleDivisor₂ Ω p f → (∀ M : GaussModel b F, M.IsResiduallyPthPower p f) →
  ∃ (H : Finset F), ∃ δ < (1 : ℝ), ∀ Q : HPlace Ω F, ∃ h ∈ H, ∃ c, Val Q (h ^ p / f - 1) c ∧ ‖b.j c‖ ≤ δ
def FunctionFieldModelStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (p : ℕ), IsFunField Ω F → p.Prime → p ≠ l → ∃ M : GaussModel b F, ∀ M', M.ValuationRangeLe M' → M'.HasLocalRoots p
def GraphFlowStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (E V V' : Type) [Fintype E] [Fintype V] [Fintype V'] (a : E → V) (a' : E → V'),
  ((∀ (S : Set V) (S' : Set V'), (∀ e, a e ∈ S ↔ a' e ∈ S') → (S = ∅ ∧ S' = ∅) ∨ (S = Set.univ ∧ S' = Set.univ)) → Nonempty V' → ∃ t : ℕ,
    t + Fintype.card V + Fintype.card V' = Fintype.card E + 1 ∧ Nat.card {s : E → ZMod p // (∀ v, ∑ e with a e = v, s e = 0) ∧ ∀ v, ∑ e with a' e = v, s e = 0} = p ^ t ∧
    (AddSubgroup.closure {s : E → ZMod p | (∃ c, s = c ∘ a) ∨ ∃ c, s = c ∘ a'}).index = p ^ t) ∧
  ((∀ s : E → ZMod p, (∀ v, ∑ e with a e = v, s e = 0) → (∀ v, ∑ e with a' e = v, s e = 0) → s = 0) → ∀ (A : Type) [AddCommGroup A] (s : E → A),
    (∃ c c', s = c ∘ a + c' ∘ a') ∧ ((∀ v, ∑ e with a e = v, s e = 0) → (∀ v, ∑ e with a' e = v, s e = 0) → s = 0))
def GaussModelExponentStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p t : ℕ) (g : ℤ) (g' : Fin M.n → ℤ), p.Prime → IsGenus Ω F g → (∀ i, IsGenus κ (M.Fb i) (g' i)) → Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} = p ^ t →
  t + ∑ i, g' i ≤ g ∧ (t + ∑ i, g' i = g → M.IsSeminormal)
def ModelDivisibleDivisorStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p t : ℕ) (g : ℤ) (g' : Fin M.n → ℤ), p.Prime → p ≠ l → IsGenus Ω F g → (∀ i, IsGenus κ (M.Fb i) (g' i)) → M.HasLocalRoots p →
  Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} = p ^ t → t + ∑ i, g' i = g ∧ ∀ s : M.SpecialFibrePlace → ZMod p, M.IsFlow₂ s → ∃ f s', HasDivisibleDivisor₂ Ω p f ∧ M.IsResidueOrder f s' ∧ ∀ w, s w = s' w
def S3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ), IsFunField Ω F → ∃ M : GaussModel b F, ∀ M', M.ValuationRangeLe M' → M'.LargerModelsSeminormal
def OnA : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (h : F) E s (N : ℕ), M.IsSeminormal → 0 < N → IsPrincipalDivisorOf h E → M.IsSupportedOverGoodPoints E → M.IsResidueOrder h s → (∀ w, ¬ M.Gd w → (N : ℤ) ∣ s w) →
  ∃ x E', IsPrincipalDivisorOf x E' ∧ M.IsSupportedOverGoodPoints E' ∧ ∀ i, N * M.dg E' i = M.dg E i
def OnB : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), (∀ x, x ∈ M.SameComponentClasses ↔ ∃ E, M.IsSupportedOverGoodPoints E ∧ (∀ i, M.dg E i = 0) ∧ x = QuotientAddGroup.mk E) ∧ (M.LargerModelsSeminormal → ∀ M', M.ValuationRangeLe M' → M'.SameComponentClasses ≤ M.SameComponentClasses)
def GaussModelSubfieldStatementA : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ Q, Ac b.j k τ → ∃ (M' : GaussModel b F) (w : _), M.ValuationRangeLe M' ∧ (∀ σ, IsIsometryFixingField k σ → (τ σ).σ M'.t = M'.t) ∧ M'.Gd w ∧ M'.PlaceReducesTo₂ Q w
def GaussModelSubfieldStatementB : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) Q Q', Ac b.j k τ → M.LargerModelsSeminormal → ∃ N > (0 : ℕ), N • df Q Q' ∈ M.SameComponentClasses
def HS : Prop := NoDefect₂ → SR
section N
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
def GaussModel.IsDenseSpanAtPart (i : Fin M.n) : Prop := ∃ y : Fin (Module.finrank κ⟮M.red i M.t⟯ (M.Fb i)) → F, ∀ x, ∀ c ≠ (0 : Ω), ∃ r : _ → Ω⟮M.t⟯,
  (M.V i).valuation (x - ∑ s, (r s : F) * y s) ≤ (M.V i).valuation (algebraMap Ω F c)
end N
def BB : Prop := ∀ (l : ℕ) (κ F : Type) [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F], l.Prime → CharP κ l → Countable κ → IsFunField κ F →
  ∃ (I : Type) (x : I → F) (e : Module.Basis (Option (I × ℕ)) κ F), e none = 1 ∧ ∀ s j, e (some (s, j)) = x s ^ l ^ j
def OrthonormalPowers : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) i (I : Type) (x : I → M.Fb i) (e : Module.Basis (Option (I × ℕ)) κ (M.Fb i)), M.IsDenseSpanAtPart i → e none = 1 → (∀ s j, e (some (s, j)) = x s ^ l ^ j) →
  ∃ y : I → F, (∀ s, y s ∈ M.V i ∧ M.red i (y s) = x s) ∧ ∀ z, ∀ c ≠ (0 : Ω), ∃ (a : I × ℕ →₀ Ω) (a₀ : Ω),
    (M.V i).valuation (z - algebraMap Ω F a₀ - a.sum fun q d => d • y q.1 ^ l ^ q.2) ≤ (M.V i).valuation (algebraMap Ω F c)
def KummerNormalFormOnModel : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) i (u : F) (π : Ω), M.IsDenseSpanAtPart i → u ≠ 0 → IsPrimitiveRoot (1 + π) l → ∃ (w z : F) (c d : Ω), w ≠ 0 ∧ z ∈ M.V i ∧ u = w ^ l * (algebraMap Ω F d + c • z) ∧
  ((d = 1 ∧ ‖b.j c‖ < ‖b.j π‖ ^ l) ∨ (d = 1 ∧ c = π ^ l ∧ ∀ h, h ^ l - h ≠ M.red i z) ∨
    (((d = 0 ∧ c = 1) ∨ (d = 1 ∧ ‖b.j π‖ ^ l < ‖b.j c‖ ∧ ‖b.j c‖ < 1)) ∧ ∀ h, h ^ l ≠ M.red i z))
def N5 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (F' : Type) [Field F'] [Algebra Ω F'] [Algebra F F'] [IsScalarTower Ω F F'] (M' : GaussModel b F') i i', M'.t = algebraMap F F' M.t →
  (∀ j, (M'.V j).comap (algebraMap F F') = M.V i ↔ j = i') → M.IsDenseSpanAtPart i → IsGalois F F' → Module.finrank F F' = l →
  Module.finrank κ⟮M'.red i' M'.t⟯ (M'.Fb i') = l * Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) ∧ M'.IsDenseSpanAtPart i'
def N6 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) i, IsGalois Ω⟮M.t⟯ F → (∀ g : F ≃ₐ[Ω⟮M.t⟯] F, (∀ x ∈ M.V i, (M.V i).valuation (g x - x) < 1) → ∃ n : ℕ, g ^ l ^ n = 1) ∧
  ∀ x, (∀ g : F ≃ₐ[Ω⟮M.t⟯] F, (∀ y, g y ∈ M.V i ↔ y ∈ M.V i) → g x = x) → ∀ c ≠ (0 : Ω), ∃ r ∈ Ω⟮M.t⟯, (M.V i).valuation (x - r) ≤ (M.V i).valuation (algebraMap Ω F c)
end PadicSections.G.LocalCurveModels
