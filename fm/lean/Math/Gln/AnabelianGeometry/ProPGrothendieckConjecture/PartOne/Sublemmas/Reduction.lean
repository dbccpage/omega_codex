import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part05

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (F : Type) [Field F] [Algebra Ω F]
def IsUnramifiedOnSpecialFibres (q : ℕ) : Prop := ∀ (M : GaussModel b F) f o, HasDivisibleDivisor₂ Ω q f → M.IsResidueOrder f o → ∀ w, (q : ℤ) ∣ o w
variable {b F}
def GeneraAddUp (M : GaussModel b F) : Prop := ∀ g (g' : Fin M.n → ℤ), IsGenus Ω F g → (∀ i, IsGenus κ (M.Fb i) (g' i)) → ∑ i, g' i = g
def ModelIndexCondition (M : GaussModel b F) (i : Fin M.n) : Prop := ∃ g, IsGenus Ω F g ∧ IsGenus κ (M.Fb i) g
variable (b F)
def Tr : Prop := ∃ M : GaussModel b F, ∀ M', M.ValuationRangeLe M' → GeneraAddUp M'
end
def B1 : Prop := ForAllModels fun l _ Ω _ F _ _ _ _ b M => ∀ q, q.Prime → q ≠ l → Module.finrank Ω⟮M.t⟯ F < q → IsUnramifiedOnSpecialFibres b F q → Tr b F
def C1 : Prop := ForAllModels fun l _ Ω _ F _ _ _ _ b M => ∀ q (F' : Type) [Field F'] [Algebra Ω F'] [Algebra F F'] [IsScalarTower Ω F F'] (c : PadicSections.O.CycCov (k := Ω) (F := F) q F') (M' : GaussModel b F'), q.Prime → q ≠ l → IsUnramifiedOnSpecialFibres b F q →
  M'.t = algebraMap F F' M.t → GeneraAddUp M → GeneraAddUp M' → ∃! i, ¬ ∃ h, (M.V i).valuation (h ^ q / c.f - 1) < 1
def C2 : Prop := ForAllModels fun l _ Ω _ F _ _ _ _ b _ => ∀ q, q.Prime → q ≠ l → IsUnramifiedOnSpecialFibres b F q → Tr b F → (∀ f, HasDivisibleDivisor₂ Ω q f → (∀ h : F, h ^ q ≠ f) → ∃ (F' : Type) (_ : Field F') (_ : Algebra Ω F') (_ : Algebra F F') (_ : IsScalarTower Ω F F')
  (c : PadicSections.O.CycCov (k := Ω) (F := F) q F'), c.f = f ∧ Tr b F') → ∃ (M : GaussModel b F) (i : _), ModelIndexCondition M i
def D1 : Prop := ForAllModels fun l _ _ _ F _ _ _ _ b M => ∀ i, ModelIndexCondition M i → ∃ (M' : GaussModel b F) (i' : _), ModelIndexCondition M' i' ∧ (∀ j, j = i') ∧ ∀ h, h ^ l ≠ M'.red i' M'.t
def D2 : Prop := ForAllModels fun _ _ _ κ _ _ _ _ _ b M => ∀ i, ModelIndexCondition M i → (∀ j, j = i) → ∀ u, u = M.t ∨ u = M.t⁻¹ → ∀ z, (∀ W : HPlace κ (M.Fb i), M.red i u ∈ W.1 → z ∈ W.1) → ∃ a ∈ IntegralOverChart b u, M.red i a = z
def ForAllBaseFieldData (R : ∀ (p : ℕ) [Fact p.Prime] (κ F : Type) [Field κ] [Field F] [Algebra (Qb p) F], ConstantFieldWithResidueMap p (Qb p) κ → IntermediateField (Qb p) F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ F : Type) [Field κ] [Field F] [Algebra (Qb p) F] (b : ConstantFieldWithResidueMap p (Qb p) κ) L, (∀ c, ‖b.j c‖ = ‖c‖) → ProPGrothendieck.Cv L ∅ → R p κ F b L
def A2 : Prop := ForAllBaseFieldData fun _ _ _ _ _ _ _ b L => ∀ q, ProPGrothendieck.MotivicMarkedExtensions.T1.K.DeepMembersAreFixed L q → IsUnramifiedOnSpecialFibres b L q
def D3 : Prop := ForAllBaseFieldData fun p _ _ _ _ _ _ b L => ∀ (M : GaussModel b L) i, ModelIndexCondition M i → (∀ j, j = i) → (∀ h, h ^ p ≠ M.red i M.t) → ProPGrothendieck.MotivicMarkedExtensions.T1.K.HasGoodModel₂ L M.t.1
def SubReductionImplications : Prop := (C1 → C2) ∧ (SecondReductionStatement₂ → A2) ∧ (D2 → D3) ∧ (A2 → B1 → C2 → D1 → D3 → ProPGrothendieck.MotivicMarkedExtensions.T1.K.FixedClassesGiveGoodModel)
end ProPGrothendieck.PlaceModelReduction.L.K
