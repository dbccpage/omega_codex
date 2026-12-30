import Gln.AnabelianGeometry.Foundations.TraceFormula.Regulators.UnitRootSystem
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.ProjectiveLineConjugation
import Gln.AnabelianGeometry.Foundations.TraceFormula.Regulators.FiniteSetStatement
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.AbelianizedLayer
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.Part01

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open B HR AffineCurveCorrespondences FermatCoverSystems RamifiedWittVectors EulerProductAndPowerSums FunctionFieldLFunctionRoots MarkedLineTower₂ Classical

section
variable (p : ℕ) [Fact p.Prime] (E : IntermediateField (K0 p) (Ω0 p))

def Γ : Set (G0 p) := {g | g ∈ E.fixingSubgroup ∧ Ge p g}

def IsUnramifiedGeometricCharacter₂ {M : Type} [AddCommGroup M] [TopologicalSpace M] (l : G0 p → M) : Prop := ContinuousOn l (Γ p E) ∧
  (∀ g ∈ Γ p E, ∀ g' ∈ Γ p E, l (g * g') = l g + l g') ∧ ∀ w, ∀ i ∈ Γ p E, w ≠ ⊤ → HE.InertAt i w → l i = 0

def IsTwoAdicFirstHomology {r : ℕ} (l : G0 p → Fin r → ℤ_[2]) : Prop := IsUnramifiedGeometricCharacter₂ p E l ∧ Set.SurjOn l (Γ p E) Set.univ ∧ (∀ g ∈ GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p)), l g = 0) ∧
  ∀ (j : ℕ) (t : G0 p → ZMod (2 ^ j)), IsUnramifiedGeometricCharacter₂ p E t → ∀ g ∈ Γ p E, l g = 0 → t g = 0

def CjE (U : Set (G0 p)) : Set (G0 p) := {s | Ge p s ∧ ∀ g : G0 p, g⁻¹ * s * g ∈ U}

def IsNormalTowerLevel (E' : IntermediateField (K0 p) (Ω0 p)) : Prop := FiniteDimensional (K0 p) E' ∧ Algebra.IsSeparable (K0 p) E' ∧ E'.fixingSubgroup ≤ E.fixingSubgroup ∧ GeometricProLKernelSet p 2 (⟨E', ∅⟩ : Cv (K0 p)) = GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p)) ∧
  ∀ h ∈ E.fixingSubgroup, ∀ g ∈ E'.fixingSubgroup, h⁻¹ * g * h ∈ E'.fixingSubgroup

end

def H1E : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ E : IntermediateField (K0 p) (Ω0 p), FiniteDimensional (K0 p) E → ∃ r l, IsTwoAdicFirstHomology p E (r := r) l

def HurwitzHomologyRankFormula : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (E E' : IntermediateField (K0 p) (Ω0 p)) r r' l l', FiniteDimensional (K0 p) E → FiniteDimensional (K0 p) E' → Γ p E' ⊆ Γ p E → IsTwoAdicFirstHomology p E (r := r) l → IsTwoAdicFirstHomology p E' (r := r') l' → 3 ≤ r' → r' ≤ r →
  Γ p E' = Γ p E

def FirstHomologySubgroupStatement : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (E : IntermediateField (K0 p) (Ω0 p)) r l (U : Subgroup (G0 p)) a, FiniteDimensional (K0 p) E → IsTwoAdicFirstHomology p E (r := r) l → 3 ≤ r → IsOpen (U : Set (G0 p)) → U ≤ E.fixingSubgroup →
  Ge p a → (∀ s ∈ CjE p U, l (a⁻¹ * s * a) = l s) → a ∈ E.fixingSubgroup

def LcE : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ E : IntermediateField (K0 p) (Ω0 p), FiniteDimensional (K0 p) E → (∀ U : Subgroup (G0 p), IsOpen (U : Set (G0 p)) → GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p)) ⊆ U → ∃ E', IsNormalTowerLevel p E E' ∧ E'.fixingSubgroup ≤ U) ∧
  (∀ g, (∀ E', IsNormalTowerLevel p E E' → g ∈ E'.fixingSubgroup) → g ∈ GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p))) ∧
  ∀ E' : IntermediateField (K0 p) (Ω0 p), FiniteDimensional (K0 p) E' → E'.fixingSubgroup ≤ E.fixingSubgroup → GeometricProLKernelSet p 2 (⟨E', ∅⟩ : Cv (K0 p)) ⊆ GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p)) ∧ (GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p)) ⊆ E'.fixingSubgroup → GeometricProLKernelSet p 2 (⟨E', ∅⟩ : Cv (K0 p)) = GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p)))

def G2E : Prop := HPr fun p _ N => ∀ E : IntermediateField (K0 p) (Ω0 p), FiniteDimensional (K0 p) E → GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p)) ⊆ OrbifoldTripodKernel p N → ∃ E₀, IsNormalTowerLevel p E E₀ ∧
  ∀ (E' : IntermediateField (K0 p) (Ω0 p)) r l, FiniteDimensional (K0 p) E' → E₀ ≤ E' → IsTwoAdicFirstHomology p E' (r := r) l → 3 ≤ r

def CharactersExtendOverConstantTower : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (E : IntermediateField (K0 p) (Ω0 p)) r l, FiniteDimensional (K0 p) E → IsTwoAdicFirstHomology p E (r := r) l → ∃ a₀ ≥ 1, ∀ (j : ℕ) (f : (Fin r → ℤ_[2]) →+ ZMod (2 ^ j)), ∃ e₀,
  ∀ (a : ℕ) (E' : IntermediateField (K0 p) (Ω0 p)), 1 ≤ a → a₀ ∣ a → 2 ^ e₀ ∣ a → E'.toSubfield = SubfieldWithFiniteConstants p (E : Set (Ω0 p)) a →
    ∃ t : E'.fixingSubgroup →* Multiplicative (ZMod (2 ^ j)), IsOpen (t.ker : Set E'.fixingSubgroup) ∧
      ∀ g : E'.fixingSubgroup, Ge p g.1 → (t g).toAdd = f (l g.1)

def AdditiveCharacterFamilySelection : Prop := ∀ (H I : Type) [Group H] [Finite I] (r : ℕ) (a : I → H → Fin r → ℤ_[2]), (∀ i s s', a i (s * s') = a i s + a i s') →
  ∃ (s : H) (j : ℕ) (f : (Fin r → ℤ_[2]) →+ ZMod (2 ^ j)), ∀ i i', 2 • (f (a i s) - f (a i' s)) = 0 → a i = a i'

def RtE : Prop := ∀ (O I : Type) [CommRing O] [IsDomain O] [CharZero O] (j : ℕ) (ζ : O) (B B' : Finset I) (u u' : I → ZMod (2 ^ j)),
  IsPrimitiveRoot ζ (2 ^ j) → B.Nonempty → B'.Nonempty → (∀ x ∈ u '' B ∪ u' '' B', ∀ y ∈ u '' B ∪ u' '' B', 2 • (x - y) = 0 → x = y) →
  (B'.card : O) * ∑ c ∈ B, ζ ^ (u c).val = B.card * ∑ c ∈ B', ζ ^ (u' c).val → ∃ c ∈ B, ∃ c' ∈ B', u c = u' c'

def CsE : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (y : Ω0 p) (E : IntermediateField (K0 p) (Ω0 p)) (a₀ : ℕ), FiniteDimensional (K0 p) E → y ∈ E → 1 ≤ a₀ → ∃ (R : Finset (G0 p)) (e₀ : ℕ), ∀ e ≥ e₀, ∀ Z (E' : IntermediateField (K0 p) (Ω0 p)),
  LiR p Z y (2 ^ e) → E'.toSubfield = SubfieldWithFiniteConstants p (E : Set (Ω0 p)) (Nat.lcm a₀ (2 ^ e)) → (∀ c ∈ Z, ∃ b ∈ R, b⁻¹ * c ∈ E'.fixingSubgroup) ∧
  ∀ w S, ∃ B, IsDecompositionCosetTransversal p Z w ⟨E', S⟩ 1 B

def P3 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (y : Ω0 p) (E E' : IntermediateField (K0 p) (Ω0 p)), FiniteDimensional (K0 p) E → FiniteDimensional (K0 p) E' → y ∈ E → y ∉ HE.kSet (K := K0 p) p → E ≤ E' →
  (∀ w, ∀ i ∈ Γ p E, w ≠ ⊤ → HE.InertAt i w → i ∈ Γ p E') → (∀ a b : G0 p, ∃ g ∈ Γ p E, a⁻¹ * g ∉ Γ p E' ∧ b⁻¹ * g ∉ Γ p E') →
  ∃ a₀ ≥ 1, ∀ (a : ℕ) (E₁ : IntermediateField (K0 p) (Ω0 p)), a₀ ∣ a → E₁.toSubfield = SubfieldWithFiniteConstants p (E' : Set (Ω0 p)) a →
    (3 : ℕ∞) ≤ {v : ValuationSubring E₁ | ∃ w, TakesValueAt p w y (some 0) ∧ w.comap (algebraMap E₁ (Ω0 p)) = v}.encard

def LineTowerSingleLevel : Prop := HPr fun p _ N => ∀ (F E : IntermediateField (K0 p) (Ω0 p)) C, FiniteDimensional (K0 p) F → FiniteDimensional (K0 p) E → Cor p 2 (⟨F, ∅⟩ : Cv (K0 p)) ⟨E, ∅⟩ C →
  (∀ q ∈ C, q.1⁻¹ * q.2 ∈ OrbifoldTripodKernel p N) → ∃ E₀, IsNormalTowerLevel p E E₀ ∧ ∀ (E' : IntermediateField (K0 p) (Ω0 p)) r l, IsNormalTowerLevel p E E' → E₀ ≤ E' → IsTwoAdicFirstHomology p E' (r := r) l →
    ∃ β : G0 p, ∀ q ∈ C, q.1 ∈ CjE p {g | g ∈ E'.fixingSubgroup ∧ ∃ g' ∈ E'.fixingSubgroup, (g, g') ∈ C} → l (β⁻¹ * q.1 * β) = l q.2

def FirstHomologyOfKummerLayers : Prop := Br → AuxiliaryStatementTwentyEight → AbelianisedLayerKummer.TLs → AbelianisedLayerKummer.LayerIsFunctionField₃ → AbelianisedLayerKummer.LayerHomFreeOfRankTwoGenus → H1E
def HurwitzOfKummerLayers : Prop := Br → AuxiliaryStatementTwentyEight → AbelianisedLayerKummer.TLs → AbelianisedLayerKummer.LayerIsFunctionField₃ → AbelianisedLayerKummer.LayerHomFreeOfRankTwoGenus → HurwitzHomologyRankFormula
def FirstHomologySubgroupOfHurwitz : Prop := H1E → HurwitzHomologyRankFormula → FirstHomologySubgroupStatement
def GeometricSubgroupOfKummerLayers : Prop := Br → AuxiliaryStatementTwentyEight → AbelianisedLayerKummer.TLs → AbelianisedLayerKummer.LayerIsFunctionField₃ → AbelianisedLayerKummer.LayerHomFreeOfRankTwoGenus → FermatOpenGraph.Mem → H1E → LcE → G2E
def RegulatorSubgroupImplication : Prop := PuT → PfI → MoreConstantsStatement → CorrespondenceConstructions → TowerRegulators.TwoCharacterFamiliesExist → IsolatingCharacterExists → UnitRootDivisionProperty → RegulatorsFiniteSet → H1E → LcE → G2E → CharactersExtendOverConstantTower → AdditiveCharacterFamilySelection → RtE → CsE → P3 → LineTowerSingleLevel
def LineTowerConjugationOfParts : Prop := H1E → LcE → G2E → FirstHomologySubgroupStatement → LineTowerSingleLevel → LineTowerMapIsConjugation

end TowerRegulators
end G
end PadicSections
