import Gln.AnabelianGeometry.Foundations.Statements.Places.SmallerCurve
import Gln.AnabelianGeometry.Foundations.Algebra.PadicExponents.CompatibleSystems
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.OrderAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def Cov (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) (X' Y' : Cv K) (C' : Subgroup (HE.GK K × HE.GK K)) (a' : ℕ) : Prop := X'.IsAdmissibleCurve p a' ∧ Y'.IsAdmissibleCurve p a' ∧
  Cor p l X' Y' C' ∧ C' ≤ C ∧ GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Y' ∧ X.F ≤ X'.F ∧ Y.F ≤ Y'.F ∧ (∀ w, Gd X'.F X'.S w → Gd X.F X.S w) ∧ ∀ w, Gd Y'.F Y'.S w ↔ Gd Y.F Y.S w
def CoversByFinitelyManyElements : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C _ => ∀ (T : Finset (HE.Cl K)) (a₀ : ℕ), 1 ≤ a₀ → (∀ t ∈ T, ∀ g ∈ GeometricProLKernelSet p l Y, g t = t) → ∃ X' Y' C' a', a₀ ∣ a' ∧
  Cov p l X Y C X' Y' C' a' ∧ Y'.F.toSubfield = SubfieldWithFiniteConstants p ((Y.F : Set (HE.Cl K)) ∪ T) a' ∧ (∀ q ∈ C, q.2 ∈ Y'.G → q ∈ C') ∧
    ∀ q ∈ C, (∀ z, z ∈ Y'.F ↔ q.2 z ∈ Y'.F) → ∀ z, z ∈ X'.F ↔ q.1 z ∈ X'.F
def Rtn (C : Subgroup (HE.GK K × HE.GK K)) (X' : Cv K) (w : HE.Cl K) {τ : ℕ} (ξ : Fin τ → Option (HE.Cl K)) (q : HE.GK K × HE.GK K) (ζ : HE.Cl K) : Prop :=
  q ∈ C ∧ q.1 ∈ HE.barPart (K := K) p ⊤ ∧ (∀ z, z ∈ X'.F ↔ q.1 z ∈ X'.F) ∧ q.2 w = ζ * w ∧ ∀ t, ∃ t', ξ t' = (ξ t).map (ζ * ·)
def IsRootOfUnityCuspConfiguration (m : ℕ) {τ : ℕ} (ξ : Fin τ → Option (HE.Cl K)) : Prop := (∀ t c, ξ t = some c → c = 0 ∨ (∃ e : ℕ, c ^ l ^ e = 1) ∧ ∀ z, z ^ l ^ m = c ^ l ^ m → some z ∈ Set.range ξ) ∧
  ((∃ t, ξ t = none ∨ ξ t = some 0) → ∀ j : ℕ, ¬ l ^ m ∣ p ^ j + 1)
def HasPlusMinusOrderPattern (f₁ : ℕ) : Prop := 1 ≤ f₁ ∧ ∀ i : ℕ, ∃ n₀ : ℕ, ∀ j : ℕ, ((p : ZMod (l ^ n₀)) ^ j = 1 ∨ (p : ZMod (l ^ n₀)) ^ j = -1) ↔ f₁ * l ^ i ∣ j
def CharacterSumLineConsequence : Prop := ∀ p₀ l₀ : ℕ, ∃ m₀ : ℕ, ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C _ => p = p₀ → l = l₀ → ∀ X' Y' C' a' w (τ m f₁ : ℕ) (ξ : Fin τ → Option (HE.Cl K)),
  Cov p l X Y C X' Y' C' a' → IsLineWithRationalCusps p Y' a' w ξ → m₀ ≤ m → IsRootOfUnityCuspConfiguration p l m ξ → HasPlusMinusOrderPattern p l f₁ → (∃ (i : ℕ) (ξ' : _), CharacterSumRootsModLevel.Mob ξ ξ' ∧ ∀ t c, ξ' t = some c → c ^ p ^ (f₁ * l ^ i) = c) →
  (∃ q ζ, Rtn p C X' w ξ q ζ ∧ IsPrimitiveRoot ζ (l ^ m)) → ∃ (Z : HE.Cl K) (ep : ℤ) (h : Fin τ → (HE.Cl K)ˣ) (la : ℤ_[l]) (N B i₁ : ℕ),
    Z ∉ HE.kSet (K := K) p ∧ (ep = 1 ∨ ep = -1) ∧ 1 ≤ N ∧ (∀ q ζ, Rtn p C X' w ξ q ζ → q.1 Z = ζ * Z) ∧ (∀ t, (h t : HE.Cl K) ∈ X'.F) ∧
    (∀ t t', ∃ c ∈ HE.kSet (K := K) p, (h t : HE.Cl K) / h t' = c * (ln Z (ξ t) / ln Z (ξ t')) ^ (ep * N)) ∧ ∀ i, i₁ ≤ i →
      (∀ e t t', l ^ e ∣ p ^ (f₁ * l ^ i) - 1 → KummerCharactersAgreeUpToPower p l C' e ((ln w (ξ t) / ln w (ξ t')) ^ N) ((h t : HE.Cl K) / h t') (p ^ (f₁ * la.appr i))) ∧
      ∀ (r : ℕ) (n : Fin τ → ℤ), r.Prime → B < r → ∑ t, n t = 0 → ∀ s ∈ PPm p l 𝒪 r₀ θ X' Y' C' (r ^ (p ^ (f₁ * l ^ i) - 1).factorization r),
        (s.1 : HE.Cl K) / ∏ t, ln w (ξ t) ^ n t ∈ HE.kSet (K := K) p →
        IsPowerInSubfield X'.F (r ^ (p ^ (f₁ * l ^ i) - 1).factorization r) (s.2 ^ N / (∏ t, h t ^ n t) ^ p ^ (f₁ * la.appr i))
def E2b : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C a => InP p l (-1) → ∀ y, IsTripodCoordinate p Y a y → ∃ g ∈ ConstantFieldCompositum₄ p X, g ∉ HE.kSet (K := K) p ∧
  ∀ (b : ℕ) (s S ζ₁ ζ₂ : HE.Cl K), s ^ l ^ b = y → S ^ l ^ b = g → ζ₁ ^ l ^ b = 1 → ζ₂ ^ l ^ b = 1 → ζ₁ ≠ ζ₂ →
    (∀ q ∈ C, q.1 ∈ HE.barPart (K := K) p ⊤ → q.2 s = s → q.1 S = S) ∧ ∀ e : ℕ, ∃ (j : ℕ) (α β : HE.Cl K), α ∈ HE.kSet (K := K) p ∧ α ≠ 0 ∧ α ^ l ^ b = β ^ l ^ b ∧
      ((α / β) ^ p ^ j = ζ₁ / ζ₂ ∨ (α / β) ^ p ^ j = ζ₂ / ζ₁) ∧
      KummerCharactersAgreeUpToPower p l (C ⊓ (MulAction.stabilizer (HE.GK K) s).comap (MonoidHom.snd _ _)) e ((s - ζ₁) / (s - ζ₂)) ((S - α) / (S - β)) (p ^ j)
def E2c : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C a => InP p l (-1) → ∀ y, IsTripodCoordinate p Y a y → ∃ g ∈ ConstantFieldCompositum₄ p X, g ∉ HE.kSet (K := K) p ∧
  ∀ (b : ℕ) (s S ζ₁ ζ₂ : HE.Cl K), s ^ l ^ b = y → S ^ l ^ b = g → ζ₁ ^ l ^ b = 1 → ζ₂ ^ l ^ b = 1 → ζ₁ ≠ ζ₂ →
    (∀ q ∈ C, q.1 ∈ HE.barPart (K := K) p ⊤ → q.2 s = s → q.1 S = S) ∧ ∃ (κ : ℤ_[l]) (α β : HE.Cl K), InP p l κ ∧ α ∈ HE.kSet (K := K) p ∧ α ≠ 0 ∧
      α ^ l ^ b = β ^ l ^ b ∧ ((α / β) ^ κ.appr b = ζ₁ / ζ₂ ∨ (α / β) ^ κ.appr b = ζ₂ / ζ₁) ∧
      KummerCharactersAgreeLAdicPower p l (C ⊓ (MulAction.stabilizer (HE.GK K) s).comap (MonoidHom.snd _ _)) ((s - ζ₁) / (s - ζ₂)) ((S - α) / (S - β)) κ
def CoversByElementsReduction : Prop := MoreConstantsStatement → CorrespondenceConstructions → H6 → CoversByFinitelyManyElements
def CharacterSumThirdReduction₂ : Prop := ExistsResidueMapAndLift → TowerOfBasesAndSigns → CoversByFinitelyManyElements → CharacterSumLineConsequence → E3
def CharacterSumSecondReduction₂ : Prop := ExistsResidueMapAndLift → TowerOfBasesAndSigns → CoversByFinitelyManyElements → P2 → P2s → P2e → TwoCompatibleExponentSystems → CharacterSumLineConsequence → E2b
def CharacterSumFirstReduction : Prop := CoversByFinitelyManyElements → E2a → E2b → E2c
def ReductionOfCocycleEdges : Prop := CoversByFinitelyManyElements → E2a → CocycleEdgesTriangleOrStar → DisjointSupportFamiliesAgree → E2c → E2d
def CharacterSumSecondReduction : Prop := MoreConstantsStatement → KummerElementPairStatement → P2e
def CharacterSumThirdReduction : Prop := Br → H6 → E2a

end AffineCurveCorrespondences
end G
end PadicSections

end
