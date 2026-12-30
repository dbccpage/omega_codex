import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.Unipotence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.CurveWithGaloisAction
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.IntegerPolynomials

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
def E6b : Prop := H2 fun _ l _ _ k k' _ _ X X' z z' φ φ' => ∀ (s : k →+* k') (θ : X.L →+* X'.L), IsLabelledHomOver X X' s θ →
  IntermediateField.adjoin k' (Set.range θ) = ⊤ → (∀ x y : X.L, φ (algebraMap _ _ x) = algebraMap _ _ y →
    φ' (algebraMap _ _ (θ x)) = algebraMap _ _ (θ y)) → OuterActionsMatch l X X' φ φ'
def E6 : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (k k₁ : Type) [Field k] [Field k₁] [CharP k p], PadicSections.V.IsAlgebraicOverFiniteField k →
  ∀ (X : ℕ → Cu k (n + 1)) (φ : ∀ i, (X i).A ≃+* (X i).A) (d : ℕ → ℕ) (x : ∀ i, ℕ → (X i).L) (y : ℕ → CanonicalBasisIndex g n → k), (∀ i, InRigidRange g (X i) ∧ (X i).IsFrobeniusOfExponent₂ (p ^ d i) (φ i) ∧ (X i).IsCanonicalBasis g (x i) (y i)) →
  ∀ (U : Ultrafilter ℕ) (J : k₁ →+* UltralimitFunctionField.UP U fun _ => k) (y₁ : CanonicalBasisIndex g n → k₁), (U : Filter ℕ) ≤ Filter.cofinite → IsAlgClosed k₁ →
    (∀ a, J (y₁ a) = UltralimitFunctionField.mk U fun i => y i a) → (∃ (X₁ : Cu k₁ (n + 1)) (x₁ : _), InRigidRange g X₁ ∧ X₁.IsCanonicalBasis g x₁ y₁) ∧
    ∀ (X₁ : Cu k₁ (n + 1)) x₁, InRigidRange g X₁ → X₁.IsCanonicalBasis g x₁ y₁ → ∀ (z : k₁ ≃+* k₁) ψ, X₁.FixesLabelledPlacesOver ψ z →
      (∀ c (f : ℕ → k), J c = UltralimitFunctionField.mk U f → J (z c) = UltralimitFunctionField.mk U fun i => f i ^ p ^ d i) →
      ∀ τ : TestDatum l (n + 1), τ.b = 0 → τ.r = 0 → ∀ᶠ i in (U : Filter ℕ), cnt (X i) τ 1 (φ i) = cnt X₁ τ 1 ψ
def ReductionOfMaps : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → 2 ≤ n → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p],
  (∃ s : Finset k, Algebra.IsAlgebraic (Subfield.closure (s : Set k)) k) → ∀ X : Cu k n, IsHyperbolicCurveData k X.L X.A g X.S →
  HasCurveCyclicQuotientCounts k X.L X.A l g X.S → ∀ O : ValuationSubring k, InO k X.L X.A l X.S O →
  ∃ (Xb : Cu (IsLocalRing.ResidueField O) n) (W : ValuationSubring (twT k X.L X.A l (Set.range X.S)))
    (r : W →+* twT (IsLocalRing.ResidueField O) Xb.L Xb.A l (Set.range Xb.S))
    (be : towerGaloisGroup₂ k X.L X.A l (Set.range X.S) ≃ₜ* towerGaloisGroup₂ (IsLocalRing.ResidueField O) Xb.L Xb.A l (Set.range Xb.S)), GoodReductionData (Ab := Xb.A) l n g X.S O W Xb.S r be ∧
    ∀ (z : k ≃+* k) φ, X.FixesLabelledPlacesOver φ z → (∀ c, z c ∈ O ↔ c ∈ O) →
    ∃ (zb : IsLocalRing.ResidueField O ≃+* IsLocalRing.ResidueField O) (φb : _), Xb.FixesLabelledPlacesOver φb zb ∧ OuterActionsMatch l X Xb φ φb ∧
      (∀ c (h : c ∈ O) (h' : z c ∈ O), zb (IsLocalRing.residue O ⟨c, h⟩) = IsLocalRing.residue O ⟨z c, h'⟩) ∧
      ∀ (x x' : X.L) (h : algebraMap X.L _ x ∈ W) (y : Xb.L), φ (algebraMap _ _ x) = algebraMap _ _ x' → r ⟨_, h⟩ = algebraMap _ _ y →
        ∃ (h' : algebraMap X.L _ x' ∈ W) (y' : Xb.L), r ⟨_, h'⟩ = algebraMap _ _ y' ∧ φb (algebraMap _ _ y) = algebraMap _ _ y'
def ActionOfFixedConstants : Prop := ∀ (K : Type) [Field K] (g n : ℕ) (Y : Cu (HE.Cl K) (n + 1)) x y, InRigidRange g Y → Y.IsCanonicalBasis g x y →
  (∀ (s : HE.GK K) a, s (y a) = y a) → ∃ mA, CurveWithGaloisAction.IsCompatibleGaloisAction Y.S mA
def ReductionsOfMatchedFrobenius : Prop := ForAllCurveSystems (fun _ _ => True) fun p l g n K _ Β X ph _ _ => ∀ (Y : Cu (HE.Cl K) (n + 1)) mA, InRigidRange g Y → CurveWithGaloisAction.IsCompatibleGaloisAction Y.S mA →
  (∀ v ∉ Β.S₀, ∃ (s : HE.GK K) (a : ℕ) (φ : _), HE.Fr p s (Β.up v) (Β.dg v * a) ∧ Y.FixesLabelledPlacesOver φ s ∧ Eqv l Y (X v) φ (ph v ^ a)) →
  Red Β X ph l g False Y mA

end
end LabelledCurveModuli
end G
end PadicSections
