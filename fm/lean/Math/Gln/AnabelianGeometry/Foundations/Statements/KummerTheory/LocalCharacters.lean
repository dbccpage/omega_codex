import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Hypotheses
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.OrderBounds.GaloisOrbits
import Gln.AnabelianGeometry.Foundations.Valuations.OrderBounds.FractionalPartSum

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def W4 : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (E : Polynomial ℤ) (a : ℕ), Eis p E → 1 ≤ a → IsDomain (RamifiedWittVector p E (kF (K := K) p)) ∧
  (∃ (O : Type) (_ : CommRing O) (π : O) (h : O →+* RamifiedWittVector p E (kF (K := K) p)), Function.Injective h ∧ h π = pw p E _ ∧ (∀ x, x ∈ h.range ↔ fr p E _ a x = x) ∧
    (Ideal.span {π}).IsMaximal ∧ Finite (O ⧸ Ideal.span {π}) ∧ IsAdicComplete (Ideal.span {π}) O) ∧
  (∀ τ δ : RamifiedWittVector p E (kF (K := K) p), IsUnit τ → pw p E _ ∣ δ → ∃! u, IsUnit u ∧ u ^ 2 - τ * u + δ = 0) ∧
  ∀ (x : RamifiedWittVector p E (HE.Cl K)) (n : ℕ), IsOpen {g : HE.GK K | pw p E _ ^ n ∣ x - WittDigitGaloisAction p E g x}
def ExistsLocalCoordinate : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (w₀ : ValuationSubring (HE.Cl K)), FiniteDimensional K X.F → X.S.Finite → Gd X.F X.S w₀ →
  ∃ (y : HE.Cl K) (S₁ : Set (ValuationSubring X.F)), S₁.Finite ∧ X.S ⊆ S₁ ∧ Gd X.F S₁ w₀ ∧ ∀ a : ℕ, 1 ≤ a → ∀ F : Subfield (HE.Cl K),
    (F = X.F.toSubfield ∨ F = SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a) → IsPBasis₂ p F y ∧ IsUniformiserOfSubfield F w₀ y ∧ ∀ w, Gd X.F S₁ w → IsIntegralPBasis p F y w ∧
      ∀ y₀ ∈ F, y₀ ∈ HE.kSet (K := K) p → w.valuation (y - y₀) < 1 → IsUniformiserOfSubfield F w (y - y₀)
def CompletionAfterTameRoot : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (a m : ℕ) (w : ValuationSubring (HE.Cl K)) (t y₀ : HE.Cl K), FiniteDimensional K F →
  (∀ c : HE.Cl K, c ^ p ^ a = c → c ∈ F) → (∃ g ∈ F.fixingSubgroup, HE.Fr p g w a) → ¬ p ∣ m → (m = 1 ∨ y₀ = 0) → y₀ ^ p ^ a = y₀ → IsUniformiserOfSubfield F.toSubfield w (t ^ m - y₀) →
  ∃ (Ω : Type) (_ : Field Ω) (_ : CharP Ω p) (_ : PerfectRing Ω p) (F' : Subfield Ω) (w' : ValuationSubring Ω) (j : HE.Cl K →+* Ω),
    w'.comap j = w ∧ F.toSubfield.map j ≤ F' ∧ IsPBasis₂ p F' (j t) ∧ IsIntegralPBasis p F' (j t) w' ∧ IsUniformiserOfSubfield F' w' (j t - j y₀) ∧
    (∀ x ∈ F', x ∈ w' → ∃ c ∈ F', c ^ p ^ a = c ∧ w'.valuation (x - c) < 1) ∧
    (∀ x : ℕ → F', (∀ n, w'.valuation ((x (n + 1) : Ω) - x n) ≤ w'.valuation (j t - j y₀) ^ n) →
      ∃ z ∈ F', ∀ n, w'.valuation (z - x n) ≤ w'.valuation (j t - j y₀) ^ n) ∧
    ∀ c : HE.Cl K, (∀ g ∈ F.fixingSubgroup, g t = t → HE.act g w = w → g c = c) → ∃ n : ℕ, j c ^ p ^ n ∈ F'
def ForallWittFrameAtPlace (P : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (E : Polynomial ℤ) (_ : ℕ) (_ : IntermediateField K (HE.Cl K)) (_ : HE.Cl K) (A : FrobeniusPsiRing)
    (_ : A.Γ →+* RamifiedWittVector p E (HE.Cl K)) (_ : ValuationSubring (HE.Cl K)), Prop) : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ E (a : ℕ) (F : IntermediateField K (HE.Cl K)) y A ι w,
  Eis p E → FiniteDimensional K F → (∀ c : HE.Cl K, c ^ p ^ a = c → c ∈ F) → IsPBasis₂ p F.toSubfield y → IsWittFrame p E F.toSubfield y a A ι →
  w ≠ ⊤ → IsIntegralPBasis p F.toSubfield y w → P p K E a F y A ι w
def IsIntegralFrobeniusMatrix {A : FrobeniusPsiRing} (R : Subring A.Γ) (Φ : A.M) (no : Prop) : Prop := ∃ (S : A.Mˣ) (Φ' Ψ' : A.M), Φ' = ((S⁻¹ : A.Mˣ) : A.M) * Φ * (S : A.M).map A.φ ∧
  HasEntriesInSubring₂ A R Φ' ∧ HasEntriesInSubring₂ A R Ψ' ∧ Φ' * Ψ' = (A.Q : A.Γ) • (1 : A.M) ∧ (no → ∀ i j, ∀ r ∈ R, (Φ' * Φ'.map A.φ) i j * r ≠ 1)
def NonordinaryNormalFormNeZero : Prop := ForallWittFrameAtPlace fun p _ _ _ _ E _ _ _ A ι w => ∀ Φ P b c B, IsNormalTriangularForm A Φ P b c B → IsIntegralFrobeniusMatrix (DigitsInValuationSubring p E ι w) Φ True → B ≠ 0
def LocalMatrixPairComparison : Prop := ForallWittFrameAtPlace fun p _ K _ _ E a F y A ι w => IsUniformiserOfSubfield F.toSubfield w y → (∃ g ∈ F.fixingSubgroup, HE.Fr p g w a) →
  ∀ Φ₁ P₁ b₁ c₁ B₁ Φ₂ P₂ b₂ c₂ B₂ (β₁ β₂ : (RamifiedWittVector p E (HE.Cl K))ˣ) (m : ℕ), IsTriangularForm A Φ₁ P₁ b₁ c₁ B₁ → IsTriangularForm A Φ₂ P₂ b₂ c₂ B₂ → IsIntegralFrobeniusMatrix (DigitsInValuationSubring p E ι w) Φ₁ True →
    IsIntegralFrobeniusMatrix (DigitsInValuationSubring p E ι w) Φ₂ False → fr p E (HE.Cl K) a β₁ * ι c₁ = β₁ → fr p E (HE.Cl K) a β₂ * ι c₂ = β₂ → ¬ p ∣ m →
    (∀ g ∈ F.fixingSubgroup, HE.InertAt g w → (WittDigitGaloisAction p E g β₁ * β₂) ^ m = (β₁ * WittDigitGaloisAction p E g β₂) ^ m) →
    ∃ ρ : A.Γˣ, A.π ∣ (c₁ : A.Γ) * b₂ * ρ ^ (A.Q - 1) - c₂ * b₁
abbrev ConstantFieldCompositum₄ (X : Cv K) : Subfield (HE.Cl K) := Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)
def IsOrdersAtGoodPlaces (X : Cv K) (f : HE.Cl K) (T : Finset (ValuationSubring (HE.Cl K))) (o : ValuationSubring (HE.Cl K) → ℤ) : Prop :=
  Set.InjOn (fun w : ValuationSubring (HE.Cl K) => w.comap (ConstantFieldCompositum₄ p X).subtype) T ∧
    ∀ w ∈ T, Gd X.F X.S w ∧ ∃ t, IsUniformiserOfSubfield (ConstantFieldCompositum₄ p X) w t ∧ w.valuation f = w.valuation t ^ o w
def K4 : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (y : HE.Cl K), FiniteDimensional K X.F → X.S.Finite → IsPBasis₂ p X.F.toSubfield y → ∃ c₀ : ℕ, ∀ a : ℕ, 1 ≤ a →
  ∀ (η θ : HE.Cl K) (c : ℕ → ConstantFieldCompositum₄ p X), η ≠ 0 → θ ≠ 0 → y * η / θ = ∑ i ∈ Finset.range (p ^ a), (c i : HE.Cl K) ^ p ^ a * y ^ i → (c 0 : HE.Cl K) = y * η →
    (∀ w, Gd X.F X.S w → η ^ (p ^ a - 1) * θ ∈ w) → ∀ T o, IsOrdersAtGoodPlaces p X θ T o → ∑ w ∈ T, Int.fract ((o w : ℚ) / ((p : ℚ) ^ a - 1)) ≤ c₀
def IsUnitRootKummerElement (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (X : Cv K) (a : ℕ) (t : HE.GK K → EllAdicAlgClosure l) (α : HE.Cl K) : Prop := 1 ≤ a ∧ α ≠ 0 ∧ α ^ (p ^ a - 1) ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ∧
  {v : ValuationSubring X.F | ∃ w g n, w.comap (algebraMap X.F (HE.Cl K)) = v ∧ Gd X.F X.S w ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ 𝒪.valuation (t g) ≠ 1}.Finite ∧
  ∀ w g (n : ℕ) (x : 𝒪), Gd X.F X.S w → g ∈ X.G → HE.Fr p g w (a * n) → (x : EllAdicAlgClosure l) = t g → IsUnit x → ((r₀ x : kF (K := K) p) : HE.Cl K) * g α = α
def IsConstantFieldExtension₃ (X : Cv K) (a : ℕ) (X' : Cv K) : Prop := X'.F.toSubfield = SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ∧ X'.IsAdmissibleCurve p a ∧ ∀ w, Gd X'.F X'.S w ↔ Gd X.F X.S w
def KummerElementPairStatement : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (X Z : Cv K) a a' t α α', FiniteDimensional K Z.F → Z.S.Finite → X.F ≤ Z.F →
  (∀ w, Gd Z.F Z.S w → Gd X.F X.S w) → IsUnitRootKummerElement p l 𝒪 r₀ X a t α → (a ∣ a' → 1 ≤ a' → IsUnitRootKummerElement p l 𝒪 r₀ Z a' t α) ∧
    (IsUnitRootKummerElement p l 𝒪 r₀ Z a' t α' → α / α' ∈ SubfieldWithFiniteConstants p (Z.F : Set (HE.Cl K)) (a * a'))
def ForallWittCurveData (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (_ : 𝒪 →+* kF (K := K) p) (E : Polynomial ℤ)
    (_ : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)) (_ : Cv K) (_ : ℕ) (s : ℕ) (_ _ : Fin s → HE.GK K → EllAdicAlgClosure l), Prop) : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ =>
  ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) E a₁ Fd em (X : Cv K) a s (t d : Fin s → HE.GK K → EllAdicAlgClosure l), IsLocalHom r₀ → X.IsAdmissibleCurve p a →
    OutM p l E a₁ X.F X.S (fun i g => t i g.1) (fun i g => d i g.1) 𝒪 r₀ Fd em → (∀ i w g g' n n', Gd X.F X.S w → g ∈ X.G → g' ∈ X.G → HE.Fr p g w n →
      HE.Fr p g' w n' → 𝒪.valuation (t i g) = 1 → 𝒪.valuation (t i g') = 1) →
    (∀ i, ∃ w g n, Gd X.F X.S w ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ 𝒪.valuation (t i g) = 1) → P p l K 𝒪 r₀ E em X a s t d
def IsUnitRootCharacter (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (E : Polynomial ℤ) (em : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)) (X : Cv K) (t d : HE.GK K → EllAdicAlgClosure l) (U : X.G →* (RamifiedWittVector p E (kF (K := K) p))ˣ) : Prop :=
  (∀ n : ℕ, IsOpen {g : X.G | pw p E (kF (K := K) p) ^ n ∣ ((U g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) - 1}) ∧ ∀ w (g : X.G) (n : ℕ), Gd X.F X.S w → HE.Fr p g.1 w n → 𝒪.valuation (t g.1) = 1 →
    ((U g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) ^ 2 - em (t g.1) * ((U g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) + em (d g.1) = 0
def KummerElementUnitRootCharacter : Prop := ForallWittCurveData fun p l _ _ K _ _ 𝒪 r₀ E em X _ _ t d => ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ a X', a₀ ∣ a → IsConstantFieldExtension₃ p X a X' → ∀ i,
  (∃ α, IsUnitRootKummerElement p l 𝒪 r₀ X a (t i) α) ∧ ∃ U, IsUnitRootCharacter p l 𝒪 E em X' (t i) (d i) U ∧ ∀ g, fr p E (kF (K := K) p) a ((U g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) = U g
def LC : Prop := ForallWittCurveData fun p l _ _ K _ _ 𝒪 r₀ E em X a _ t d => ∀ i₁ i₂ U₁ U₂ a' α₁ α₂ w (N : ℕ), IsUnitRootCharacter p l 𝒪 E em X (t i₁) (d i₁) U₁ →
  IsUnitRootCharacter p l 𝒪 E em X (t i₂) (d i₂) U₂ → (∀ g, fr p E (kF (K := K) p) a ((U₁ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) = U₁ g ∧ fr p E (kF (K := K) p) a ((U₂ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) = U₂ g) → IsUnitRootKummerElement p l 𝒪 r₀ X a' (t i₁) α₁ → IsUnitRootKummerElement p l 𝒪 r₀ X a' (t i₂) α₂ →
  (∀ w' (g : X.G) (n : ℕ), Gd X.F X.S w' → HE.Fr p g.1 w' n → fr p E (kF (K := K) p) 1 (em (d i₁ g.1)) = em (d i₂ g.1)) → Gd X.F X.S w →
  (∃ g ∈ X.G, ∃ n, HE.Fr p g w n ∧ (𝒪.valuation (t i₁ g) ≠ 1 ∨ 𝒪.valuation (t i₂ g) ≠ 1)) → 1 ≤ N →
  (∀ g : X.G, HE.InertAt g.1 w → fr p E (kF (K := K) p) 1 ((U₁ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) ^ N = ((U₂ g : (RamifiedWittVector p E (kF (K := K) p))ˣ) : RamifiedWittVector p E (kF (K := K) p)) ^ N) → (α₁ ^ p / α₂) ^ 2 ∈ ConstantFieldCompositum₄ p X
def LocalCharacterFiniteSetBound : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X₀ : Cv K, FiniteDimensional K X₀.F → X₀.S.Finite → ∃ (S₁ : Set (ValuationSubring X₀.F)) (c₀ : ℕ), S₁.Finite ∧ X₀.S ⊆ S₁ ∧
  ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) E a₁ Fd em (X : Cv K) a (t d : HE.GK K → EllAdicAlgClosure l) a' α, IsLocalHom r₀ → IsConstantFieldExtension₃ p X₀ a X →
    OutM p l E a₁ X.F X.S (fun (_ : Fin 1) g => t g.1) (fun _ g => d g.1) 𝒪 r₀ Fd em → IsUnitRootKummerElement p l 𝒪 r₀ X a' t α → ∀ (i : ℕ) T o,
    IsOrdersAtGoodPlaces p ⟨X₀.F, S₁⟩ (α ^ (p ^ a' - 1))⁻¹ T o → ∑ w ∈ T, Int.fract ((p : ℚ) ^ i * (2 * (o w : ℚ)) / ((p : ℚ) ^ a' - 1)) ≤ c₀
def NormalFormNeZeroReduction : Prop := CompletionAfterTameRoot → NonOrdinaryLocalStep → NonordinaryNormalFormNeZero
def LocalCharacterWittFrameReduction : Prop := CompletionAfterTameRoot → NonOrdinaryLocalStep → W4 → LocalMatrixPairComparison
def KummerUnitRootOfNonOrdinaryPlaces : Prop := ExistsLocalCoordinate → FiniteConstantFieldStatement → W4 → FrobeniusElementsExist₃ → MoreConstantsStatement → KummerElementUnitRootCharacter
def LocalCharacterSecondReduction : Prop := ExistsLocalCoordinate → FiniteConstantFieldStatement → W4 → FrobeniusElementsExist₃ → MoreConstantsStatement → KummerElementPairStatement → EulerProductAndPowerSums.H4 → LocalMatrixPairComparison → LC
def LocalCharacterBoundReduction : Prop := ExistsLocalCoordinate → FiniteConstantFieldStatement → KummerElementPairStatement → NonordinaryNormalFormNeZero → K1 → OrderBoundAtPoint₂ → K4 → LocalCharacterFiniteSetBound

end AffineCurveCorrespondences
end G
end PadicSections
