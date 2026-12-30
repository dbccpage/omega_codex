import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part24

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res PowerSeries Finsupp Filter
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
section
variable {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L] [Algebra k L] (d : Derivation k F F) (K : Dv k F) (M : AddSubgroup F)
def ConstantFieldCondition (p : ℕ) (k : Type) [Field k] : Prop := ∀ c : k, ∃ n ≠ 0, c ^ p ^ n = c
def RegularLogarithmicForms : Set F := {h ∈ LL K | ∃ f, h = d f / f}
def SubspaceEmbedsCurve (U : Submodule k F) : Prop := ∀ P Q, (∃ h ∈ U, h ∉ LL (K - single P 1)) ∧ ∃ h ∈ U, h ∈ LL (K - single P 1) ∧ h ∉ LL (K - single P 1 - single Q 1)
def FormGroupEmbedsCurve : Prop := ↑M ⊆ RegularLogarithmicForms d K ∧ SubspaceEmbedsCurve K (Submodule.span k M)
def DistinguishedFunctionSet : Set F := {z | ∃ m ∈ M, ∃ m' ∈ M, z = m / m'}
def DivisorDivisibleBy (k : Type) [Field k] [Algebra k F] (n : ℕ) (f : F) : Prop := ∀ V : Place k F, (n : ℤ) ∣ ord V f
def CoveringLevelCondition (ψ : F →ₐ[k] L) (n : ℕ) : Prop := ∀ f, DivisorDivisibleBy k n f → ∃ y, y ^ n = ψ f
def CoveringFullnessCondition (ψ : F →ₐ[k] L) (n : ℕ) : Prop := CoveringLevelCondition ψ n ∧ IntermediateField.adjoin k {y | ∃ f, DivisorDivisibleBy k n f ∧ y ^ n = ψ f} = ⊤
def IsGaloisCovering (ψ : F →ₐ[k] L) : Prop := Nat.card {γ : L ≃ₐ[k] L // ∀ a, γ (ψ a) = ψ a} = Module.finrank ψ.fieldRange L
def Fr (γ : F ≃ₐ[k] F) : Prop := ∀ (i : ℕ) (V : Place k F), (∀ a, (γ ^ i) a ∈ V.1 ↔ a ∈ V.1) → γ ^ i = 1
def IsSemilinearOver (β : F ≃+* F) (σ : k ≃+* k) : Prop := ∀ c, β (algebraMap k F c) = algebraMap k F (σ c)
def ActsOnLogarithmicForms (β : F ≃+* F) (σ : k ≃+* k) (w : F) (c : ℕ) : Prop := IsSemilinearOver β σ ∧ (∀ a, d (β a) = β (d a) * w) ∧ ∀ m ∈ M, β m * w = c * m
def MembersFromJets (J A q : ℕ) : Set F := {y | ∃ m ∈ M, ∃ g g', ∃ t : F →ₐ[k] F⟦X⟧, ∃ i ≤ J, g * m ∈ M ∧ g' * m ∈ M ∧ IsDiagonalExpansion g t ∧ y = m ^ q * (d g / m) ^ A * coeff i (t g')}
def NoExactRegularFormAlongRoot (ψ : L →ₐ[k] F) (n : ℕ) (y : F) : Prop := y ∉ ψ.range ∧ y ^ n ∈ ψ.range ∧ ∀ i f, ¬ n ∣ i → d f ∈ LL K → d f / y ^ i ∈ ψ.range → d f = 0
variable {d} in
def DerivationExtends (ψ : F →ₐ[k] L) (d' : Derivation k L L) (K' : Dv k L) : Prop := (∀ a, d' (ψ a) = ψ (d a)) ∧ IsDivisorOfDualForm d' K'
end
def LevelCoveringStatement : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (Y T : Fn k) (m : CurveMapWithPlaces k Y.F T.F) (n : ℕ), (n : k) ≠ 0 → CoveringFullnessCondition m.ψ n → (PicardTorsion Y n).Finite ∧ IsGaloisCovering m.ψ ∧ (∀ τ a, ord τ (m.ψ a) = ord (m.π τ) a) ∧
  ∀ τ τ', m.π τ = m.π τ' → ∃ γ : T.F ≃ₐ[k] T.F, (∀ a, γ (m.ψ a) = m.ψ a) ∧ ∀ a, γ a ∈ τ'.1 ↔ a ∈ τ.1
def NewOrdinaryPartEmbeds : Prop := A1 fun _ g k _ _ Y d _ _ => 3 ≤ g → ∀ᶠ n : ℕ in atTop, n.Prime → ∀ (T : Fn k) (ψ : Y.F →ₐ[k] T.F) d' K', DerivationExtends (d := d) ψ d' K' → CoveringFullnessCondition ψ n →
  SubspaceEmbedsCurve K' (Submodule.span k {h ∈ LL K' | ∃ y, NoExactRegularFormAlongRoot d' K' ψ n y ∧ h / y ∈ ψ.range})
def RatiosAndCoordinates : Prop := A1 fun _ _ k _ _ _ d _ K => ∀ M, FormGroupEmbedsCurve d K M → Finite M ∧ IntermediateField.adjoin k (DistinguishedFunctionSet M) = ⊤ ∧ ∀ P Q, ∃ m ∈ M, ∃ m' ∈ M, ∃ c, ord P m = -K P ∧ ord Q m = -K Q ∧ IsUnif P (m' / m - algebraMap k _ c)
def EqualJets : Prop := A1 fun _ _ k _ _ Y d _ K => ∀ M, FormGroupEmbedsCurve d K M → ∃ J, ∀ m ∈ M, ∀ g (t : Y.F →ₐ[k] _) W W' (σ : k ≃+* k) c, m ≠ 0 → g * m ∈ M → IsDiagonalExpansion g t → ord W m = -K W → ord W' m = -K W' → IsUnif W (g - algebraMap k _ c) →
  IsUnif W' (g - algebraMap k _ (σ c)) → (∀ m' ∈ M, ∀ i ≤ J, ∀ a, HasValueAtPlace₉ W (coeff i (t (m' / m))) a → HasValueAtPlace₉ W' (coeff i (t (m' / m))) (σ a)) → ∃ β, IsSemilinearOver β σ ∧ (∀ z ∈ DistinguishedFunctionSet M, β z = z) ∧ ∀ a, β a ∈ W'.1 ↔ a ∈ W.1
def CoveringAuxiliaryStatement : Prop := A1 fun _ _ _ _ _ _ d _ K => ∀ M, FormGroupEmbedsCurve d K M → ∀ β σ, IsSemilinearOver β σ → (∀ z ∈ DistinguishedFunctionSet M, β z = z) → ∃ w c, ActsOnLogarithmicForms d M β σ w c
def FixedSectionPowerIsForm : Prop := A1 fun p _ k _ _ _ d _ K => ConstantFieldCondition p k → ∀ M, FormGroupEmbedsCurve d K M → ∀ᶠ J in atTop, ∀ᶠ A in atTop, ∀ᶠ a in atTop, MembersFromJets d M J A (p ^ a) ⊆ LL (p ^ a • K) ∧ ∀ j, ∀ h ∈ LL (p ^ (a + j) • K),
  (∀ β σ w c, ActsOnLogarithmicForms d M β σ w c → (c : k) = 1 ∧ w = 1 ∧ β h = h) → ∃ z, h ^ p ^ z ∈ ProPGrothendieck.CurveTowers.W.productSumsSubgroup (MembersFromJets d M J A (p ^ a)) (p ^ (j + z))
def F8 : Prop := A0 fun p k _ _ Y _ _ => ConstantFieldCondition p k → ∀ E : Dv k Y.F, deg E = 0 → ∃ (N a : ℕ) (f : Y.F), (N : k) ≠ 0 ∧ f ≠ 0 ∧ (∀ V, ord V f = N * p ^ a * E V) ∧ ∀ m b, f ^ m = b ^ N → N ∣ m
def F4 : Prop := A0 fun p k _ _ Y _ _ => ConstantFieldCondition p k → ∀ γ : Y.F ≃ₐ[k] Y.F, (orderOf γ : k) ≠ 0 → Fr γ → ∃ (N : ℕ) (f : Y.F), (N : k) ≠ 0 ∧ f ≠ 0 ∧ DivisorDivisibleBy k N f ∧ ∀ β σ (c : ℕ) a, IsSemilinearOver β σ → (∀ b, β (γ b) = γ (β b)) →
  (∀ ζ : k, ζ ^ N = 1 → σ ζ = ζ ^ c) → β f = f ^ c * a ^ N → ∀ ζ : k, ζ ^ orderOf γ = 1 → σ ζ = ζ
def FX : Prop := A1 fun p _ k _ _ Y d _ K => ConstantFieldCondition p k → ∀ M, FormGroupEmbedsCurve d K M → ∀ S : Finset Y.F, ∃ n : ℕ, (n : k) ≠ 0 ∧ ∀ (Z : Fn k) (φ : Y.F →ₐ[k] Z.F) (γ : Z.F ≃ₐ[k] Z.F), n ∣ orderOf γ → (orderOf γ : k) ≠ 0 → Fr γ → (∀ a, γ (φ a) = φ a) →
  ∃ N : ℕ, (N : k) ≠ 0 ∧ ∀ (T : Fn k) (ψ : Z.F →ₐ[k] T.F) d' K', CoveringLevelCondition ψ N → IsGaloisCovering (ψ.comp φ) → DerivationExtends (d := d) (ψ.comp φ) d' K' → ∀ M', FormGroupEmbedsCurve d' K' M' → (∀ m ∈ M, ψ (φ m) ∈ M') →
    (∀ δ : T.F ≃ₐ[k] T.F, (∀ a, δ (ψ (φ a)) = ψ (φ a)) → ∀ m ∈ M', δ m ∈ M') → ∀ β σ w c, ActsOnLogarithmicForms d' M' β σ w c → (c : k) = 1 ∧ w = 1 ∧ ∀ s ∈ S, β (ψ (φ s)) = ψ (φ s)
def F9 : Prop := A1 fun p g k _ _ Y _ _ K => 2 ≤ g → p ≠ 2 → ∀ (a : ℕ) (S : Set Y.F), S.Finite → S ⊆ LL (p ^ a • K) → (∀ V : Place k Y.F, ∃ s ∈ S, s ∉ LL (p ^ a • K - single V 1)) → ∀ᶠ z in atTop,
  LL (p ^ (a + z + 1) • K) ⊆ AddSubgroup.closure {y | ∃ s ∈ S, ∃ b : Fin (p - 1) → Y.F, (∀ i, b i ∈ LL (p ^ (a + z) • K)) ∧ y = s ^ p ^ z * ∏ i, b i}
def TorsionRank : Prop := A1 fun p g k _ _ Y _ _ _ => ConstantFieldCondition p k → ∀ (l : ℕ) [Fact l.Prime] r (f : Fin r → Y.F), AbsoluteGrothendieck.ClassGroupPTorsion.Ind l f → (∀ i, DivisorDivisibleBy k l (f i)) → r ≤ 2 * g
def OfH : Prop := (CurvePullbackStatement → LevelCoveringStatement) ∧ (HS → RiemannRochWithForms → BB → CurvePullbackStatement → LevelCoveringStatement → F1 → F2 → NewOrdinaryPartEmbeds) ∧ (HS → OperatorOnForms → CurvePullbackStatement → RatiosAndCoordinates ∧ (RatiosAndCoordinates → EqualJets ∧ CoveringAuxiliaryStatement ∧ (EqualJets → CoveringAuxiliaryStatement → FixedSectionPowerIsForm) ∧ (F4 → FX))) ∧ (F8 → F4) ∧ (RiemannRochWithForms → F9)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
