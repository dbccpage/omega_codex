import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G Finset
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (Dv LL dm IsRiemannGenus)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k E : Type} [Field k] [Field E] [Algebra k E]
def TraceZeroRegularForms (K : Dv k E) (γ : E ≃ₐ[k] E) (l : ℕ) : Set E := {h ∈ LL K | ∑ j ∈ range l, (γ ^ j) h = 0}
def IsArtinSchreierValue (q : ℕ) (f : E) : Prop := ∃ b, f = b ^ q - b
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (L : IntermediateField (Qb p) F)
def IsNormZeroClass (σ : F ≃ₐ[Qb p] F) (l : ℕ) (f : F) : Prop := DividesOrders L p f ∧ ∃ b ∈ L, ∏ j ∈ range l, (σ ^ j) f = b ^ p
def IsUnramifiedClassAt (f : F) : Prop := ∀ ζ : Qb p, IsPrimitiveRoot ζ p → ∃ a ∈ L, ∃ G ∈ L, v G ≤ 1 ∧ f = a ^ p * (1 + (ζ - 1) ^ p • G)
def IsIndependentFamily {r : ℕ} (f : Fin r → F) : Prop := ∀ c : Fin r → ℕ, (∃ b ∈ L, ∏ i, f i ^ c i = b ^ p) → ∀ i, p ∣ c i
end
def LogarithmicFormsIndependent : Prop := A0 fun p k _ _ Y d _ => ∀ r (f : Fin r → Y.F), (∀ c : Fin r → ℕ, ∑ i, c i * (d (f i) / f i) = 0 → ∀ i, p ∣ c i) → LinearIndependent k fun i => d (f i) / f i
def NewUnramifiedClassRank : Prop := A0 fun p k _ _ Y _ _ => ∀ (Z : Fn k) (φ : Z.F →ₐ[k] Y.F) (γ : Y.F ≃ₐ[k] Y.F) (l r g g' : ℕ) (f : Fin r → Y.F), IsRiemannGenus k Z.F g → IsRiemannGenus k Y.F g' → (l : k) ≠ 0 → γ ^ l = 1 → (∀ b, γ (φ b) = φ b) → (∀ b, γ b = b → b ∈ φ.range) →
  (∀ i, IsArtinSchreierValue p (∑ j ∈ range l, (γ ^ j) (f i)) ∧ ∀ V : Place k Y.F, ∃ b : Y.F, f i - (b ^ p - b) ∈ V.1) → (∀ c : Fin r → ℕ, IsArtinSchreierValue p (∑ i, c i * f i) → ∀ i, p ∣ c i) → r + g ≤ g'
def OrdinaryRootCyclicCovering : Prop := A1 fun _ g k _ _ Y d _ _ => ∀ (Z T : Fn k) (φ : Y.F →ₐ[k] Z.F) (ψ : Z.F →ₐ[k] T.F) d' K' d'' K'' (γ : Z.F ≃ₐ[k] Z.F) (l g' : ℕ) y, l.Prime → (l : k) ≠ 0 → IsRiemannGenus k Z.F g' → DerivationExtends (d := d) φ d' K' → DerivationExtends (d := d') ψ d'' K'' →
  CoveringFullnessCondition (ψ.comp φ) l → γ ^ l = 1 → (∀ b, γ b = b ↔ b ∈ φ.range) → NoExactRegularFormAlongRoot d'' K'' (ψ.comp φ) l (ψ y) → dm k (TraceZeroRegularForms K' γ l) + g = g' ∧ (∀ f, d' f ∈ TraceZeroRegularForms K' γ l → d' f = 0) ∧
    ∀ h ∈ LL K'', h / ψ y ∈ (ψ.comp φ).range → h ∈ ψ '' TraceZeroRegularForms K' γ l
def N1 : Prop := ForallCurveWithGoodReduction fun p _ _ _ _ _ v D L _ => ∀ f (ζ : Qb p), DividesOrders L p f → IsPrimitiveRoot ζ p → ReducesToRegularForm v D L (D f / f) ∧ ∀ G ∈ L, ∀ η : Qb p, v G ≤ 1 → f = 1 + η ^ p • G →
  (‖ζ - 1‖ < ‖η‖ → ‖η‖ < 1 → ReducesToRegularForm v D L (D G)) ∧ (η = ζ - 1 → ∀ W, IsSpecialFibrePoint₂ p v W → ∃ b ∈ L, v b ≤ 1 ∧ G - (b ^ p - b) ∈ W)
def N2 : Prop := ForallCurveWithGoodReduction fun p _ _ _ _ _ v _ L _ => ∀ y (ζ : Qb p) G, DividesOrders L p (y ^ p) → IsPrimitiveRoot ζ p → v G < 1 → y ^ p = 1 + (ζ - 1) ^ p • G → y ∈ L
def NewOrdinaryPart : Prop := ForallCurveWithReductionData fun p _ g F k _ _ _ _ v D L x _ Y d r K => ∀ (σ : F ≃ₐ[Qb p] F) (γ : Y.F ≃ₐ[k] Y.F) (l g₀ : ℕ) (U : Set Y.F) (Z : Fn k) (φ : Z.F →ₐ[k] Y.F), IsRiemannGenus k Z.F g₀ → (∀ b, γ b = b ↔ b ∈ φ.range) → dm k U + g₀ = g →
  ¬ p ∣ l → σ x = x → (∀ a ∈ L, σ a ∈ L ∧ v (σ a) = v a ∧ (σ ^ l) a = a ∧ (v a ≤ 1 → γ (r a) = r (σ a))) →
  (∀ f, DividesOrders L p f → ∃ y, y ^ p = f) → U = TraceZeroRegularForms K γ l → (∀ a, d a ∈ U → d a = 0) → (∀ f, IsNormZeroClass L σ l f → r (D f / f) ∈ U ∩ RegularLogarithmicForms d K ∧ (v (D f / f) < 1 ↔ IsUnramifiedClassAt v L f)) ∧
    (∀ n (f : Fin n → F), (∀ i, IsNormZeroClass L σ l (f i) ∧ IsUnramifiedClassAt v L (f i)) → IsIndependentFamily L f → n ≤ dm k U) ∧ ∀ f : Fin (2 * dm k U) → F, (∀ i, IsNormZeroClass L σ l (f i)) → IsIndependentFamily L f →
      U ⊆ Submodule.span k {m | ∃ f, IsNormZeroClass L σ l f ∧ m = r (D f / f)} ∧ ∃ e : Fin (dm k U) → F, (∀ i, IsNormZeroClass L σ l (e i) ∧ IsUnramifiedClassAt v L (e i)) ∧ IsIndependentFamily L e
def OfO : Prop := (HS → OperatorOnForms → LogarithmicFormsIndependent) ∧ (CurvePullbackStatement → NewUnramifiedClassRank) ∧ (HS → RiemannRochWithForms → CurvePullbackStatement → LevelCoveringStatement → OrdinaryRootCyclicCovering) ∧ (D0 → N1) ∧ (UnramifiedCoveringsAreGood → N2) ∧ (ReductionBasicStatement → ReductionDivisorsAndGenus → ReductionPointsAndForms → LogarithmicFormsIndependent → NewUnramifiedClassRank → N1 → N2 → NewOrdinaryPart)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
