import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
structure GeneratorValueData (k : Type) [Field k] (h : ℕ) where
  ξ : Fin h ⊕ Fin h → PolynomialPowerSeries k⟦X⟧
  (A B : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧))
section
variable {k : Type} [Field k] {h : ℕ} (P P' : GeneratorValueData k h) (β : k) (n : ℕ)
def GeneratorValueData.th (z : Fin h ⊕ Fin h → PolynomialPowerSeries k⟦X⟧) := D0 (-1) β ∘ z - P.A *ᵥ z
def GeneratorValueData.de (z : Fin h ⊕ Fin h → PolynomialPowerSeries k⟦X⟧) := (fun i => (1 - β) • (X * dw (z i))) - P.B *ᵥ z
def GeneratorValueData.IsCocycleOperatorPair : Prop := (∀ a b i m, cf i (m + 1) 0 (P.A a b) = 0 ∧ cf i (m + 1) 0 (P.B a b) = 0 ∧ cf i (m + 1) 0 (P.ξ a) = 0) ∧ P.th β P.ξ = 0 ∧ P.de β P.ξ = 0 ∧ ∃ m, ∀ z, mu P.ξ z = 0 → mu P.ξ (P.th β z) = 0 ∧ mu P.ξ (P.de β z) = 0 ∧
  ∀ a b z', z' = (fun T => P.th β ∘ T - T ∘ P.th β - T)^[m + 1] (P.de β) z → X ^ n ∣ z' a * P.ξ b - z' b * P.ξ a
abbrev c0 (M : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)) := M.map (cf 0 0 0)
def GeneratorValueData.O1 : Prop := cf 0 0 0 ∘ P.ξ = 0 ∧ cf 1 0 0 ∘ P.ξ ≠ 0 ∧ c0 P.B * c0 P.A = c0 P.A * c0 P.B + c0 P.B ∧ ∀ u v, mu (c0 P.A *ᵥ u) v + mu u (c0 P.A *ᵥ v) = mu u v ∧ mu (c0 P.B *ᵥ u) v + mu u (c0 P.B *ᵥ v) = 0
def GeneratorValueData.IsGoodGeneratorPoint : Prop := cf 0 0 0 ∘ P.ξ ≠ 0 ∧ ∀ u, mu (cf 0 0 0 ∘ P.ξ) u = 0 → (∀ (γ : k) (m : ℕ), (c0 P.A - γ • 1) ^ m *ᵥ u = 0 → γ = 0 ∨ γ = 1 ∨ γ = 2 ∨ c0 P.B *ᵥ u ∈ k ∙ cf 0 0 0 ∘ P.ξ) ∧
  (c0 P.B *ᵥ u ∈ k ∙ cf 0 0 0 ∘ P.ξ → ∃ (z : _) (f : PolynomialPowerSeries k⟦X⟧), cf 0 0 0 ∘ z = u ∧ X ∣ mu P.ξ z ∧ ∀ i, X ∣ (P.B *ᵥ z - f • P.ξ) i)
def GeneratorValueData.AgreeAfterMaps {R : Type} [CommRing R] (f f' : PolynomialPowerSeries k⟦X⟧ →+* R) : Prop := f ∘ P.ξ = f' ∘ P'.ξ ∧ ∀ z, mu (f ∘ P.ξ) z = 0 → P.A.map f *ᵥ z = P'.A.map f' *ᵥ z ∧ P.B.map f *ᵥ z = P'.B.map f' *ᵥ z
def IsMatrixOfWeight {r s : Type} (κ : k) (μ : r → k) (ν : s → k) (B : Matrix r s (PolynomialPowerSeries k⟦X⟧)) : Prop := ∀ a b i m j, cf i m j (B a b) ≠ 0 → j * β - i + μ a = ν b + κ
end
def ForallGeneratorValuePairs (T : ∀ (k Ω : Type) [Field k] [Field Ω] (_ _ : PolynomialPowerSeries k⟦X⟧ →+* PolynomialPowerSeries Ω) (h : ℕ), GeneratorValueData k h → GeneratorValueData k h → Prop) : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (j j' : k⟦X⟧ →ₐ[k] Ω) h (P Q : GeneratorValueData k h),
  j X ≠ 0 → j' X = j X → P.IsCocycleOperatorPair 0 (8 * h + 8) → Q.IsCocycleOperatorPair 0 (8 * h + 8) → P.O1 → Q.IsGoodGeneratorPoint → P.AgreeAfterMaps Q (mp j.toRingHom) (mp j'.toRingHom) → T k Ω (mp j.toRingHom) (mp j'.toRingHom) h P Q
def TA : Prop := ForallGeneratorValuePairs fun _ _ _ _ _ _ _ P _ => ∀ u, c0 P.B *ᵥ u ≠ cf 0 0 1 ∘ P.ξ
def SecondPlaneStatement : Prop := ForallGeneratorValuePairs fun k _ _ _ f f' h P Q => ∀ P' Q' : GeneratorValueData k h, P'.IsCocycleOperatorPair 1 2 → Q'.IsCocycleOperatorPair 1 2 → c0 P'.A = c0 P.A → c0 P'.B = c0 P.B → P.AgreeAfterMaps P' constantCoeff constantCoeff → Q.AgreeAfterMaps Q' constantCoeff constantCoeff → P'.AgreeAfterMaps Q' f f' →
  mu (cf 0 0 1 ∘ P.ξ) (cf 0 0 1 ∘ P'.ξ) = 0
def ResidueMapsRaiseWeight : Prop := ∀ (k Ω r s : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Fintype r] [Fintype s] (μ : r → k) (ν : s → k) (m : Matrix r r (PolynomialPowerSeries Ω)) (n : Matrix s s (PolynomialPowerSeries Ω)) (u : Matrix r s (PolynomialPowerSeries Ω)) N,
  (∀ a b, m a b ≠ 0 → ∃ i : ℕ, μ a = μ b + 1 + i) → (∀ a b, n a b ≠ 0 → ∃ i : ℕ, ν a = ν b + 1 + i) → (∀ a b, X ^ (N + Fintype.card r + Fintype.card s) ∣ X * (WeightedDerivative 0 (u a b) + algebraMap k Ω (μ a - ν b) • u a b) - (m * u - u * n) a b) →
  ∀ a b, X ^ N ∣ u a b ∨ ∃ i : ℕ, μ a = ν b + i
def ForallGeneratorData (T : ∀ (k : Type) [Field k] (h : ℕ), GeneratorValueData k h → k → ℕ → Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] h (P : GeneratorValueData k h) β n, β = 0 ∨ β = 1 → P.IsCocycleOperatorPair β n → T k h P β n
def G1 : Prop := ForallGeneratorData fun k _ h P β n => P.O1 → cf 0 0 1 ∘ P.ξ ≠ 0 → ∃ (μ : _ → k) (g B : Matrix _ (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)) (f : PolynomialPowerSeries k⟦X⟧), IsUnit g ∧ cf 0 0 0 f = 1 ∧ (∀ b, P.th β (g · b) = μ b • (g · b) ∧ D0 (-1) β (f * mu P.ξ (g · b)) = (μ b + 1) • (f * mu P.ξ (g · b))) ∧
  IsMatrixOfWeight β 1 μ μ B ∧ c0 g * c0 B = -c0 P.B * c0 g ∧ ∀ y, mu P.ξ (g *ᵥ y) = 0 → ∀ a b z, z = P.de β (g *ᵥ y) - g *ᵥ ((fun i => (1 - β) • (X * dw (y i))) + B *ᵥ y) → X ^ n ∣ z a * P.ξ b - z b * P.ξ a
def GradedCohomologyBasis : Prop := ForallGeneratorData fun k _ h P β n => cf 0 0 0 ∘ P.ξ ≠ 0 → ∃ (r : ℕ) (μ : Fin r → k) (p : Matrix (Fin h ⊕ Fin h) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (q : Matrix (Fin r) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)) (B : Matrix (Fin r) (Fin r) _), r ≤ 2 * h ∧ q * p = 1 ∧ q *ᵥ P.ξ = 0 ∧ (∀ z, mu P.ξ z = 0 → ∃ f : PolynomialPowerSeries k⟦X⟧, z = p *ᵥ (q *ᵥ z) + f • P.ξ) ∧ IsMatrixOfWeight β 1 μ μ B ∧
  ∀ b, mu P.ξ (p · b) = 0 ∧ q *ᵥ P.th β (p · b) = Pi.single b (algebraMap k _ (μ b)) ∧ ∀ a, X ^ n ∣ (q *ᵥ P.de β (p · b)) a - B a b
def ForallGeneratorLines (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (_ : Set (MulAut Y.Q)) (_ : MulAut Y.Q) (_ : ℂ_[p]) (_ : Subgroup Y.Q), Subgroup (MulAut Y.Q) → (Y.Q → ℂ_[p]) → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ (S : Set _) s e φ U D (x : Y.Q → ℚ_[p]) x',
  HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → φ e = 1 → IsOpenCharacteristicSubgroup U → LongLogWordsVanish S → IsNormalizedPowerSubgroup S s U D → (∀ k ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) → Pos s φ U D → x' = algebraMap _ ℂ_[p] ∘ x → IsZeroExtendedHom U x' → x' ≠ 0 → lg s x' = -e • x' → (∀ k ∈ D, x ∘ k = x) → T p Y S s e U D x'
def OneRootOnLine : Prop := ForallGeneratorLines fun p _ Y _ _ _ U D x => ∀ k ∈ D, ∃ t : U, ∀ (k' : U → U) (ψ : U →* ℂ_[p]) A, (∀ y, (k' y : Y.Q) = k y) → Continuous ψ → (∀ y : U, x y = 0 → ψ y = 1) → IsActionOnCohomology ψ k' A → ψ = 1 ∨ IsNilpotent (A - ψ t • 1)
def WeightOneNearLine {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (θ d : MulAut Q →₀ ℂ_[p]) (U : Subgroup Q) (x : Q → ℂ_[p]) (n : ℕ) : Prop := ∃ m, ∀ t ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → t y = 1) → ∀ a : Q → Polynomial ℂ_[p],
  (∃ N, ∀ y, (a y).natDegree ≤ N) → (∀ i, IsZeroExtendedHom U fun y => (a y).coeff i) → ∀ c ∈ PlaneCocycles (PlaneCharacter x a t), ∀ c', ActsOnCoefficients (ad θ d 0 1 (m + 1)) c c' → ∀ y ∈ commutator U, X ^ n ∣ c' y
def ExistsWeightOneDerivation : Prop := ForallGeneratorLines fun p _ Y _ s e U D x => ∀ N ∈ uu U D, (∀ l, IsZeroExtendedHom U l → br N (lg s) l = e • N l) → ∀ n, ∃ d : _ →₀ ℂ_[p], (∀ k ∈ d.support, k ∈ D ⊔ U.map MulAut.conj) ∧ (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lw d l = N l) ∧ WeightOneNearLine (.single s e⁻¹) d U x n
def ExistsGoodGeneratorPoint : Prop := ForallGeneratorLines fun p _ Y S s e U D x => OnlyWeightsMoveOnAllLayers S s e {0, 1, 2} → ∀ d : _ →₀ ℂ_[p], (∀ k ∈ d.support, k ∈ D ⊔ U.map MulAut.conj) → WeightOneNearLine (.single s e⁻¹) d U x 1 → ∃ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 ∧ (∀ y : U, x y = 0 → t y = 1) ∧ ∀ c ∈ ContinuousTwistedCocycles t, ∀ c₀ c₁,
  c₀ = Function.extend Subtype.val c (0 : Y.Q → ℂ_[p]) → c₁ = lw d c₀ ∘ Subtype.val → (∀ γ, F.HasGeneralizedWeight s (γ * e) c₀ → γ = 0 ∨ γ = 1 ∨ γ = 2 ∨ c₁ ∈ TwistedCoboundaries t) ∧ (c₁ ∈ TwistedCoboundaries t → ∃ b ∈ PlaneCocycles (PlaneCharacter x 0 t), ∃ f : PolynomialPowerSeries ℂ_[p]⟦X⟧, cf 0 0 0 ∘ b = c ∧ ActsOnCoefficients (lw d) b (f • (PlaneCharacter x 0 t - 1)))
def L3 : Prop := ForAllGroupRingPairs fun p _ Q _ _ _ _ θ d U => ∀ x, IsZeroExtendedHom U x → ∀ t ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → t y = 1) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ_[p] Ω) (j j' : ℂ_[p]⟦X⟧ →ₐ[ℂ_[p]] Ω), j X ≠ 0 ∧ j' X = j X ∧ ∀ a : Q → Polynomial ℂ_[p],
  (∃ N, ∀ y, (a y).natDegree ≤ N) → (∀ i, IsZeroExtendedHom U fun y => (a y).coeff i) → mp j.toRingHom ∘ PlaneCharacter x a (1 : U →* _) = mp j'.toRingHom ∘ PlaneCharacter x a t ∧ ∃ S : Set ((U → _) × (U → _)), (∀ c ∈ PlaneCocycles (PlaneCharacter x a t), c ∈ Submodule.span (PolynomialPowerSeries ℂ_[p]⟦X⟧) (Prod.snd '' S) ∨ t = 1) ∧
    ∀ c ∈ S, c.1 ∈ PlaneCocycles (PlaneCharacter x a 1) ∧ c.2 ∈ PlaneCocycles (PlaneCharacter x a t) ∧ mp j.toRingHom ∘ c.1 = mp j'.toRingHom ∘ c.2 ∧ ∀ L ∈ ({θ, d} : Set _), ∀ b b', ActsOnCoefficients (lw L) c.1 b → ActsOnCoefficients (lw L) c.2 b' → mp j.toRingHom ∘ b = mp j'.toRingHom ∘ b'
def OfT : Prop := (ExistsEigenbasis → ST → G1 ∧ GradedCohomologyBasis) ∧ (ResidueMapsRaiseWeight → G1 → GradedCohomologyBasis → TA ∧ SecondPlaneStatement) ∧ (LogarithmsOnPolynomialFunctions → CocyclesFromFoxValues → OneRootOnLine ∧ (OneRootOnLine → ExistsWeightOneDerivation ∧ ExistsGoodGeneratorPoint) ∧ (LeafTranslationRingHom → LA → L3) ∧ (TA → SecondPlaneStatement → ExistsWeightOneDerivation → ExistsGoodGeneratorPoint → L3 → T4))
end ProPGrothendieck.SO.F
