import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

def kk : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield
def BivariateSubfieldCondition (k : Subfield ℂ) (q : ℂ[X][X]) : Prop := ∀ i j, (q.coeff i).coeff j ∈ k
def AuxiliaryComplexSetCondition (S : Set ℂ) : Prop := S.Finite ∧ S ⊆ kk

def PolynomialIntegralFunctions (k : Subfield ℂ) {S : Set ℂ} {Y : Type} [TopologicalSpace Y] (p : C(Y, Lf S)) :
    Set C(Y, ℂ) := {f | ∃ q : ℂ[X][X], q.Monic ∧ BivariateSubfieldCondition k q ∧ ∀ y, q.evalEval (p y).1 (f y) = 0}

def IntegralOverRatPolynomial : Set RatFuncClosure₂ := {w | IsIntegral (Algebra.adjoin ℚ {tt}) w}
def Par (u : RatFuncClosure₂) : Prop := ∀ w, w ∈ IntegralOverRatPolynomial ↔ IsIntegral (Algebra.adjoin ℚ {u}) w
def IsRingMapOverConstants (j : Qb →+* ℂ) (L : RatFuncClosure₂ → ℂ) : Prop := (∀ c : Qb, L c = j c) ∧
  ∀ v ∈ IntegralOverRatPolynomial, ∀ w ∈ IntegralOverRatPolynomial, L (v + w) = L v + L w ∧ L (v * w) = L v * L w

def Act {S : Set ℂ} (J L : RatFuncClosure₂ → ℂ) (x y : Lf S) (g : G (Lf S)) : Prop :=
  g ∈ P x y ∧ ∀ (Y : Type) [TopologicalSpace Y] (p : C(Y, Lf S)), IsFiniteCovering p → ∀ f ∈ PolynomialIntegralFunctions kk p,
    ∀ r s, p r = x → p s = y → MovesInCover p g r s → ∀ w ∈ IntegralOverRatPolynomial, J w = f r → L w = f s

def IsPi {S : Set ℂ} (J : RatFuncClosure₂ →+* ℂ) (x : Lf S) (π : GeometricGaloisGroup₂ →ₜ* G (Lf S)) : Prop :=
  AuxiliaryComplexSetCondition S ∧ x.1 = J tt ∧ ∀ a : GeometricGaloisGroup₂, Act J (fun w => J (a.1 w)) x x (π a)

def GaloisAlgebraFact1 : Prop := ∀ S : Set ℂ, S.Finite → ∀ u : Lf S, ∃ (n : ℕ) (γ : Fin n → Path u u),
  ProfiniteFundamentalGroup u = (Subgroup.closure (Set.range fun i => cls (γ i))).topologicalClosure
def BumpFunctionExistence : Prop := ∀ (n : ℕ) (t : Fin n → ℂ), Function.Injective t → ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ),
  ∀ t' : Fin n → ℂ, (∀ i, ‖t' i - t i‖ < η) → ∃ Φ : ℂ ≃ₜ ℂ, (∀ i, Φ (t i) = t' i) ∧
    ∀ z, (∀ i, ε ≤ ‖z - t i‖) → Φ z = z
def FreeFundamentalGroup : Prop := (∃ b γ δ, Std b γ δ) ∧ ∀ b γ δ, Std b γ δ →
  Set.BijOn (ev (cls γ) (cls δ)) Set.univ (P b b)
def RingMapStatement : Prop := IsHomeomorph (inc a01)
def FibreMapExtendsToCovers : Prop := ∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [PathConnectedSpace X] (p : C(Y, X)) (q : C(Z, X)) (u : X) (β : Y → Z) (A : Set (G X)), Nice X →
  IsFiniteCovering p → IsFiniteCovering q → ProfiniteFundamentalGroup u = (Subgroup.closure A).topologicalClosure → (∀ r, p r = u → q (β r) = u) →
  (∀ g ∈ A, ∀ r s, p r = u → p s = u → MovesInCover p g r s → MovesInCover q g (β r) (β s)) →
  ∃ k : C(Y, Z), (∀ y, q (k y) = p y) ∧ ∀ r, p r = u → k r = β r

section
variable (S : Set ℂ) (Y : Type) [TopologicalSpace Y] (p : C(Y, Lf S))
def NormalityVariant : Prop := ∀ k : Subfield ℂ, k = ⊤ ∨ k = kk → ∀ f ∈ PolynomialIntegralFunctions k p, ∀ U : Set Y, IsClopen U →
  ∃ q : ℂ[X][X], q.Monic ∧ BivariateSubfieldCondition k q ∧ ∀ (x : Lf S) (F : Finset Y), (∀ r, r ∈ F ↔ r ∈ U ∧ p r = x) →
    q.map (evalRingHom x.1) = ∏ r ∈ F, (X - C (f r))
def SeparationOverSubfield (k : Subfield ℂ) : Prop := ∀ u, ∃ f ∈ PolynomialIntegralFunctions k p, Set.InjOn f (p ⁻¹' {u})
def GaloisAlgebraFact2 : Prop := ∀ (T : Set ℂ) (f : C({y : Y // (p y).1 ∉ T}, ℂ)) (q : ℂ[X][X]), T.Finite →
  q.Monic → (∀ y, q.evalEval (p y.1).1 (f y) = 0) →
  ∃ F : C(Y, ℂ), (∀ y, F y.1 = f y) ∧ ∀ y, q.evalEval (p y).1 (F y) = 0
def GaloisAlgebraFact3 : Prop := ∀ f ∈ PolynomialIntegralFunctions kk p, ∀ r s, (p r).1 ∉ kk → f r = 0 → Joined r s → f s = 0
def FunctionRingVariant : Prop := ∀ k : Subfield ℂ, (∀ f ∈ PolynomialIntegralFunctions k p, ∀ g ∈ PolynomialIntegralFunctions k p, f + g ∈ PolynomialIntegralFunctions k p ∧
  f * g ∈ PolynomialIntegralFunctions k p) ∧ (∀ c ∈ k, ContinuousMap.const Y c ∈ PolynomialIntegralFunctions k p) ∧
  (∀ f : C(Y, ℂ), (∀ y, f y = (p y).1) → f ∈ PolynomialIntegralFunctions k p) ∧ PolynomialIntegralFunctions k p ⊆ IntegralFunctions (LineFunctionAlgebra S) p
end
def CoverClassCondition (F : ∀ (S : Set ℂ) (Y : Type) [TopologicalSpace Y], C(Y, Lf S) → Prop) : Prop :=
  ∀ (S : Set ℂ) (Y : Type) [TopologicalSpace Y] (p : C(Y, Lf S)), S.Finite → IsFiniteCovering p → F S Y p
def GaloisAlgebraFact7 : Prop := CoverClassCondition NormalityVariant
def GaloisAlgebraFact8 : Prop := CoverClassCondition fun S Y _ p => SeparationOverSubfield S Y p ⊤
def DescentStatement : Prop := CoverClassCondition fun S Y _ p => S ⊆ kk → SeparationOverSubfield S Y p kk
def ContinuousRootExtension : Prop := CoverClassCondition GaloisAlgebraFact2
def GaloisAlgebraFact4 : Prop := CoverClassCondition GaloisAlgebraFact3
def FunctionRingStatement : Prop := CoverClassCondition FunctionRingVariant
def AlgebraicPointsDense : Prop := ∀ (n : Type) [Finite n] (c : n → ℂ), ∀ η > (0 : ℝ), ∃ c' : n → ℂ,
  (∀ i, c' i ∈ kk ∧ ‖c' i - c i‖ < η) ∧
  ∀ F : MvPolynomial n kk, MvPolynomial.aeval c F = 0 → MvPolynomial.aeval c' F = 0
def Near (η : ℝ) (g g' : ℂ[X][X]) : Prop := g'.Monic ∧ ∀ i j,
  ‖(g'.coeff i).coeff j - (g.coeff i).coeff j‖ < η ∧
    ((g.coeff i).coeff j = 0 → (g'.coeff i).coeff j = 0)
def SpecializationStatement : Prop := ∀ (S : Set ℂ) (u : Lf S) (g : ℂ[X][X]), AuxiliaryComplexSetCondition S → g.Monic →
  (g.map (evalRingHom u.1)).Separable → ∃ (n : ℕ) (t : Fin n → ℂ), Function.Injective t ∧
  (∀ i, t i ∉ S ∧ t i ≠ u.1) ∧ (∀ z ∉ S ∪ Set.range t, (g.map (evalRingHom z)).Separable) ∧
  ∀ η > (0 : ℝ), ∃ (g' : ℂ[X][X]) (t' : Fin n → ℂ), Near η g g' ∧ BivariateSubfieldCondition kk g' ∧
    (∀ i, ‖t' i - t i‖ < η) ∧ ∀ z ∉ S ∪ Set.range t', (g'.map (evalRingHom z)).Separable
def GaloisAlgebraFact5 : Prop := ∀ (K : Set ℂ) (g : ℂ[X][X]), IsCompact K → g.Monic →
  (∀ z ∈ K, (g.map (evalRingHom z)).Separable) → ∃ η > (0 : ℝ), ∀ g', Near η g g' →
  ∃ β : ℂ × ℂ → ℂ, ContinuousOn β {w | w.1 ∈ K ∧ g.evalEval w.1 w.2 = 0} ∧
    ∀ x ∈ K, ∀ y, g.evalEval x y = 0 → g'.evalEval x (β (x, y)) = 0 ∧
      ∀ y', g.evalEval x y' = 0 → β (x, y) = β (x, y') → y = y'
def AV : Prop := Par tt ∧ (∀ c : Qb, (c : RatFuncClosure₂) ∈ IntegralOverRatPolynomial) ∧ (∀ a : RatFuncAbsoluteGaloisGroup, ∀ w ∈ IntegralOverRatPolynomial, a w ∈ IntegralOverRatPolynomial) ∧
  (∀ w : RatFuncClosure₂, ∃ v ∈ IntegralOverRatPolynomial, ∃ d : ℚ[X], d ≠ 0 ∧ w * aeval tt d = v) ∧
  (∀ (h : Qb[X]) (u : RatFuncClosure₂), 0 < h.natDegree → aeval u h = tt → Par u) ∧
  (∀ j : Qb →+* ℂ, Set.range j = kk ∧ ∃ J : RatFuncClosure₂ →+* ℂ, IsRingMapOverConstants j J) ∧
  (∀ σ : Qb ≃ₐ[ℚ] Qb, ∃ a : RatFuncAbsoluteGaloisGroup, ∀ c : Qb, a c = σ c) ∧
  ∀ (J : RatFuncClosure₂ →+* ℂ) (u : RatFuncClosure₂), Par u → J u ∉ kk ∧
    (∀ (q : ℂ[X][X]) (z : ℂ), q.Monic → BivariateSubfieldCondition kk q → q.evalEval (J u) z = 0 → ∃ w ∈ IntegralOverRatPolynomial, J w = z) ∧
    ∀ J' : RatFuncClosure₂ →+* ℂ, J' tt = J tt → ∃ a : RatFuncAbsoluteGaloisGroup, ∀ w, J' w = J (a w)
def CoverClassFact1 : Prop := ∀ j (J : RatFuncClosure₂ →+* ℂ) L u S (x y : Lf S), S.Finite → IsRingMapOverConstants j J → IsRingMapOverConstants j L → Par u →
  x.1 = J u → y.1 = L u → ∃ g, Act J L x y g
def CoverClassFact2 : Prop := ∀ (J : RatFuncClosure₂ →+* ℂ) L u S (x y : Lf S) g h, AuxiliaryComplexSetCondition S → Par u → x.1 = J u →
  Act J L x y g → Act J L x y h → g = h
def CoverClassFact3 : Prop := ∀ J J' L S (x y z : Lf S) g h, Act J J' x y g → Act J' L y z h →
  Act J L x z (h * g)
def CoverClassFact4 : Prop := ∀ J L S T (x y : Lf S) g (h : ℂ[X]) (l : C(Lf S, Lf T)), (∀ i, h.coeff i ∈ kk) →
  (∀ z, (l z).1 = h.eval z.1) → Act J L x y g → Act J L (l x) (l y) (profinitePathMap l g)
def CoverClassFact5 : Prop := ∀ j (J : RatFuncClosure₂ →+* ℂ) S (x : Lf S), S.Finite → IsRingMapOverConstants j J → x.1 = J tt →
  ∀ g ∈ P x x, ∃ a : GeometricGaloisGroup₂, Act J (fun w => J (a.1 w)) x x g
def CoverClassFact6 : Prop := ∀ τ J L S S' (t : Lf S ≃ Lf S') E x y g, IsActionOnLine τ t E → Act J L x y g →
  Act (fun w => τ (J w)) (fun w => τ (L w)) (t x) (t y) (E g)
def PI : Prop := ∀ (J : RatFuncClosure₂ →+* ℂ) S, AuxiliaryComplexSetCondition S → (∃ (x : Lf S) (π : _), IsPi J x π) ∧
  ∀ (x : Lf S) π, IsPi J x π → Set.range π = P x x ∧
    ∀ S' (x' : Lf S') π' (i : C(Lf S', Lf S)), IsPi J x' π' → (∀ z, (i z).1 = z.1) →
      ∀ a, profinitePathMap i (π' a) = π a
def CofinalityStatement₂ : Prop := ∀ (J : RatFuncClosure₂ →+* ℂ) S, AuxiliaryComplexSetCondition S → ∀ U ∈ nhds (1 : GeometricGaloisGroup₂), ∃ S', AuxiliaryComplexSetCondition S' ∧ S ⊆ S' ∧
  ∀ (x : Lf S') π, IsPi J x π → ∀ a, π a = 1 → a ∈ U
def Dec (L : RatFuncClosure₂ → ℂ) : Set GeometricGaloisGroup₂ := {a | ∀ w ∈ IntegralOverRatPolynomial, L (a.1 w) = L w}
def GaloisAlgebraStatementA : Prop := CompactSpace GeometricGaloisGroup₂ ∧ (∀ L, IsClosed (Dec L)) ∧ ∀ j L (b : Qb) (N : ℕ) (u : RatFuncClosure₂) (z : Qb),
  IsRingMapOverConstants j L → L tt = j b → 0 < N → b + u ^ N = tt → z ^ N = 1 → ∃ a ∈ Dec L, a.1 u = z * u
def ValuationStatement₂ : Prop := (∀ b : Qb, ∃ V, Geo V ∧ V.valuation (tt - b) < 1) ∧
  (∀ V, Geo V → tt ∈ V → V = ⊤ ∨ ∃ b : Qb, V.valuation (tt - b) < 1) ∧
  (∀ j V (b : Qb), Geo V → V.valuation (tt - b) < 1 → ∃ L, IsRingMapOverConstants j L ∧ L tt = j b ∧ Ine V = Dec L)
def ConjugacyStatement : Prop := InertiaOutsideCusps.Normal ∧ ∀ V (a : GeometricGaloisGroup₂), Geo V → ∃ V', Geo V' ∧
  (∀ u, a.1 u = u → V.valuation u < 1 → V'.valuation u < 1) ∧
  Ine V' = (fun g => a * g * a⁻¹) '' Ine V
def GaloisAlgebraFact9 : Prop := ∀ J L S (x y : Lf S) g, Act J L x y g →
  (∀ a : RatFuncAbsoluteGaloisGroup, Act (fun w => J (a w)) (fun w => L (a w)) x y g) ∧
  ∀ L', (∀ w ∈ IntegralOverRatPolynomial, L' w = L w) → Act J L' x y g
def PullbackStatement : Prop := ∀ (j : Qb →+* ℂ) (q : ℂ[X][X]), q.Monic → BivariateSubfieldCondition kk q → ∃ g : Qb[X][X], g.Monic ∧
  g.map (mapRingHom j) = q ∧ ∀ u : ℂ, (q.map (evalRingHom u)).Separable →
    (g.map (algebraMap Qb[X] (RatFunc Qb))).Separable
def GaloisAlgebraFact6 : Prop := ∀ S T T0 b N k w i R o, PowerCoverData S T T0 b N k w i R o → S ⊆ kk →
  AuxiliaryComplexSetCondition T ∧ AuxiliaryComplexSetCondition T0 ∧ ex (1 / N) ^ k ∈ kk
def FiniteFillingStatement : Prop := ∀ (S S' : Set ℂ) (i : C(Lf S', Lf S)) (x : Lf S') (N : Subgroup (G (Lf S'))),
  S'.Finite → (∀ z, (i z).1 = z.1) → IsClosed (N : Set (G (Lf S'))) → N ≤ ProfiniteFundamentalGroup x →
  (∀ c ∈ ProfiniteFundamentalGroup x, ∀ n ∈ N, c * n * c⁻¹ ∈ N) →
  (∀ b ∈ S', b ∉ S → ∀ (z : Lf S') (γ : Path z z), Circ b γ → ∃ ε ∈ P z x, ε * cls γ * ε⁻¹ ∈ N) →
  ∀ g ∈ P x x, profinitePathMap i g = 1 → g ∈ N
def GaloisAlgebraStatementB : Prop := ∀ j (J : RatFuncClosure₂ →+* ℂ) L S (x : Lf S) π (b : Qb) (z : Lf S) (γ : Path z z), IsRingMapOverConstants j J →
  IsRingMapOverConstants j L → IsPi J x π → L tt = j b → Circ (j b) γ →
  ∃ ε ∈ P z x, π '' Dec L = Set.range (zp (ε * cls γ * ε⁻¹))
def InertiaStatement : Prop := ∀ j (J : RatFuncClosure₂ →+* ℂ) L S (x : Lf S) π, IsRingMapOverConstants j J → IsRingMapOverConstants j L → IsPi J x π → L tt ∉ S →
  ∀ a ∈ Dec L, π a = 1
def KernelStatement : Prop := ∀ (J : RatFuncClosure₂ →+* ℂ) (x : PuncturedLine a01) π, IsPi J x π → π.toMonoidHom.ker = InertiaOutsideCusps
def KummerStatement₂ : Prop := ∀ (J : RatFuncClosure₂ →+* ℂ) S (x : Lf S) π (b c : Qb) (z : Lf S) (γ : Path z z) (a : GeometricGaloisGroup₂)
  (N : ℕ) (r : RatFuncClosure₂), IsPi J x π → Circ (J b) γ → c ≠ 0 → 0 < N → r ^ N = c * (tt - b) →
  ∀ ε ∈ P z x, π a = ε * cls γ * ε⁻¹ → J (a.1 r) = ex (1 / N) * J r
def GaloisAlgebraFact10 : Prop := ∀ j (J : RatFuncClosure₂ →+* ℂ) S (x : Lf S) π τ (t : Lf S ≃ Lf S) E (a : RatFuncAbsoluteGaloisGroup), IsRingMapOverConstants j J →
  IsPi J x π → IsActionOnLine τ t E → (∀ c : Qb, τ (j c) = J (a c)) → ∃ c ∈ P x (t x),
  ∀ g g' : GeometricGaloisGroup₂, g'.1 = a * g.1 * a⁻¹ → E (π g) = c * π g' * c⁻¹
def GaloisAlgebraFact11 : Prop := ∀ (j σ : Qb →+* ℂ) B E τ (t : PuncturedLine a01 ≃ PuncturedLine a01) F, Pre j σ E B → Tr j σ E →
  (∀ c, τ (j c) = σ c) → IsActionOnLine τ t F →
  ∀ (Γ : Type) [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (ρ : G (PuncturedLine a01) →ₜ* Γ), ∃ (u : Qb) (x : PuncturedLine a01), x.1 = j u ∧ ∀ g ∈ P x x, ∀ g',
    E _ (profinitePathMap (inc a01) g) = profinitePathMap (inc a01) g' → ρ g' = ρ (F g)
def GaloisAlgebraFact12 : Prop := ∀ (j σ : Qb →+* ℂ) B E τ (t : PuncturedLine a01 ≃ PuncturedLine a01) F (b : PuncturedLine a01), Pre j σ E B →
  Tr j σ E → (∀ c, τ (j c) = σ c) → IsActionOnLine τ t F → b.1 = 1 / 2 → ∃ c ∈ P b b, ∀ g ∈ P b b,
    E _ (profinitePathMap (inc a01) g) = profinitePathMap (inc a01) (c * F g * c⁻¹)
def IsContinuationInCircleBasis (j : Qb →+* ℂ) (π : GeometricGaloisGroup₂ →ₜ* F2) {b : PuncturedLine a01} (γ δ : Path b b) : Prop :=
  Std b γ δ ∧ ∃ (J : RatFuncClosure₂ →+* ℂ) (x : PuncturedLine a01) (π0 : _), IsRingMapOverConstants j J ∧ IsPi J x π0 ∧ ∃ ε ∈ P b x,
    ∀ a, π0 a = ε * ev (cls γ) (cls δ) (π a) * ε⁻¹
def GaloisAlgebraFact13 : Prop := ∀ j, ∃ (π : _) (b : PuncturedLine a01) (γ δ : Path b b), IsContinuationInCircleBasis j π γ δ ∧ Function.Surjective π
def GaloisAlgebraFact14 : Prop := ∀ j π (b : PuncturedLine a01) (γ δ : Path b b) (σ : Qb ≃ₐ[ℚ] Qb) τ (t : PuncturedLine a01 ≃ PuncturedLine a01) F
  (e : F2 → F2), IsContinuationInCircleBasis j π γ δ → Function.Surjective π → (∀ c, τ (j c) = j (σ c)) → IsActionOnLine τ t F →
  (∃ c ∈ P b b, ∀ w, F (ev (cls γ) (cls δ) w) = c * ev (cls γ) (cls δ) (e w) * c⁻¹) → Ind π σ e
def JO3 : Prop := ∀ j π (b : PuncturedLine a01) (γ δ : Path b b), IsContinuationInCircleBasis j π γ δ → Function.Surjective π →
  Gen j π tt fx ∧ Gen j π (1 - tt) fy
def JO4 : Prop := ∀ j π (b : PuncturedLine a01) (γ δ : Path b b), IsContinuationInCircleBasis j π γ δ → Function.Surjective π →
  Mark j π
def Crit (h : ℚ[X]) (Z W : Set Qb) : Prop :=
  0 < h.natDegree ∧ ∀ z : Qb, z ∈ Z ∨ aeval z (derivative h) = 0 → aeval z h ∈ W
def BelyiStep1 : Prop := ∀ Z : Set Qb, Z.Finite → ∃ h, Crit h Z (Set.range (algebraMap ℚ Qb))
def BelyiStep2 : Prop := ∀ Z : Set Qb, Z.Finite → Z ⊆ Set.range (algebraMap ℚ Qb) → ∃ h, Crit h Z {0, 1}
def BelyiStatement : Prop := ∀ Z : Set Qb, Z.Finite → ∃ h, Crit h Z {0, 1}
def GaloisFixedStatement : Prop := ∀ (h : Qb[X]) (w : RatFuncClosure₂), aeval w h = tt →
  (∀ z, (derivative h).eval z = 0 → h.eval z = 0 ∨ h.eval z = 1) → ∀ a ∈ InertiaOutsideCusps, a.1 w = w
def FixedElementIsPolynomialQuotient : Prop := ∀ (h : Qb[X]) (w v : RatFuncClosure₂), aeval w h = tt → (∀ g : GeometricGaloisGroup₂, g.1 w = w → g.1 v = v) →
  v ∈ IntegralOverRatPolynomial → ∃ q : Qb[X], aeval w q = v
def GaloisAlgebraFact15 : Prop := ∀ a : RatFuncAbsoluteGaloisGroup, (∀ g g' : GeometricGaloisGroup₂, g'.1 = a * g.1 * a⁻¹ → g⁻¹ * g' ∈ InertiaOutsideCusps) → a ∈ GeometricGaloisGroup₂

def invarianceImplication : Prop := AV → GaloisAlgebraFact9
def pullbackImplication : Prop := AV → PullbackStatement
def fibreMapExtendsOfInputs : Prop := C1 → FibreMapExtendsToCovers
def normalityImplication : Prop := GaloisTopologyFact1 → R0 → V1 → GaloisAlgebraFact7
def separationImplication : Prop := R1 → V1 → FunctionRingStatement → GaloisAlgebraFact8
def galoisIdentityImplication : Prop := C1 → C2 → FillingStatement → GaloisAlgebraFact4
def specializationImplication : Prop := AlgebraicPointsDense → SpecializationStatement
def descentOfInputs : Prop := C1 → C2 → GaloisTopologyFact1 → GaloisAlgebraFact1 → BumpFunctionExistence → FibreMapExtendsToCovers → SeparableRootCover → GaloisAlgebraFact7 → GaloisAlgebraFact8 → ContinuousRootExtension → SpecializationStatement → GaloisAlgebraFact5 → DescentStatement
def actionFirstImplication : Prop := PullbackStatement → C1 → C2 → GaloisTopologyFact1 → GaloisAlgebraFact7 → FunctionRingStatement → AV → CoverClassFact1
def actionSecondImplication : Prop := C1 → C3 → GaloisTopologyFact1 → DescentStatement → AV → CoverClassFact2
def actionThirdImplication : Prop := C1 → CoverClassFact3
def actionFourthImplication : Prop := C1 → C2 → CoverClassFact4
def actionFifthImplication : Prop := C1 → C2 → GaloisAlgebraFact4 → FunctionRingStatement → AV → CoverClassFact5
def actionSixthImplication : Prop := C1 → R2 → L1 → FunctionRingStatement → CoverClassFact6
def galoisAlgebraStatement1 : Prop := GaloisAlgebraFact9 → C1 → C3 → GaloisTopologyFact1 → DescentStatement → AV → CoverClassFact1 → CoverClassFact2 → CoverClassFact3 → CoverClassFact4 → CoverClassFact5 → PI
def cofinalityImplication : Prop := C1 → SeparableRootCover → GaloisTopologyFact3 → AV → CofinalityStatement₂
def lIN : Prop := GaloisAlgebraFact9 → GaloisAlgebraFact6 → GaloisTopologyFact2 → RotationIsCuspLoopPower → GaloisActionLimitStatement → X1 → AV → GaloisAlgebraStatementA → CoverClassFact1 → CoverClassFact2 → CoverClassFact3 → CoverClassFact4 → GaloisAlgebraStatementB
def invarianceBaseLemma : Prop := GaloisAlgebraFact9 → AV → CoverClassFact1 → CoverClassFact2 → CoverClassFact3 → InertiaStatement
def kernelOfInputs : Prop := X1 → AV → PI → CofinalityStatement₂ → GaloisAlgebraStatementA → ValuationStatement₂ → ConjugacyStatement → FiniteFillingStatement → GaloisAlgebraStatementB → InertiaStatement → KernelStatement
def kummerOfInputs : Prop := C1 → SeparableRootCover → AV → KummerStatement₂
def independenceImplication : Prop := GaloisAlgebraFact9 → AV → CoverClassFact1 → CoverClassFact2 → CoverClassFact3 → CoverClassFact6 → GaloisAlgebraFact10
def lTR1 : Prop := PullbackStatement → C1 → C2 → C3 → GaloisTopologyFact1 → FillingStatement → RingMapStatement → R2 → L1 → SeparableRootCover → GaloisAlgebraFact7 → FunctionRingStatement → DescentStatement → AV → GaloisAlgebraFact11
def galoisAuxiliaryImplication : Prop := GaloisTopologyFact1 → RingMapStatement → GaloisActionLimitStatement → GaloisAlgebraFact11 → GaloisAlgebraFact12
def joinFirstImplication : Prop := GaloisTopologyFact1 → FreeFundamentalGroup → AV → PI → GaloisAlgebraFact13
def joinSecondImplication : Prop := FreeFundamentalGroup → AV → GaloisAlgebraFact10 → GaloisAlgebraFact14
def joinThirdImplication : Prop := FreeFundamentalGroup → X1 → ValuationStatement₂ → ConjugacyStatement → GaloisAlgebraStatementB → KummerStatement₂ → JO3
def joinFourthImplication : Prop := FreeFundamentalGroup → V1 → V4 → G5 → KernelStatement → GaloisAlgebraFact14 → JO3 → JO4
def joinImplication : Prop := FreeFundamentalGroup → RingMapStatement → FieldIsoExtension → L1 → GaloisAlgebraFact12 → GaloisAlgebraFact13 → GaloisAlgebraFact14 → JO4 → JoinStep
def galoisAlgebraStatement2 : Prop := BelyiStep1 → BelyiStep2 → BelyiStatement
def baseBelyiImplication : Prop := AV → BelyiStatement → GaloisFixedStatement → FixedElementIsPolynomialQuotient → GaloisAlgebraFact15
def belyiImplication : Prop := GaloisAlgebraFact15 → BelyiStep

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
