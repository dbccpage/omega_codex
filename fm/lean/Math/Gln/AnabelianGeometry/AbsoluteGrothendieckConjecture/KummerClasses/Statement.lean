import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Statement

namespace AbsoluteGrothendieck.KummerClassesFrobenius
open MeasureTheory Polynomial
open scoped Pointwise Classical
noncomputable section

section Alg
variable {Ω : Type} [Field Ω]
def EigSum {M : Type} [AddCommGroup M] [Module Ω M] (U : Finset Ω) (T : M → M) (x : M) : Prop :=
  ∃ c : Ω → M, (∀ u ∈ U, T (c u) = u • c u) ∧ x = ∑ u ∈ U, c u
def ProductEigenvectorSums (U : Finset Ω) (Φ : Ω → Ω) : Set Ω := {h | EigSum (U * U) Φ h}
def HasWellDefinedMonomialDegree (U : Finset Ω) : Prop :=
  ∀ α β : Ω → ℕ, ∏ u ∈ U, u ^ α u = ∏ u ∈ U, u ^ β u → ∑ u ∈ U, α u = ∑ u ∈ U, β u
def IntAt {ι S : Type} (t : S → ι → Ω) (y : S → Ω) : Prop :=
  ∃ c : MvPolynomial ι Ω, MvPolynomial.eval (fun _ : ι => (1 : Ω)) c ≠ 0 ∧
    ∃ P : Polynomial (MvPolynomial ι Ω), P.Monic ∧
      ∀ s : S, P.eval₂ (MvPolynomial.eval (t s)) (MvPolynomial.eval (t s) c * y s) = 0
end Alg

def ConjugatesCommonAbsoluteValue : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (U : Finset Ω) (ρ : ℝ), 1 < ρ →
  (∀ u ∈ U, ∃ p : ℚ[X], p ≠ 0 ∧ aeval u p = 0 ∧ ∀ z : ℂ, aeval z p = 0 → ‖z‖ = ρ) → HasWellDefinedMonomialDegree U
def IntegralAtClosedUnderAdd : Prop := ∀ (Ω : Type) [Field Ω] (ι S : Type) (t : S → ι → Ω) (y y' : S → Ω),
  IntAt t y → IntAt t y' → IntAt t (y + y') ∧ IntAt t (y - y')
def FrobeniusDegreeArgument : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : Ω →+* Ω) (U : Finset Ω) (h : Ω),
  (∀ u ∈ U, Φ u = u) → HasWellDefinedMonomialDegree U → h ∈ ProductEigenvectorSums U Φ →
  IntAt (fun (s : ℕ × Ωˣ) (u : U) => (s.2 : Ω) * (u : Ω) ^ s.1) (fun s : ℕ × Ωˣ => (s.2 : Ω) * Φ^[s.1] h) → h = 0
def DeterminantStatement : Prop := ∀ (Ω : Type) [Field Ω] (ι S : Type) (a b n : Type) [Fintype a] [Fintype b] [Fintype n]
    (A : Matrix n a (MvPolynomial ι Ω)) (B G : Matrix n b (MvPolynomial ι Ω)) (t : S → ι → Ω) (y : S → Ω)
    (ε : S → n → Ω),
  (∀ v : n → Ω, ∃ (x : a → Ω) (x' : b → Ω), (A.map (MvPolynomial.eval fun _ : ι => (1 : Ω))).mulVec x +
    (B.map (MvPolynomial.eval fun _ : ι => (1 : Ω))).mulVec x' = v) →
  (∀ s : S, ε s ≠ 0 ∧ Matrix.vecMul (ε s) (A.map (MvPolynomial.eval (t s))) = 0 ∧
    Matrix.vecMul (ε s) (G.map (MvPolynomial.eval (t s))) =
      y s • Matrix.vecMul (ε s) (B.map (MvPolynomial.eval (t s)))) → IntAt t y

section Curve
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
def ResidueInLinearFamilies : Prop := ∀ (ι S : Type) [Fintype ι] (f g g' : ι → F) (t : S → ι → k) (V : S → Place k F),
  (∀ i : ι, f i ∈ WW (0 : Dv k F) ∧ g i ∈ WW (0 : Dv k F) ∧ g' i ∈ WW (0 : Dv k F)) →
  ∑ i : ι, f i ≠ 0 → (∀ W : Place k F, formOrder₂ W (∑ i : ι, f i) ≤ 1) →
  (∀ s : S, ∑ i : ι, t s i • f i ≠ 0 ∧ formOrder₂ (V s) (∑ i : ι, t s i • f i) = 1) →
  IntAt t fun s : S => placeResidue (V s) ((∑ i : ι, t s i • g i) * (∑ i : ι, t s i • g' i) / ∑ i : ι, t s i • f i)
variable {k F}
def Semi (Φ : k ≃+* k) (σ : F ≃+* F) : Prop := ∀ c : k, σ (algebraMap k F c) = algebraMap k F (Φ c)
variable (k) in
def fm (σ : F ≃+* F) (g : F) : F := σ g * dx k F (σ (algebraMap (RatFunc k) F RatFunc.X))
def Tri (U : Finset k) (σ : F ≃+* F) (ω η θ : F) (V W : Place k F) : Prop :=
  ω ∈ WW (0 : Dv k F) ∧ η ∈ WW (0 : Dv k F) ∧ θ ∈ WW (0 : Dv k F) ∧ EigSum U (fm k σ) ω ∧ EigSum U (fm k σ) η ∧
    EigSum U (fm k σ) θ ∧ ω ≠ 0 ∧ (∀ Z : Place k F, formOrder₂ Z ω ≤ 1) ∧ formOrder₂ V ω = 1 ∧ formOrder₂ W ω = 1
def ResidueDifference (ω η θ : F) (V W : Place k F) : k := -placeResidue V (η * θ / ω) + placeResidue W (η * θ / ω)
variable (k F)
def ResidueAtSimplePole : Prop := ∀ (V : Place k F) (π a : F) (y : k), IsUnif V π →
  V.1.valuation (π * (a / dx k F π) - algebraMap k F y) < 1 → placeResidue V a = y
def ResiduesAlongOrbit : Prop := ∀ (Φ : k ≃+* k) (σ : F ≃+* F) (U : Finset k) (ω η θ : F) (V W : Place k F),
  (∀ u ∈ U, Φ u = u) → Semi Φ σ → Tri U σ ω η θ V W →
  IntAt (fun (s : ℕ × kˣ) (u : U) => (s.2 : k) * (u : k) ^ s.1) fun s : ℕ × kˣ => (s.2 : k) * Φ^[s.1] (ResidueDifference ω η θ V W)
def DegreeOnePlaces : Prop := ∀ (Φ : k ≃+* k) (σ : F ≃+* F) (U : Finset k) (ω η θ : F) (V W : Place k F),
  (∀ u ∈ U, Φ u = u) → HasWellDefinedMonomialDegree U → Semi Φ σ → Tri U σ ω η θ V W → ResidueDifference ω η θ V W ∈ ProductEigenvectorSums U Φ → ResidueDifference ω η θ V W = 0
def DegreeArgumentTwoCurves : Prop := ∀ (F' : Type) [Field F'] [Algebra (RatFunc k) F'] [FiniteDimensional (RatFunc k) F']
    [Algebra k F'] [IsScalarTower k (RatFunc k) F'] (Φ : k ≃+* k) (σ : F ≃+* F) (σ' : F' ≃+* F') (U : Finset k)
    (ω η θ : F) (V W : Place k F) (ω' η' θ' : F') (V' W' : Place k F'),
  (∀ u ∈ U, Φ u = u) → HasWellDefinedMonomialDegree U → Semi Φ σ → Semi Φ σ' → Tri U σ ω η θ V W → Tri U σ' ω' η' θ' V' W' →
  ResidueDifference ω η θ V W - ResidueDifference ω' η' θ' V' W' ∈ ProductEigenvectorSums U Φ → ResidueDifference ω η θ V W = ResidueDifference ω' η' θ' V' W'
end Curve

section Par
variable (q : ℕ) [Fact q.Prime] (V : Type) [NormedAddCommGroup V] [NormedSpace ℚ_[q] V] [FiniteDimensional ℚ_[q] V]
  [MeasurableSpace V] [BorelSpace V] (E : Type) [NormedAddCommGroup E] [NormedSpace ℚ_[q] E]
def ZerosStatement : Prop := ∀ (μ : Measure V) [μ.IsAddHaarMeasure] (f : V → E) (Z : Set V),
  AnalyticOnNhd ℚ_[q] f Z → (∀ x ∈ Z, f x = 0) → μ Z ≠ 0 → ∃ x ∈ Z, ∀ᶠ y in nhds x, f y = 0
def ManyParallelograms : Prop := ∀ (μ : Measure V) [μ.IsAddHaarMeasure] [SFinite μ] (Λ : AddSubgroup V) (e₀ : V) (S : Set V),
  IsOpen (Λ : Set V) → IsCompact (Λ : Set V) → MeasurableSet S → (∀ x ∈ S, x - e₀ ∈ Λ) →
  μ S ^ 4 ≤ μ Λ * (μ.prod (μ.prod μ))
    {z : V × V × V | z.1 ∈ S ∧ z.1 + z.2.1 ∈ S ∧ z.1 + z.2.2 ∈ S ∧ z.1 + z.2.1 + z.2.2 ∈ S}
def Aff {V : Type} [NormedAddCommGroup V] {Γ : Type} [Mul Γ] (B : Set V) (A : V → Γ) : Prop :=
  (∀ x ∈ B, ∀ᶠ y in nhds x, A y = A x) ∧
    ∀ x a b : V, x ∈ B → x + a ∈ B → x + b ∈ B → A x * A (x + a + b) = A (x + a) * A (x + b)
def HessianVanishesOnOpen : Prop := ∀ (μ : Measure V) [μ.IsAddHaarMeasure] (Λ : AddSubgroup V) (e₀ : V) (G : V → E)
    (Γ : ℕ → Type) [∀ m : ℕ, Mul (Γ m)] (A : ∀ m : ℕ, V → Γ m) (S : ℕ → Set V) (ε : ℕ → ℝ) (c : ENNReal),
  IsOpen (Λ : Set V) → IsCompact (Λ : Set V) → AnalyticOnNhd ℚ_[q] G {x | x - e₀ ∈ Λ} →
  (∀ m : ℕ, Aff {x | x - e₀ ∈ Λ} (A m)) → (∀ m : ℕ, ∀ x ∈ S m, x - e₀ ∈ Λ) → Filter.Tendsto ε Filter.atTop (nhds 0) →
  (∀ m : ℕ, ∀ x₁ ∈ S m, ∀ x₂ ∈ S m, ∀ x₃ ∈ S m, ∀ x₄ ∈ S m, A m x₁ * A m x₄ = A m x₂ * A m x₃ →
    ‖G x₁ + G x₄ - G x₂ - G x₃‖ ≤ ε m) →
  c ≠ 0 → (∃ᶠ m in Filter.atTop, c ≤ μ (S m)) →
  ∃ W : Set V, IsOpen W ∧ W.Nonempty ∧ ∀ x ∈ W, x - e₀ ∈ Λ ∧
    ∀ a b : V, fderiv ℚ_[q] (fderiv ℚ_[q] G) x a b = 0
end Par

section Cls
variable {q : ℕ} [Fact q.Prime]
structure IsLog (Lg : ℂ_[q] → ℂ_[q]) : Prop where
  mul : ∀ x y : ℂ_[q], x ≠ 0 → y ≠ 0 → Lg (x * y) = Lg x + Lg y
  prime : Lg (q : ℂ_[q]) = 0
  ser : ∀ t : ℂ_[q], ‖t‖ < 1 → HasSum (fun k : ℕ => (-1) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[q])) (Lg (1 + t))
def Disc (K : Subfield ℂ_[q]) : Prop :=
  ∃ e : ℕ, 0 < e ∧ ∀ x ∈ K, x ≠ 0 → ∃ a : ℤ, ‖x‖ ^ e = (q : ℝ) ^ a
def zp (ζ : ℕ → ℂ_[q]) (m : ℕ) (x : ℤ_[q]) : ℂ_[q] := ζ m ^ (PadicInt.toZModPow m x).val
variable {D : Type} [Group D] [MulSemiringAction D ℂ_[q]]
structure Base (I : Subgroup D) (K : Subfield ℂ_[q]) : Prop where
  iso : ∀ (g : D) (x : ℂ_[q]), ‖g • x‖ = ‖x‖
  nor : I.Normal
  cl : IsClosed (K : Set ℂ_[q])
  disc : Disc K
  stab : ∀ (g : D), ∀ x ∈ K, g • x ∈ K
  triv : ∀ g ∈ I, ∀ x ∈ K, g • x = x
  fix : ∀ x : ℂ_[q], IsAlgebraic K x → (∀ g ∈ I, g • x = x) → x ∈ K
structure Cyc (ζ : ℕ → ℂ_[q]) (χ : D →* ℤ_[q]ˣ) : Prop where
  prim : ∀ m : ℕ, IsPrimitiveRoot (ζ m) (q ^ m)
  comp : ∀ m : ℕ, ζ (m + 1) ^ q = ζ m
  act : ∀ (g : D) (m : ℕ), g • ζ m = zp ζ m (χ g)
def HoldsOnOpenSubgroup (I : Subgroup D) (K : Subfield ℂ_[q]) (p : D → Prop) : Prop :=
  ∃ s : Finset ℂ_[q], (∀ x ∈ s, IsAlgebraic K x) ∧ ∀ g ∈ I, (∀ x ∈ s, g • x = x) → p g
def Coc (I : Subgroup D) (K : Subfield ℂ_[q]) (χ : D →* ℤ_[q]ˣ) (a : D → ℤ_[q]) : Prop :=
  (∀ g ∈ I, ∀ h ∈ I, a (g * h) = a g + χ g * a h) ∧ ∀ m : ℕ, HoldsOnOpenSubgroup I K fun g : D => (q : ℤ_[q]) ^ m ∣ a g
def IsCl (I : Subgroup D) (K : Subfield ℂ_[q]) (ζ : ℕ → ℂ_[q]) (Lg : ℂ_[q] → ℂ_[q]) (C : ℝ) (a : D → ℤ_[q])
    (l : ℂ_[q]) : Prop :=
  ∀ m : ℕ, ∃ β : ℂ_[q], β ≠ 0 ∧ IsAlgebraic K β ∧ (∀ g ∈ I, g • β = zp ζ m (a g) * β) ∧
    ‖l - Lg (β ^ q ^ m)‖ ≤ C / (q : ℝ) ^ m
def FixesIntermediateField (I : Subgroup D) (K : Subfield ℂ_[q]) (L : IntermediateField K ℂ_[q]) (g : D) : Prop :=
  g ∈ I ∧ ∀ x ∈ L, g • x = x
structure OrdinaryFrobeniusLattice (I : Subgroup D) (K : Subfield ℂ_[q]) (χ : D →* ℤ_[q]ˣ) {H : Type} [AddCommGroup H] [Module ℤ_[q] H]
    (ρ : Representation ℤ_[q] D H) (H₀ : Submodule ℤ_[q] H) (Φ : D) (U : Finset ℂ_[q]) : Prop where
  sat : ∀ x : H, (q : ℤ_[q]) • x ∈ H₀ → x ∈ H₀
  stab : ∀ g : D, ∀ x ∈ H₀, ρ g x ∈ H₀
  quo : ∀ g ∈ I, ∀ x : H, ρ g x - x ∈ H₀
  sub : ∀ g ∈ I, ∀ x ∈ H₀, ρ g x = (χ g : ℤ_[q]) • x
  cont : ∀ m : ℕ, HoldsOnOpenSubgroup I K fun g : D => ∀ x : H, ∃ y : H, ρ g x - x = (q : ℤ_[q]) ^ m • y
  fixU : ∀ u ∈ U, Φ • u = u
  pol : ∃ p : ℤ_[q][X], (∃ c : ℂ_[q], c ≠ 0 ∧
      p.map ((algebraMap ℚ_[q] ℂ_[q]).comp (algebraMap ℤ_[q] ℚ_[q])) = C c * ∏ u ∈ U, (X - C u)) ∧
    (∀ x : H, aeval (ρ Φ) p x ∈ H₀) ∧ ∀ x ∈ H₀, aeval ((χ Φ : ℤ_[q]) • ρ Φ⁻¹) p x = 0
def PP (I : Subgroup D) (K : Subfield ℂ_[q]) (L : IntermediateField K ℂ_[q]) (ζ : ℕ → ℂ_[q]) {H : Type}
    [AddCommGroup H] [Module ℤ_[q] H] (ρ : Representation ℤ_[q] D H) (m : ℕ) : Set D :=
  {g | FixesIntermediateField I K L g ∧ g • ζ m = ζ m ∧ ∀ x : H, ∃ y : H, ρ g x - x = (q : ℤ_[q]) ^ m • y}
end Cls

section ClsStmt
variable (q : ℕ) [Fact q.Prime]
def PadicLogExists : Prop := ∃ Lg : ℂ_[q] → ℂ_[q], IsLog Lg
def PadicLogEquivariant : Prop := ∀ (Lg : ℂ_[q] → ℂ_[q]) (φ : ℂ_[q] →+* ℂ_[q]), IsLog Lg → (∀ x : ℂ_[q], ‖φ x‖ = ‖x‖) →
  ∀ x : ℂ_[q], x ≠ 0 → Lg (φ x) = φ (Lg x)
def PadicLogBoundedOnDiscrete : Prop := ∀ (Lg : ℂ_[q] → ℂ_[q]) (K : Subfield ℂ_[q]), IsLog Lg → Disc K →
  ∃ C : ℝ, ∀ x ∈ K, x ≠ 0 → ‖Lg x‖ ≤ C
def PadicLogExp : Prop := ∀ (Lg : ℂ_[q] → ℂ_[q]) (x : ℂ_[q]), IsLog Lg → ‖x‖ ≤ ‖(q : ℂ_[q])‖ ^ 2 →
  NormedSpace.exp x ≠ 0 ∧ Lg (NormedSpace.exp x) = x ∧
    ∀ K : Subfield ℂ_[q], IsClosed (K : Set ℂ_[q]) → x ∈ K → NormedSpace.exp x ∈ K
def EigenvectorSumsEqKernel : Prop := ∀ (φ : ℂ_[q] →+* ℂ_[q]) (U : Finset ℂ_[q]), (∀ x : ℂ_[q], ‖φ x‖ = ‖x‖) → (∀ u ∈ U, φ u = u) →
  ∃ T : ℂ_[q] →L[ℚ_[q]] ℂ_[q], ∀ h : ℂ_[q], T h = 0 ↔ EigSum U φ h
variable (D : Type) [Group D] [MulSemiringAction D ℂ_[q]]
def CyclotomicCharacterLaws : Prop := ∃ (ζ : ℕ → ℂ_[q]) (χ : D →* ℤ_[q]ˣ), Cyc ζ χ
def InertiaActionStatement₂ : Prop := ∀ (I : Subgroup D) (K₀ K : Subfield ℂ_[q]), (∀ (g : D) (x : ℂ_[q]), ‖g • x‖ = ‖x‖) → I.Normal →
  (∀ x : ℂ_[q], x ∈ K₀ ↔ IsAlgebraic ℚ_[q] x ∧ ∀ g ∈ I, g • x = x) → (K : Set ℂ_[q]) = closure (K₀ : Set ℂ_[q]) →
  Disc K₀ → Base I K
def FinitenessProperties : Prop := ∀ (I : Subgroup D) (K : Subfield ℂ_[q]) (L : IntermediateField K ℂ_[q]) [FiniteDimensional K L],
  Base I K → Disc L.toSubfield ∧ IsClosed (L : Set ℂ_[q]) ∧
    (∀ x : ℂ_[q], IsAlgebraic K x → (∀ g : D, FixesIntermediateField I K L g → g • x = x) → x ∈ L) ∧
    ∀ (ζ : ℕ → ℂ_[q]) (χ : D →* ℤ_[q]ˣ), Cyc ζ χ → ∃ g : D, FixesIntermediateField I K L g ∧ χ g ≠ 1
def ClassStatement : Prop := ∀ (I : Subgroup D) (K : Subfield ℂ_[q]) (ζ : ℕ → ℂ_[q]) (χ : D →* ℤ_[q]ˣ) (Lg : ℂ_[q] → ℂ_[q]),
  Base I K → Cyc ζ χ → IsLog Lg → ∃ (C : ℝ) (la : (D → ℤ_[q]) → ℂ_[q]),
    (∀ a : D → ℤ_[q], Coc I K χ a → IsCl I K ζ Lg C a (la a)) ∧
    (∀ a b : D → ℤ_[q], Coc I K χ a → Coc I K χ b → la (a + b) = la a + la b) ∧
    (∀ (a : D → ℤ_[q]) (r : ℤ_[q]), Coc I K χ a → la (r • a) = (r : ℚ_[q]) • la a) ∧
    (∀ (a : D → ℤ_[q]) (r : ℤ_[q]), (∀ g ∈ I, a g = ((χ g : ℤ_[q]) - 1) * r) → la a = 0) ∧
    ∀ (a b : D → ℤ_[q]) (Φ : D), Coc I K χ a → (∀ g ∈ I, b g = χ Φ * a (Φ⁻¹ * g * Φ)) → la b = Φ • la a
def TrivialKummerCharacterCocycles : Prop := ∀ (I : Subgroup D) (K : Subfield ℂ_[q]) (L : IntermediateField K ℂ_[q]) [FiniteDimensional K L]
    (ζ : ℕ → ℂ_[q]) (χ : D →* ℤ_[q]ˣ) (Lg : ℂ_[q] → ℂ_[q]) (J : Type) [Fintype J] (a : J → D → ℤ_[q]) (l : J → ℂ_[q])
    (C : ℝ), Base I K → Cyc ζ χ → IsLog Lg → (∀ j : J, Coc I K χ (a j) ∧ IsCl I K ζ Lg C (a j) (l j)) →
  ∃ C' : ℝ, ∀ (m : ℕ) (γ : ℂ_[q]), γ ≠ 0 → γ ^ q ^ m ∈ L →
    (∀ g : D, FixesIntermediateField I K L g → g • ζ m = ζ m → (∀ j : J, (q : ℤ_[q]) ^ m ∣ a j g) → g • γ = γ) →
    ∃ n : J → ℕ, ‖Lg (γ ^ q ^ m) - ∑ j : J, (n j : ℂ_[q]) * l j‖ ≤ C' / (q : ℝ) ^ m
variable (H : Type) [AddCommGroup H] [Module ℤ_[q] H] [Module.Finite ℤ_[q] H] [Module.Free ℤ_[q] H]
def TrivialKummerLogNearEigenvectors : Prop := ∀ (I : Subgroup D) (K : Subfield ℂ_[q]) (L : IntermediateField K ℂ_[q]) [FiniteDimensional K L]
    (ζ : ℕ → ℂ_[q]) (χ : D →* ℤ_[q]ˣ) (Lg : ℂ_[q] → ℂ_[q]) (ρ : Representation ℤ_[q] D H) (H₀ : Submodule ℤ_[q] H)
    (Φ : D) (U : Finset ℂ_[q]), Base I K → Cyc ζ χ → IsLog Lg → OrdinaryFrobeniusLattice I K χ ρ H₀ Φ U →
  ∃ C : ℝ, ∀ (m : ℕ) (γ : ℂ_[q]), γ ≠ 0 → γ ^ q ^ m ∈ L → (∀ g ∈ PP I K L ζ ρ m, g • γ = γ) →
    ∃ ξ ∈ ProductEigenvectorSums U fun x : ℂ_[q] => Φ • x, ‖Lg (γ ^ q ^ m) - ξ‖ ≤ C / (q : ℝ) ^ m
def SecondAuxiliaryStatement : Prop := ∀ (I : Subgroup D) (K : Subfield ℂ_[q]) (L : IntermediateField K ℂ_[q]) [FiniteDimensional K L]
    (ζ : ℕ → ℂ_[q]) (χ : D →* ℤ_[q]ˣ) (Lg : ℂ_[q] → ℂ_[q]) (ρ : Representation ℤ_[q] D H) (H₀ : Submodule ℤ_[q] H)
    (Φ : D) (U : Finset ℂ_[q]) (V : Type) [NormedAddCommGroup V] [NormedSpace ℚ_[q] V] [FiniteDimensional ℚ_[q] V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (Λ : AddSubgroup V) (e₀ : V)
    (La : V → ℂ_[q]) (A : ℕ → V → D → ℂ_[q]) (S : ℕ → Set V) (C : ℝ) (c : ENNReal),
  Base I K → Cyc ζ χ → IsLog Lg → OrdinaryFrobeniusLattice I K χ ρ H₀ Φ U →
  IsOpen (Λ : Set V) → IsCompact (Λ : Set V) → AnalyticOnNhd ℚ_[q] La {x | x - e₀ ∈ Λ} →
  (∀ m : ℕ, Aff {x | x - e₀ ∈ Λ} fun (x : V) (g : PP I K L ζ ρ m) => A m x g) →
  (∀ m : ℕ, ∀ x ∈ S m, x - e₀ ∈ Λ ∧ ∃ γ : ℂ_[q], γ ≠ 0 ∧ γ ^ q ^ m ∈ L ∧
    ‖Lg (γ ^ q ^ m) - La x‖ ≤ C / (q : ℝ) ^ m ∧ ∀ g ∈ PP I K L ζ ρ m, g • γ * A m x g = γ) →
  c ≠ 0 → (∃ᶠ m in Filter.atTop, c ≤ μ (S m)) →
  ∃ W : Set V, IsOpen W ∧ W.Nonempty ∧ ∀ x ∈ W, x - e₀ ∈ Λ ∧
    ∀ a b : V, fderiv ℚ_[q] (fderiv ℚ_[q] La) x a b ∈ ProductEigenvectorSums U fun x : ℂ_[q] => Φ • x
end ClsStmt

end
end AbsoluteGrothendieck.KummerClassesFrobenius
