import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CoefficientOperators

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
section
variable {G A n : Type} [Group G] {g : ℕ}
def cm (a b : Fin g → G) (i : Fin g) : G := a i * b i * (a i)⁻¹ * (b i)⁻¹
def pf (a b : Fin g → G) (i : Fin g) : G := ((List.ofFn (cm a b)).take i).prod
def cv [AddCommGroup A] (c : G → G → A) (a b : Fin g → G) : A := ∑ i, (c (a i) (b i) - c (b i) (a i) - c (cm a b i) (b i * a i) + c (pf a b i) (cm a b i))
def IsTrivialActionTwoCocycle [Add A] (c : G → G → A) : Prop := ∀ x y z, c x y + c (x * y) z = c x (y * z) + c y z
variable [CommRing A] [Fintype n] [DecidableEq n]
def ad (u : GL n A) (x : Matrix n n A) : Matrix n n A := u.1 * x * u⁻¹.1
def RelationDerivative (α β : Fin g → GL n A) (ξ : Fin g ⊕ Fin g → Matrix n n A) : Matrix n n A := ∑ i, ad (pf α β i) (ξ (.inl i) * (α i)⁻¹.1 + ad (α i) (ξ (.inr i) * (β i)⁻¹.1) -
  ad (α i * β i * (α i)⁻¹) (ξ (.inl i) * (α i)⁻¹.1) - ad (cm α β i) (ξ (.inr i) * (β i)⁻¹.1))
def vl (α β : Fin g → GL n A) (i : Fin g ⊕ Fin g) : Matrix n n A := (Sum.elim α β i).1
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n]
def ConvergesOnOpenPolydisc₄ (f : PS p σ) : Prop := ∀ r < (1 : ℝ), 0 < r → ∃ M, ∀ I : σ →₀ ℕ, ‖f I‖ ≤ M * r⁻¹ ^ I.degree
def HasTwoMinors (b : Prop) (ρ : X.Q →* Matrix n n (PS p σ)) (i : ℕ) : Prop := HasScalarCommutant₂ ρ ∧
  (∃ (D : Fin ((2 * X.g - 2) * Fintype.card n ^ 2 + 2) → X.Q → Matrix n n (PS p σ)) (w w' : _ → GeometricWordSpace X), (∀ j, De ρ (D j) ∧ (b → ∀ m k l I, ‖D j (X.z m) k l I‖ ≤ 1)) ∧
    (of fun k j => dF ρ (w k) (w' k) (D j)).det ≠ 0) ∧
  ∃ (v : Fin ((2 * X.g - 1) * Fintype.card n ^ 2 + 1) → X.I → Matrix n n (PS p σ)) (s : _ → X.I × n × n), (of fun k j => v j (s k).1 (s k).2.1 (s k).2.2).det ≠ 0 ∧
    ∀ j, (∃ k l, ∀ m, v j m = single k l 1 * ρ (X.z m) - ρ (X.z m) * single k l 1) ∨ (∃ k, v j = Pi.single k (ρ (X.z k))) ∨ ∃ w, HasLeadingTerm₃ w i 0 ∧ v j = cw (ev w) ρ ∘ X.z
end
def ForAllSurfaceMatrixTuples (T : ∀ (A n : Type) [CommRing A] [Fintype n] [DecidableEq n] (g : ℕ), (Fin g → GL n A) → (Fin g → GL n A) → Prop) : Prop :=
  ∀ (A n : Type) [CommRing A] [Fintype n] [DecidableEq n] g α β, T A n g α β
def LinearisedRelationProperties : Prop := ForAllSurfaceMatrixTuples fun A n _ _ _ g α β => IsLinearMap A (RelationDerivative α β) ∧ (∀ ξ, (RelationDerivative α β ξ).trace = 0) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B) α' β', (∀ i, vl α' β' i = (vl α β i).map f) → ∀ ξ, RelationDerivative α' β' (fun i => (ξ i).map f) = (RelationDerivative α β ξ).map f) ∧
  (∀ (K : Ideal A) (α' β' : Fin g → GL n A), (∀ i k l, (vl α' β' i - vl α β i) k l ∈ K) → ∀ k l, ((rel α' β').1 - (1 + RelationDerivative α β (vl α' β' - vl α β)) * (rel α β).1) k l ∈ K ^ 2) ∧
  (∀ (K : Ideal A) ξ, (∀ i k l, (vl α β i - 1) k l ∈ K) → ∀ k l, (RelationDerivative α β ξ - (mu (vl α β - 1) ξ + mu ξ (vl α β - 1))) k l ∈ K ^ 2 ∧
    ((rel α β).1 - 1 - mu (vl α β - 1) (vl α β - 1)) k l ∈ K ^ 3) ∧
  (rel α β = 1 → (∀ ξ, RelationDerivative α β ξ = 0 ↔ ∀ α' β' : Fin g → GL n (DualNumber A), (∀ i, (Sum.elim α' β' i).1 = du (vl α β) ξ i) → rel α' β' = 1) ∧
    (IsField A → (∀ Z, (∀ i, Z * vl α β i = vl α β i * Z) → ∃ s, Z = scalar n s) → ∀ W : Matrix n n A, W.trace = 0 → ∃ ξ, RelationDerivative α β ξ = W))
def IsGeneratorCorrectionData {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] {g : ℕ} (α β : Fin g → GL n A) (K : Ideal A) (J : A) (o : n) (ξ : n × n → Fin g ⊕ Fin g → Matrix n n A) : Prop :=
  J ∈ nonZeroDivisors A ∧ ∀ x ≠ (o, o), ∃ S, RelationDerivative α β (ξ x) = J • S ∧ ∀ y ≠ (o, o), (S - single x.1 x.2 (1 : A)) y.1 y.2 ∈ K
def RelationHenselLemma : Prop := (ForAllSurfaceMatrixTuples fun A n _ _ _ _ α β => ∀ K J o ξ α' β' (W : n × n → A), IsGeneratorCorrectionData α β K J o ξ → K ≤ Ideal.jacobson ⊥ → rel α β = 1 → rel α' β' = 1 → W (o, o) = 0 → (∀ x, W x ∈ K) →
    vl α' β' = vl α β + J • ∑ x, W x • ξ x → W = 0) ∧
  ∀ (O σ n : Type) [CommRing O] [Finite σ] [Fintype n] [DecidableEq n] (g : ℕ) (α β : Fin g → GL n (MvPowerSeries σ O)) J o ξ (c : Matrix n n (MvPowerSeries σ O)),
    IsGeneratorCorrectionData α β (RingHom.ker MvPowerSeries.constantCoeff) J o ξ → (rel α β).1 = 1 + J ^ 2 • c → (∀ k l, c k l 0 = 0) →
    ∃ (W : n × n → MvPowerSeries σ O) (α' β' : _), W (o, o) = 0 ∧ (∀ x, W x 0 = 0) ∧ rel α' β' = 1 ∧ vl α' β' = vl α β + J • ∑ x, W x • ξ x
def PowerSeriesEvaluationSubalgebra : Prop := (∀ (p : ℕ) [Fact p.Prime] (σ : Type) [Finite σ], ∃ (A : Subalgebra ℂ_[p] (PS p σ)) (e : (σ → ℂ_[p]) → A →ₐ[ℂ_[p]] ℂ_[p]), (∀ f, f ∈ A ↔ ConvergesOnOpenPolydisc₄ f) ∧
    ∀ t : σ → ℂ_[p], (∀ i, ‖t i‖ < 1) → (∀ f : A, HasSum (fun I : σ →₀ ℕ => f.1 I * I.prod fun i m => t i ^ m) (e t f) ∧
      (∀ η > 0, ∃ ε > 0, ∀ s : σ → ℂ_[p], (∀ i, ‖s i - t i‖ ≤ ε) → ‖e s f - e t f‖ ≤ η) ∧ (f ≠ 0 → ∀ ε > 0, ∃ s : σ → ℂ_[p], (∀ i, ‖s i - t i‖ ≤ ε ∧ ‖s i‖ < 1) ∧ e s f ≠ 0)) ∧
      ∃ φ : MvPowerSeries σ 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p], ∀ f, HasSum (fun I : σ →₀ ℕ => (f I : ℂ_[p]) * I.prod fun i m => t i ^ m) (φ f) ∧ ‖(φ f : ℂ_[p]) - f 0‖ < 1) ∧
  ForAllIntegralFamilies fun p _ _ σ _ _ _ ρ => ∀ t : σ → ℂ_[p], (∀ i, ‖t i‖ < 1) → ∃ ρ', IsSpecializationAt ρ t ρ' ∧ IsIntegralResiduallyTrivial ρ'
def CupProductAlgebra : Prop := ∀ (A n : Type) [CommRing A] [Fintype n] [DecidableEq n] (g : ℕ), (∀ x y : Fin g ⊕ Fin g → Matrix n n A, cup 1 x y = (mu x y).trace) ∧
  (∀ r x y : Fin g ⊕ Fin g → Matrix n n A, (∀ i, IsUnit (r i)) → IsLinearMap A (cup r x) ∧ IsLinearMap A (cup r · y) ∧
    (∀ (B : Type) [CommRing B] (f : A →+* B), cup (fun i => (r i).map f) (fun i => (x i).map f) (fun i => (y i).map f) = f (cup r x y)) ∧
    (∀ P : GL n A, cup (ad P ∘ r) (ad P ∘ x) (ad P ∘ y) = cup r x y) ∧ (∀ i D, IsUnit (du r D i)) ∧
    (IsLinearMap A fun t : Fin 3 → Fin g ⊕ Fin g → Matrix n n A => (cup (du r (t 0)) (du x (t 1)) (du y (t 2))).snd) ∧
    (∀ x' y', (cup (du r 0) (du x x') (du y y')).snd = cup r x' y + cup r x y') ∧
    ∀ Z, (cup (du r fun i => Z * r i - r i * Z) (du x fun i => Z * x i - x i * Z) (du y fun i => Z * y i - y i * Z)).snd = 0) ∧
  ∀ (G : Type) [Group G] (a b : Fin g → G) (r : G →* Matrix n n A) (D D' : G → Matrix n n A), rel a b = 1 → (∀ x y, D (x * y) = D x * r y + r x * D y) →
    (∀ x y, D' (x * y) = D' x * r y + r x * D' y) → IsTrivialActionTwoCocycle (fun x y => (D x * D' y * r (x * y)⁻¹).trace) ∧
    cup (r ∘ Sum.elim a b) (D ∘ Sum.elim a b) (D' ∘ Sum.elim a b) = cv (fun x y => (D x * D' y * r (x * y)⁻¹).trace) a b
def SecondCohomologyAction : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ c : X.Q → X.Q → ℂ_[p], Continuous c.uncurry → IsTrivialActionTwoCocycle c → ∀ e, cv c (X.κ e ∘ X.a) (X.κ e ∘ X.b) = zC p (X.χ e) * cv c X.a X.b
def GoodnessMinorCriterion : Prop := ForAllIntegralFamilies fun _ _ _ _ _ _ _ ρ => ∀ i, (Gd ρ i → HasTwoMinors True ρ i) ∧ (HasTwoMinors False ρ i → Gd ρ i)
def OperatorOnTwoVariableFunctions : Prop := ForAllFrattiniTrivialActions fun _ _ X => ∀ w ν T (O : Subgroup X.Q) c (κ : Type) [Fintype κ] (u v : κ → X.F), IsNaturalTensorDerivation X.χ w ν → IsInducedOperator ν T → IsOpen (O : Set X.Q) → (∀ k, IsKilledByAugmentationPower O c (u k) ∧ IsKilledByAugmentationPower O c (v k)) →
  (∀ f, IsKilledByAugmentationPower O c f → (∀ x y, f (x * y) = ∑ k, u k x * v k y) → ∀ x y, T f (x * y) = ∑ k, (T (u k) x * v k y + u k x * T (v k) y)) ∧
  (w = 0 → IsTrivialActionTwoCocycle (fun x y => ∑ k, u k x * v k y) → cv (fun x y => ∑ k, (T (u k) x * v k y + u k x * T (v k) y)) X.a X.b = 0)
def LevelCommutatorInner : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ ν T (O : Subgroup X.Q) c (w : GeometricWordSpace X), IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometricPart ν → IsInducedOperator ν T → IsOpen (O : Set X.Q) →
  ∃ x : X.Q →₀ ℂ_[p], ∀ f, IsKilledByAugmentationPower O c f → ∀ y, ev w (T f) y - T (ev w f) y = x.sum fun q r => r * (f (q * y) - f (y * q))
def StableLevelsAndProductFunctions : Prop := ForAllFrattiniTrivialActions fun _ _ X => ∀ O : Subgroup X.Q, IsOpen (O : Set X.Q) → ∃ N ≤ O, IsOpen (N : Set X.Q) ∧ N.Normal ∧ (∀ e, ∀ q ∈ N, X.κ e q ∈ N) ∧ (O = ⊤ → N = ⊤) ∧
  ∀ c f, IsKilledByAugmentationPower N c f → (∀ q, (IsKilledByAugmentationPower N c fun y => f (q * y)) ∧ IsKilledByAugmentationPower N c fun y => f (y * q)) ∧ (IsKilledByAugmentationPower N c fun y => f y⁻¹) ∧
    ∃ (d : ℕ) (u v : Fin d → X.F), (∀ k, IsKilledByAugmentationPower N c (u k) ∧ IsKilledByAugmentationPower N c (v k)) ∧ ∀ x y, f (x * y) = ∑ k, u k x * v k y
end ProPGrothendieck.SurfaceGroupOuterActions.B
