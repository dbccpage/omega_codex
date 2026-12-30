import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Statement
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences PowerSeries Filter Topology
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord formOrder₂ deg Dv IsRiemannGenus LL WW gen)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
noncomputable section

section Good
variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [IsAlgClosed k] [CharZero k]
  {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ} (R : GoodReductionData₂ X Y)
def ValueGroupAndPlaceReductionOnto : Prop := (∀ f : X.F, f ≠ 0 → ∃ (c : k) (o : R.O), c ≠ 0 ∧ R.r o ≠ 0 ∧ f = algebraMap k X.F c * (o : X.F)) ∧
  (∀ o : R.O, R.r o = 0 ↔ ∃ c : k, ‖c‖ < 1 ∧ R.AbsLeConstant c (o : X.F)) ∧ Function.Surjective R.red
def DimensionStatement : Prop := (∀ W : Submodule k X.F, FiniteDimensional k W → ∃ b : Fin (Module.finrank k W) → R.O,
    LinearIndependent κ (fun i : Fin (Module.finrank k W) => R.r (b i)) ∧
    Submodule.span k (Set.range fun i : Fin (Module.finrank k W) => (b i : X.F)) = W) ∧
  ∀ (ι : Type) [Fintype ι] (b : ι → R.O), LinearIndependent κ (fun i : ι => R.r (b i)) →
    ∀ (x : ι → k) (c : k), R.AbsLeConstant c (∑ i : ι, x i • (b i : X.F)) ↔ ∀ i : ι, ‖x i‖ ≤ ‖c‖
def LiftingStatement : Prop := ∀ D : Dv k X.F,
  (∀ o : R.O, (o : X.F) ∈ LL D → R.r o ∈ LL (Finsupp.mapDomain R.red D)) ∧ deg (Finsupp.mapDomain R.red D) = deg D ∧
  (FunctionFieldAdelesRiemannRoch.dm κ (LL (Finsupp.mapDomain R.red D)) ≤ FunctionFieldAdelesRiemannRoch.dm k (LL D) ∨ 2 * (gen k X.F : ℤ) - 1 ≤ deg D →
    ∀ y ∈ LL (Finsupp.mapDomain R.red D), ∃ o : R.O, (o : X.F) ∈ LL D ∧ R.r o = y)
def ResidueDiscCoordinate : Prop := (∀ P : Place κ Y.F, ∃ u : X.F, R.IsDiscCoordinate P u) ∧
  ∀ (k₀ : Type) [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Algebra k₀ k] (X₀ : Cv k₀) (ι : X₀.F →+* X.F),
    IsConstExt k₀ k ι → DenseRange (algebraMap k₀ k) → ∀ P : Place κ Y.F, ∃ u : X₀.F, R.IsDiscCoordinate P (ι u)
def ReductionEquivariant : Prop := ∀ (τ : k ≃+* k) (σ : RingAut X.F), R.Iso τ σ →
  (∃ (s : RingAut Y.F) (t : κ ≃+* κ), R.Bar σ s ∧ Semi (X := Y) (Y := Y) t s) ∧
  (∀ s : RingAut Y.F, R.Bar σ s → ∀ Q Q' : Place k X.F, Tr σ Q Q' → Tr s (R.red Q) (R.red Q')) ∧
  (∀ (c : k) (f : X.F), R.AbsLeConstant (τ c) (σ f) ↔ R.AbsLeConstant c f) ∧
  ∀ (ρ : J X →+ J Y) (ψ : J X →+ J X), IsReductionOfDivisorClasses R.red ρ → IsPull (X := X) (Z := X) (σ : X.F ≃+* X.F).toRingHom ψ →
    (R.Bar σ 1 → ∀ x : J X, ρ (ψ x) = ρ x) ∧ ∀ (s : RingAut Y.F) (ψ' : J Y →+ J Y), R.Bar σ s →
      IsPull (X := Y) (Z := Y) (s : Y.F ≃+* Y.F).toRingHom ψ' → ∀ x : J X, ρ (ψ x) = ψ' (ρ x)
def DiscStatement : Prop := ∀ (P : Place κ Y.F) (u : X.F), R.IsDiscCoordinate P u →
  (∀ a : k, ‖a‖ < 1 → R.IsDiscCoordinate P (u - algebraMap k X.F a) ∧ ∃! Q : Place k X.F, R.red Q = P ∧ Val Q u a) ∧
  (∀ Q : Place k X.F, R.red Q = P → ∃ a : k, ‖a‖ < 1 ∧ Val Q u a ∧ IsUnif Q (u - algebraMap k X.F a)) ∧
  (∀ D : Dv k X.F, ∃ h : R.O, R.r h ≠ 0 ∧ ∀ Q : Place k X.F, R.red Q = P → ord Q (h : X.F) = D Q) ∧
  ∀ (h : X.F) (Q Z : Place k X.F) (a z b c : k), h ≠ 0 → (∀ S : Place k X.F, R.red S = P → ord S h = 0) →
    R.red Q = P → R.red Z = P → Val Q u a → Val Z u z → Val Q h b → Val Z h c → c ≠ 0 ∧ ‖b / c - 1‖ ≤ ‖a - z‖
def ResidueDiscExpansions : Prop := ∀ (P : Place κ Y.F) (u f : X.F) (Q₀ : Place k X.F) (A : k⟦X⟧), R.IsDiscCoordinate P u → R.red Q₀ = P →
  Val Q₀ u 0 → R.Reg P f → Tay Q₀ u f A →
  (∀ c : k, R.AbsLeConstant c f ↔ ∀ i : ℕ, ‖coeff i A‖ ≤ ‖c‖) ∧
  (∀ (Q : Place k X.F) (a b : k), R.red Q = P → Val Q u a → Val Q f b → HasSum (fun i : ℕ => coeff i A * a ^ i) b) ∧
  R.Reg P (dx k X.F f / dx k X.F u) ∧ Tay Q₀ u (dx k X.F f / dx k X.F u) (d⁄dX A) ∧
  (f ≠ 0 → (∀ S : Place k X.F, R.red S = P → ord S f = 0) → ∀ i : ℕ, ‖coeff i A‖ ≤ ‖coeff 0 A‖) ∧
  ∀ (hf : f ∈ R.O) (hu : u ∈ R.O) (B : κ⟦X⟧),
    (∀ i : ℕ, ∃ h : algebraMap k X.F (coeff i A) ∈ R.O, R.r ⟨_, h⟩ = algebraMap κ Y.F (coeff i B)) →
    Tay P (R.r ⟨u, hu⟩) (R.r ⟨f, hf⟩) B
def FormNormRegularApproximation : Prop := (∀ (P : Place κ Y.F) (u : X.F), R.IsDiscCoordinate P u → dx k X.F u ≠ 0 ∧
    (∀ (c : k) (g : X.F), R.AbsLeConstant c (g / dx k X.F u) → R.FLe c g) ∧
    ∀ (Q : Place k X.F) (g : X.F), R.red Q = P → formOrder₂ Q g = ord Q (g / dx k X.F u)) ∧
  (∀ (c : k) (f : X.F), R.AbsLeConstant c f → R.FLe c (dx k X.F f)) ∧ (∀ f : X.F, R.FLe 1 (dx k X.F f / f)) ∧
  (∀ g : X.F, ∃ c : k, R.FLe c g) ∧ (∀ g : X.F, (∀ c : k, c ≠ 0 → R.FLe c g) → g = 0) ∧
  (∀ (τ : k ≃+* k) (σ : RingAut X.F) (c : k) (g : X.F), R.Iso τ σ → R.FLe c g → R.FLe (τ c) (fm σ g)) ∧
  ∀ (β : X.F) (c : k), (∀ P : Place κ Y.F, ∃ γ : X.F, (∀ Q : Place k X.F, R.red Q = P → 0 ≤ formOrder₂ Q γ) ∧
    R.FLe c (β - γ)) → ∃ ω ∈ WW (0 : Dv k X.F), R.FLe c (β - ω)
def DifferentialFormReduction : Prop := (∀ g : X.F, R.FLe 1 g → ∃! η : Ω[Y.F⁄κ], R.IsFormReduction g η) ∧
  (∀ (g g' : X.F) (η η' : Ω[Y.F⁄κ]) (o : R.O), R.IsFormReduction g η → R.IsFormReduction g' η' → R.FLe 1 g ∧ R.IsFormReduction (g + g') (η + η') ∧
    R.IsFormReduction ((o : X.F) * g) (R.r o • η) ∧ (η = 0 ↔ ∃ c : k, ‖c‖ < 1 ∧ R.FLe c g) ∧
    (g ∈ WW (0 : Dv k X.F) → IsEverywhereRegularForm κ η)) ∧
  (∀ o : R.O, R.IsFormReduction (dx k X.F (o : X.F)) (KaehlerDifferential.D κ Y.F (R.r o))) ∧
  (∀ η : Ω[Y.F⁄κ], IsEverywhereRegularForm κ η → ∃ g ∈ WW (0 : Dv k X.F), R.IsFormReduction g η) ∧
  ∀ (σ : RingAut X.F) (s : RingAut Y.F) (T : Ω[Y.F⁄κ] →+ Ω[Y.F⁄κ]), R.Iso (RingEquiv.refl k) σ → R.Bar σ s →
    IsActionOnKaehlerDifferentials κ s T → ∀ (g : X.F) (η : Ω[Y.F⁄κ]), R.IsFormReduction g η → R.IsFormReduction (fm σ g) (T η)

variable (q : ℕ) [Fact q.Prime] [CompleteSpace k] [NormedAlgebra ℚ_[q] k]
def TateModuleLogDerivMap : Prop := (∃ al : RationalTateModule q (J X) →+ X.F, R.IsTateModuleDlogMap q al) ∧
  (∀ (φ : RationalTateModule q (J X)) (ω ω' : X.F), φ ∈ IntegralTateLattice q (J X) → R.IsDlogOfTateClass q φ ω → R.IsDlogOfTateClass q φ ω' → ω = ω') ∧
  ∀ al : RationalTateModule q (J X) →+ X.F, R.IsTateModuleDlogMap q al →
    (∀ φ : RationalTateModule q (J X), al φ ∈ WW (0 : Dv k X.F) ∧ (φ ∈ IntegralTateLattice q (J X) → R.FLe 1 (al φ))) ∧
    (∀ (τ : k ≃+* k) (σ : RingAut X.F) (ψ : J X →+ J X), R.Iso τ σ →
      IsPull (X := X) (Z := X) (σ : X.F ≃+* X.F).toRingHom ψ → ∀ φ : RationalTateModule q (J X), al (RationalTateModuleMap q ψ φ) = fm σ (al φ)) ∧
    ∀ φ ∈ IntegralTateLattice q (J X), ∀ (m : ℕ) (P : Place κ Y.F), ∃ (E : Dv k X.F) (f : R.O),
      Rep (φ.at ((q : ℚ_[q]) ^ m)⁻¹) E ∧ IsDiv X (f : X.F) (-(q ^ m • E)) ∧ R.r f ≠ 0 ∧
      (∀ Q : Place k X.F, R.red Q = P → ord Q (f : X.F) = 0) ∧
      ∀ (u : X.F) (Q₀ : Place k X.F), R.IsDiscCoordinate P u → R.red Q₀ = P → Val Q₀ u 0 → ∃ A B : k⟦X⟧,
        Tay Q₀ u (f : X.F) A ∧ Tay Q₀ u (al φ / dx k X.F u) B ∧ ‖coeff 0 A‖ = 1 ∧
        ∀ i : ℕ, ‖coeff i A‖ ≤ 1 ∧ ‖coeff i B‖ ≤ 1 ∧ ‖coeff i (d⁄dX A - A * B)‖ ≤ ‖(q : k)‖ ^ m
def SimpleZeroIntegralHessian : Prop := ∀ (ι : Type) [Fintype ι] (w : ι → X.F) (x₀ : ι → k) (P : Place κ Y.F) (u : X.F)
    (Q₀ : Place k X.F), (∀ i : ι, w i ∈ WW (0 : Dv k X.F)) → R.IsDiscCoordinate P u → R.red Q₀ = P → Val Q₀ u 0 →
  formOrder₂ Q₀ (∑ i : ι, x₀ i • w i) = 1 →
  ∃ (z la : (ι → k) → k) (Z : (ι → k) → Place k X.F), z x₀ = 0 ∧ Z x₀ = Q₀ ∧ ∀ᶠ x : ι → k in 𝓝 x₀,
    AnalyticAt k z x ∧ AnalyticAt k la x ∧ ‖z x‖ ≤ ‖(q : k)‖ ^ 2 ∧ R.red (Z x) = P ∧ Val (Z x) u (z x) ∧
    formOrder₂ (Z x) (∑ i : ι, x i • w i) = 1 ∧
    (∀ B : k⟦X⟧, Tay Q₀ u ((∑ i : ι, x i • w i) / dx k X.F u) B → la x = ig B (z x)) ∧
    (∃ (d : k) (e : (ι → k) →ₗ[k] k), d ≠ 0 ∧
      Val (Z x) (dx k X.F ((∑ i : ι, x i • w i) / dx k X.F u) / dx k X.F u) d ∧ ∀ v v' : ι → k,
        Val (Z x) ((∑ i : ι, v i • w i) / dx k X.F u) (e v) ∧ fderiv k z x v = -(e v / d) ∧
        fderiv k (fderiv k la) x v v' = -(e v * e v' / d) ∧
        placeResidue (Z x) ((∑ i : ι, v i • w i) * (∑ i : ι, v' i • w i) / ∑ i : ι, x i • w i) = e v * e v' / d) ∧
    ∀ (τ : k ≃+* k) (σ : RingAut X.F), R.Iso τ σ → σ u = u → Tr σ Q₀ Q₀ →
      fm σ (∑ i : ι, x i • w i) = ∑ i : ι, x i • w i → Tr σ (Z x) (Z x) ∧ τ (z x) = z x ∧ τ (la x) = la x
def KummerCharacterExpIntegral : Prop := ∀ (al : RationalTateModule q (J X) →+ X.F) (φ : RationalTateModule q (J X)) (m : ℕ) (P : Place κ Y.F) (u : X.F)
    (Q₀ Q : Place k X.F) (a γ : k) (B : k⟦X⟧) (τ : k ≃+* k) (σ : RingAut X.F) (ψ : J X →+ J X),
  R.IsTateModuleDlogMap q al → φ ∈ IntegralTateLattice q (J X) → R.IsDiscCoordinate P u → R.red Q₀ = P → Val Q₀ u 0 → R.red Q = P → Val Q u a →
  ‖a‖ ≤ ‖(q : k)‖ ^ 2 → Tay Q₀ u (al φ / dx k X.F u) B → γ ^ q ^ m = NormedSpace.exp (ig B a) →
  R.Iso τ σ → σ u = u → Tr σ Q₀ Q₀ → Tr σ Q Q → fm σ (al φ) = al φ →
  IsPull (X := X) (Z := X) (σ : X.F ≃+* X.F).toRingHom ψ →
  ψ (φ.at ((q : ℚ_[q]) ^ m)⁻¹) = φ.at ((q : ℚ_[q]) ^ m)⁻¹ →
  ‖ig B a‖ ≤ ‖(q : k)‖ ^ 2 ∧ τ (ig B a) = ig B a ∧ γ ≠ 0 ∧
    Kap (q ^ m) τ σ (φ.at ((q : ℚ_[q]) ^ m)⁻¹) Q Q₀ (τ γ / γ)
def LogDerivValuesNearSimpleZero : Prop := q ≠ 2 → ∀ δ : ℝ, 0 < δ → ∃ (m₀ : ℕ) (ε : ℝ), ε < 1 ∧ ∀ (m : ℕ) (P : Place κ Y.F)
    (u ω f : X.F) (Z : Place k X.F) (z c b₀ ζ ρ : k), m₀ ≤ m → R.IsDiscCoordinate P u → R.red Z = P → Val Z u z →
  ω ∈ WW (0 : Dv k X.F) → R.FLe 1 ω → Val Z (ω / dx k X.F u) 0 →
  Val Z (dx k X.F (ω / dx k X.F u) / dx k X.F u) c → δ ≤ ‖c‖ → f ≠ 0 →
  (∀ S : Place k X.F, R.red S = P → ord S f = 0) → R.FLe ((q : k) ^ m) (dx k X.F f / f - ω) → Val Z f b₀ →
  IsPrimitiveRoot ζ q → ρ ^ 2 * c = 2 * ((q : k) ^ (m - 1) * (ζ - 1) ^ q) → ρ ≠ 0 ∧ ‖ρ‖ < ‖ζ - 1‖ ∧ b₀ ≠ 0 ∧
  ∀ (Q : Place k X.F) (a b : k), R.red Q = P → Val Q u a → Val Q f b → ‖a - z‖ ≤ ‖ρ‖ →
    ‖b / b₀ - 1 - (q : k) ^ (m - 1) * (ζ - 1) ^ q * ((a - z) / ρ) ^ 2‖ ≤ ε * ‖(q : k) ^ (m - 1) * (ζ - 1) ^ q‖
end Good

section Ord
variable (q : ℕ) [Fact q.Prime] {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [IsAlgClosed k]
  [CharZero k] [CompleteSpace k] [NormedAlgebra ℚ_[q] k] {X : Cv k} {Y : Cv (Fb q)} (R : GoodReductionData₂ X Y)
def LogDerivMapKillsReductionKernel : Prop := ∀ (ι : Type) [Fintype ι] (U : R.New q ι) (al : RationalTateModule q (J X) →+ X.F) (ρ : J X →+ J Y),
  R.IsTateModuleDlogMap q al → IsReductionOfDivisorClasses R.red ρ → ∀ φ ∈ U.W, al φ ∈ U.GoodReductionNewForms ∧ (RationalTateModuleMap q ρ φ = 0 → al φ = 0)
def NewTateModuleDecomposition : Prop := ∀ (ι : Type) [Fintype ι] (U : R.New q ι) (al : RationalTateModule q (J X) →+ X.F) (ρ : J X →+ J Y),
  R.IsTateModuleDlogMap q al → IsReductionOfDivisorClasses R.red ρ → (∀ y ∈ Tor Y q, ∃ x ∈ Tor X q, ρ x = y) → (∀ x : J X, ∃ y : J X, q • y = x) →
  ∃ (n : ℕ) (e : Fin n → RationalTateModule q (J X)), (∀ i : Fin n, e i ∈ U.W ∧ e i ∈ IntegralTateLattice q (J X)) ∧
    LinearIndependent k (fun i : Fin n => al (e i)) ∧
    (Submodule.span k (Set.range fun i : Fin n => al (e i)) : Set X.F) = U.GoodReductionNewForms ∧
    (∀ (x : Fin n → k) (c : k), R.FLe c (∑ i : Fin n, x i • al (e i)) ↔ ∀ i : Fin n, ‖x i‖ ≤ ‖c‖) ∧
    (∀ φ ∈ U.W, φ ∈ IntegralTateLattice q (J X) → ∃ a : Fin n → ℤ_[q], RationalTateModuleMap q ρ (φ - ∑ i : Fin n, (a i : ℚ_[q]) • e i) = 0) ∧
    (∀ φ ∈ U.W, al φ = 0 ↔ RationalTateModuleMap q ρ φ = 0) ∧
    (FiniteDimensional ℚ_[q] U.W →
      Module.finrank ℚ_[q] U.W = n + Module.finrank ℚ_[q] ↥(U.W ⊓ LinearMap.ker (RationalTateModuleMap q ρ)))
end Ord

def AxDescentStatement (q : ℕ) [Fact q.Prime] : Prop := ∀ (D : Type) [Group D] [MulSemiringAction D ℂ_[q]] (G : Subgroup D)
    (L : Subfield ℂ_[q]), IsClosed (L : Set ℂ_[q]) → (∀ g ∈ G, (∀ x : ℂ_[q], ‖g • x‖ = ‖x‖) ∧ ∀ x ∈ L, g • x = x) →
  (∀ x : ℂ_[q], IsAlgebraic L x → (∀ g ∈ G, g • x = x) → x ∈ L) → ∀ x : ℂ_[q], (∀ g ∈ G, g • x = x) → x ∈ L

end
end AbsoluteGrothendieck.GoodReductionLogForms
