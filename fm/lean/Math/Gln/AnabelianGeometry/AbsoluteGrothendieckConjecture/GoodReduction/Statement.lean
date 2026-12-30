import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Defs
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences PowerSeries Filter Topology
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord formOrder₂ deg Dv IsRiemannGenus LL WW gen)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
noncomputable section

section Any
variable {k : Type} [Field k] [IsAlgClosed k] (X : Cv k)
def PicardGroupStatement : Prop := (∀ x : J X, ∃ E : Dv k X.F, Rep x E) ∧
  (∀ (x y : J X) (E E' : Dv k X.F), Rep x E → Rep y E' →
    Rep (x + y) (E + E') ∧ Rep (-x) (-E) ∧ (x = y ↔ ∃ f : X.F, IsDiv X f (E - E'))) ∧
  (∀ (x : J X) (E D : Dv k X.F) (f : X.F), Rep x E → IsDiv X f D → Rep x (E + D)) ∧
  (∀ (x : J X) (E : Dv k X.F) (n : ℤ), Rep x E → Rep (n • x) (n • E)) ∧
  (∀ (x : J X) (E : Dv k X.F) (n : ℕ), Rep x E → (n • x = 0 ↔ ∃ f : X.F, IsDiv X f (-(n • E)))) ∧
  (∀ f : X.F, f ≠ 0 → ∃ D : Dv k X.F, IsDiv X f D ∧ Rep (0 : J X) D) ∧
  ∀ (x : J X) (S : Finset (Place k X.F)), ∃ E : Dv k X.F, Rep x E ∧ ∀ Q ∈ S, E Q = 0
def PlaceTaylorExpansions : Prop := ∀ (Q : Place k X.F) (u : X.F), IsUnif Q u →
  (∀ f ∈ Q.1, ∃! A : k⟦X⟧, Tay Q u f A) ∧
  (∀ (f g : X.F) (A B : k⟦X⟧) (c : k), Tay Q u f A → Tay Q u g B → f ∈ Q.1 ∧ Val Q f (coeff 0 A) ∧
    Tay Q u (f + g) (A + B) ∧ Tay Q u (f * g) (A * B) ∧ Tay Q u (c • f) (c • A) ∧ (A = B → f = g)) ∧
  Tay Q u u PowerSeries.X ∧ ∀ c : k, Tay Q u (algebraMap k X.F c) (PowerSeries.C c)
def SemilinearPreservesPlaceOrders : Prop := ∀ (τ : k ≃+* k) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ →
  ∃ π : Equiv.Perm (Place k X.F), (∀ Q Q' : Place k X.F, Tr σ Q Q' ↔ Q' = π Q) ∧
    (∀ (Q : Place k X.F) (f : X.F), ord (π Q) (σ f) = ord Q f ∧ (σ f ∈ (π Q).1 ↔ f ∈ Q.1) ∧
      (∀ c : k, Val (π Q) (σ f) (τ c) ↔ Val Q f c) ∧ (IsUnif (π Q) (σ f) ↔ IsUnif Q f) ∧
      ∀ (u : X.F) (A : k⟦X⟧), Tay Q u f A → Tay (π Q) (σ u) (σ f) (PowerSeries.map (τ : k →+* k) A)) ∧
    (∀ (f : X.F) (D : Dv k X.F), IsDiv X f D → IsDiv X (σ f) (Finsupp.mapDomain π D)) ∧
    ∀ ψ : J X →+ J X, IsPull (X := X) (Z := X) (σ : X.F ≃+* X.F).toRingHom ψ →
      ∀ (x : J X) (E : Dv k X.F), Rep x E → Rep (ψ x) (Finsupp.mapDomain π E)
def KummerCocycleProperties : Prop := ∀ (n : ℕ) (τ : k ≃+* k) (σ : RingAut X.F) (ψ : J X →+ J X) (P Q S : Place k X.F),
  1 ≤ n → Semi (X := X) (Y := X) τ σ → IsPull (X := X) (Z := X) (σ : X.F ≃+* X.F).toRingHom ψ →
  (∀ ξ : k, ξ ^ n = 1 → τ ξ = ξ) → Tr σ P P → Tr σ Q Q → Tr σ S S →
  (∀ x : J X, n • x = 0 → ψ x = x → ∃! ζ : k, Kap n τ σ x P Q ζ) ∧
  ∀ (x y : J X) (ζ ξ : k), Kap n τ σ x P Q ζ → ζ ^ n = 1 ∧ n • x = 0 ∧ ψ x = x ∧ Kap n τ σ x Q P ζ⁻¹ ∧
    (Kap n τ σ y P Q ξ → Kap n τ σ (x + y) P Q (ζ * ξ)) ∧ (Kap n τ σ x Q S ξ → Kap n τ σ x P S (ζ * ξ))
end Any

section Zero
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (X : Cv k)
def SemilinearPreservesResidues : Prop := ∀ (τ : k ≃+* k) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ →
  dx k X.F (σ (algebraMap (RatFunc k) X.F RatFunc.X)) ≠ 0 ∧ (∀ f : X.F, dx k X.F (σ f) = fm σ (dx k X.F f)) ∧
  ∀ (Q Q' : Place k X.F) (g : X.F), Tr σ Q Q' → formOrder₂ Q' (fm σ g) = formOrder₂ Q g ∧ placeResidue Q' (fm σ g) = τ (placeResidue Q g)
def ExtensionStatement : Prop := ∀ (k₀ : Type) [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Algebra k₀ k] (X₀ : Cv k₀)
    (ι : X₀.F →+* X.F), IsConstExt k₀ k ι → (∀ f : X₀.F, dx k X.F (ι f) = ι (dx k₀ X₀.F f)) ∧
  ∀ (τ₀ : k₀ ≃+* k₀) (σ₀ : RingAut X₀.F) (τ : k ≃+* k), Semi (X := X₀) (Y := X₀) τ₀ σ₀ →
    (∀ c : k₀, τ (algebraMap k₀ k c) = algebraMap k₀ k (τ₀ c)) →
    ∃! σ : RingAut X.F, Semi (X := X) (Y := X) τ σ ∧ ∀ f : X₀.F, σ (ι f) = ι (σ₀ f)
end Zero

section CharP
variable (q : ℕ) [Fact q.Prime]
def LangStatement : Prop := ∀ (V : Type) [AddCommGroup V] [Module (Fb q) V] [FiniteDimensional (Fb q) V] (C : V →+ V),
  (∀ (c : Fb q) (v : V), C (c ^ q • v) = c • C v) → Function.Injective C →
  ∃ b : Module.Basis (Fin (Module.finrank (Fb q) V)) (Fb q) V, (∀ i : Fin (Module.finrank (Fb q) V), C (b i) = b i) ∧
    ∀ v : V, C v = v → ∃ a : Fin (Module.finrank (Fb q) V) → ℤ, v = ∑ i : Fin (Module.finrank (Fb q) V), a i • b i
variable {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ q] (Y : Cv κ)
def KaehlerFormsPositiveChar : Prop := (∀ (V : Place κ Y.F) (t : Y.F), IsUnif V t → KaehlerDifferential.D κ Y.F t ≠ 0 ∧
    (∀ η : Ω[Y.F⁄κ], ∃ h : Y.F, η = h • KaehlerDifferential.D κ Y.F t) ∧
    ∀ f h : Y.F, KaehlerDifferential.D κ Y.F f = h • KaehlerDifferential.D κ Y.F t → (f ∈ V.1 → h ∈ V.1) ∧
      (IsUnif V f → h ≠ 0 ∧ ord V h = 0) ∧ (f ≠ 0 → (h / f ∈ V.1 ↔ (q : ℤ) ∣ ord V f)) ∧
      ∀ A : κ⟦X⟧, Tay V t f A → Tay V t h (d⁄dX A)) ∧
  (∀ f : Y.F, KaehlerDifferential.D κ Y.F f = 0 ↔ ∃ g : Y.F, f = g ^ q) ∧
  (∃ M : Submodule κ Ω[Y.F⁄κ], (M : Set Ω[Y.F⁄κ]) = {η | IsEverywhereRegularForm κ η} ∧ FiniteDimensional κ M) ∧
  ∀ σ : RingAut Y.F, Semi (X := Y) (Y := Y) id σ → ∃ T : Ω[Y.F⁄κ] →+ Ω[Y.F⁄κ], IsActionOnKaehlerDifferentials κ σ T ∧
    ∀ η : Ω[Y.F⁄κ], IsEverywhereRegularForm κ η → IsEverywhereRegularForm κ (T η)
def CartanOrCartierStatement : Prop := (∃ C : Ω[Y.F⁄κ] →+ Ω[Y.F⁄κ], IsCar q κ C) ∧ ∀ C : Ω[Y.F⁄κ] →+ Ω[Y.F⁄κ], IsCar q κ C →
  (∀ η : Ω[Y.F⁄κ], (C η = 0 → ∃ f : Y.F, η = KaehlerDifferential.D κ Y.F f) ∧ (IsEverywhereRegularForm κ η → IsEverywhereRegularForm κ (C η)) ∧
    (C η = η ↔ ∃ f : Y.F, f ≠ 0 ∧ η = f⁻¹ • KaehlerDifferential.D κ Y.F f)) ∧
  (∀ (σ : RingAut Y.F) (T : Ω[Y.F⁄κ] →+ Ω[Y.F⁄κ]), IsActionOnKaehlerDifferentials κ σ T → ∀ η : Ω[Y.F⁄κ], C (T η) = T (C η)) ∧
  ∀ (V : Place κ Y.F) (t h h' : Y.F) (A A' : κ⟦X⟧), IsUnif V t →
    C (h • KaehlerDifferential.D κ Y.F t) = h' • KaehlerDifferential.D κ Y.F t → Tay V t h A → Tay V t h' A' →
    ∀ n : ℕ, coeff n A' ^ q = coeff (q * n + (q - 1)) A
end CharP
def CartierStableLogFormBasisExists (q : ℕ) [Fact q.Prime] (Y : Cv (Fb q)) : Prop := ∀ (C : Ω[Y.F⁄Fb q] →+ Ω[Y.F⁄Fb q])
    (M : Submodule (Fb q) Ω[Y.F⁄Fb q]), IsCar q (Fb q) C → (∀ η ∈ M, IsEverywhereRegularForm (Fb q) η ∧ C η ∈ M) →
  (∀ f : Y.F, KaehlerDifferential.D (Fb q) Y.F f ∈ M → KaehlerDifferential.D (Fb q) Y.F f = 0) →
  ∃ (n : ℕ) (f : Fin n → Y.F), (∀ i : Fin n, f i ≠ 0 ∧ ∀ V : Place (Fb q) Y.F, (q : ℤ) ∣ ord V (f i)) ∧
    LinearIndependent (Fb q) (fun i : Fin n => (f i)⁻¹ • KaehlerDifferential.D (Fb q) Y.F (f i)) ∧
    Submodule.span (Fb q) (Set.range fun i : Fin n => (f i)⁻¹ • KaehlerDifferential.D (Fb q) Y.F (f i)) = M ∧
    ∀ η ∈ M, C η = η → ∃ a : Fin n → ℤ, η = ∑ i : Fin n, a i • (f i)⁻¹ • KaehlerDifferential.D (Fb q) Y.F (f i)

def StableHalfSubspaceIsotropic : Prop := ∀ (K W I : Type) [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : W →ₗ[K] W →ₗ[K] K) (W₀ : Submodule K W) (g : I → W →ₗ[K] W) (χ : I → K),
  (∀ u : W, (∀ w : W, B u w = 0) → u = 0) → Module.finrank K W = 2 * Module.finrank K W₀ →
  (∀ i : I, χ i ≠ 0) → (∀ (i : I) (u w : W), B (g i u) (g i w) = χ i * B u w) → (∀ (i : I) (u : W), g i u - u ∈ W₀) →
  (∃ i : I, χ i ≠ 1) → (∀ u : W, u ∈ W₀ ↔ ∀ w ∈ W₀, B u w = 0) ∧ ∀ (i : I), ∀ u ∈ W₀, g i u = χ i • u

section Ser
variable (q : ℕ) [Fact q.Prime] (k : Type) [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  [NormedAlgebra ℚ_[q] k]
def FirstAuxiliaryStatement : Prop := (∀ x y : k, ‖x‖ ≤ ‖(q : k)‖ ^ 2 → ‖y‖ ≤ ‖(q : k)‖ ^ 2 →
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y ∧ ‖NormedSpace.exp x - 1‖ = ‖x‖ ∧
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 / ‖(q : k)‖ ∧
    HasSum (fun j : ℕ => (-1) ^ j * (NormedSpace.exp x - 1) ^ (j + 1) / ((j : k) + 1)) x ∧
    ∀ τ : k ≃+* k, (∀ c : k, ‖τ c‖ = ‖c‖) → τ (NormedSpace.exp x) = NormedSpace.exp (τ x)) ∧
  (∀ (B : k⟦X⟧) (a : k), (∀ i : ℕ, ‖coeff i B‖ ≤ 1) → ‖a‖ < 1 →
    HasSum (fun j : ℕ => coeff j B * a ^ j) (ev B a) ∧
    HasSum (fun j : ℕ => coeff j B * a ^ (j + 1) / ((j : k) + 1)) (ig B a) ∧
    (‖a‖ ≤ ‖(q : k)‖ ^ 2 → ‖ig B a‖ ≤ ‖a‖)) ∧
  ∀ (A B : k⟦X⟧) (a : k), (∀ i : ℕ, ‖coeff i A‖ ≤ 1) → ‖coeff 0 A‖ = 1 → d⁄dX A = A * B → ‖a‖ ≤ ‖(q : k)‖ ^ 2 →
    (∀ i : ℕ, ‖coeff i B‖ ≤ 1) ∧ ev A a = coeff 0 A * NormedSpace.exp (ig B a)
def WildDiscStatement : Prop := q ≠ 2 → ∀ δ : ℝ, 0 < δ → ∃ (m₀ : ℕ) (ε : ℝ), ε < 1 ∧ ∀ (m : ℕ) (A B : k⟦X⟧) (ζ ρ : k), m₀ ≤ m →
  (∀ i : ℕ, ‖coeff i A‖ ≤ 1) → ‖coeff 0 A‖ = 1 → (∀ i : ℕ, ‖coeff i B‖ ≤ 1) → coeff 0 B = 0 → δ ≤ ‖coeff 1 B‖ →
  (∀ i : ℕ, ‖coeff i (d⁄dX A - A * B)‖ ≤ ‖(q : k)‖ ^ m) → IsPrimitiveRoot ζ q →
  ρ ^ 2 * coeff 1 B = 2 * ((q : k) ^ (m - 1) * (ζ - 1) ^ q) → ρ ≠ 0 ∧ ‖ρ‖ < ‖ζ - 1‖ ∧ ∀ s : k, ‖s‖ ≤ ‖ρ‖ →
    ‖ev A s / coeff 0 A - 1 - (q : k) ^ (m - 1) * (ζ - 1) ^ q * (s / ρ) ^ 2‖ ≤ ε * ‖(q : k) ^ (m - 1) * (ζ - 1) ^ q‖
def AnalyticStatement : Prop := ∀ (ι : Type) [Fintype ι] (A : ι → k⟦X⟧) (M : ℝ) (x₀ : ι → k),
  (∀ (i : ι) (j : ℕ), ‖coeff j (A i)‖ ≤ M) → coeff 0 (∑ i : ι, x₀ i • A i) = 0 → coeff 1 (∑ i : ι, x₀ i • A i) ≠ 0 →
  ∃ (z : (ι → k) → k) (r : ℝ), 0 < r ∧ r ≤ 1 ∧ z x₀ = 0 ∧ ∀ᶠ x : ι → k in 𝓝 x₀,
    AnalyticAt k z x ∧ AnalyticAt k (fun y : ι → k => ig (∑ i : ι, y i • A i) (z y)) x ∧ ‖z x‖ < r ∧
    ev (∑ i : ι, x i • A i) (z x) = 0 ∧ ev (d⁄dX (∑ i : ι, x i • A i)) (z x) ≠ 0 ∧
    (∀ a : k, ‖a‖ < r → ev (∑ i : ι, x i • A i) a = 0 → a = z x) ∧
    ∀ v w : ι → k,
      fderiv k z x v = -(ev (∑ i : ι, v i • A i) (z x) / ev (d⁄dX (∑ i : ι, x i • A i)) (z x)) ∧
      fderiv k (fderiv k fun y : ι → k => ig (∑ i : ι, y i • A i) (z y)) x v w =
        -(ev (∑ i : ι, v i • A i) (z x) * ev (∑ i : ι, w i • A i) (z x) / ev (d⁄dX (∑ i : ι, x i • A i)) (z x))
end Ser

end
end AbsoluteGrothendieck.GoodReductionLogForms
