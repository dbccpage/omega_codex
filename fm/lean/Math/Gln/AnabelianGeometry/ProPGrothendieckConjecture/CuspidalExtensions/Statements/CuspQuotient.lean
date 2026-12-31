import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.EquivariantFiltration

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {P F : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group F] [TopologicalSpace F]
  (c : Multiplicative ℤ_[p] →ₜ* P)
structure CuspKernelMeasureFiltration (φ : P →ₜ* F) where
  H : ℕ → Subgroup P
  pr : ∀ j, P → TestFunctionFunctional p (Fin j → F)
  onto : Function.Surjective φ
  kk : ∀ f, φ f = 1 ↔ f ∈ CuspNormalClosure₂ c
  ck : ∀ t, φ (c t) = 1
  ce : ∀ f, Commute f (c (ofAdd 1)) → ∃ t, f = c t
  one : H 1 = CuspNormalClosure₂ c
  anti : ∀ j, H (j + 1) ≤ H j
  cl : ∀ j, IsClosed (H j : Set P)
  no : ∀ j, (H j).Normal
  comm : ∀ j, ∀ x ∈ H 1, ∀ f ∈ H j, x * f * x⁻¹ * f⁻¹ ∈ H (j + 1)
  sep : ∀ f, (∀ j, f ∈ H j) → f = 1
  lc : ∀ j k φ, IsLocallyConstant fun f => pr j f k φ
  mul : ∀ j k φ, ∀ f ∈ H j, ∀ f' ∈ H j, pr j (f * f') k φ = pr j f k φ + pr j f' k φ
  ms : ∀ j, ∀ f ∈ H j, IsPadicMeasure₂ (pr j f)
  ker : ∀ j, ∀ f ∈ H j, (f ∈ H (j + 1) ↔ ∀ k φ, pr j f k φ = 0)
  en : ∀ (σ : P →* P) (b : ℤ_[p]) (τ : F → F), Continuous σ →
    (∀ q, ∃ q', φ q' = τ (φ q) ∧ σ (q * c (ofAdd 1) * q⁻¹) = q' * c (ofAdd b) * q'⁻¹) →
    ∀ j, ∀ f ∈ H j, σ f ∈ H j ∧ ∀ k ψ ψ', IsScaledPullback (b ^ j) (τ ∘ ·) ψ ψ' → pr j (σ f) k ψ = pr j f k ψ'
  pt : ∀ t k ψ, pr 1 (c (ofAdd t)) k ψ = PadicInt.toZModPow k t * ψ 1
  lie : ∀ j, ∀ f ∈ H (j + 2), ∀ k (s : F → ZMod (p ^ k)) (ψ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k))), IsLocallyConstant s →
    (∀ t, ψ t = ((j + 2).factorial : ZMod (p ^ k)) * ∏ i, s (t i)) → pr (j + 2) f k ψ = 0
def FixesCuspClassWithExponent (N : Subgroup P) (q : P) (σ : MulAut P) (u : ℤ_[p]ˣ) : Prop :=
  ∃ f ∈ N, σ (q * c (ofAdd 1) * q⁻¹) = f * (q * c (ofAdd (u : ℤ_[p])) * q⁻¹) * f⁻¹
def IsCuspPreservingAction {G : Type} [Group G] [TopologicalSpace G] (φ : P →ₜ* F) (χ : G →* ℤ_[p]ˣ) (σ : G →* MulAut P) : Prop :=
  Continuous χ ∧ (Continuous fun z : G × P => σ z.1 z.2) ∧ (∀ x, FixesCuspClassWithExponent c ⊤ 1 (σ x) (χ x)) ∧
    ∀ x q, φ (σ x q) = φ q → φ q ≠ 1 → IsOfFinOrder (χ x)
end
def ActionOnCuspClasses : Prop := ∀ (p : ℕ) [Fact p.Prime] (P F G : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F]
  [Group G] [TopologicalSpace G] [Pf G] (c : Multiplicative ℤ_[p] →ₜ* P) (φ : P →ₜ* F) (L : CuspKernelMeasureFiltration c φ) (χ : G →* ℤ_[p]ˣ) (σ : G →* MulAut P), IsCuspPreservingAction c φ χ σ →
  ∃ (_ : MulAction G F) (_ : ContinuousSMul G F) (Λ : EquivariantMeasureFiltration F χ σ), Λ.H = L.H ∧ Λ.pr = L.pr ∧
    ∀ (x : G) q q', σ x (q * c (ofAdd 1) * q⁻¹) = q' * c (ofAdd (χ x : ℤ_[p])) * q'⁻¹ → x • φ q = φ q'
def CocyclesAndFixedCusps : Prop := ∀ (p : ℕ) [Fact p.Prime] (P F G W : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F]
  [Group G] [TopologicalSpace G] [Pf G] [Nonempty W] (c : Multiplicative ℤ_[p] →ₜ* P) (φ : P →ₜ* F) (_ : CuspKernelMeasureFiltration c φ) (χ : G →* ℤ_[p]ˣ) (σ : G →* MulAut P)
  (J : W → Subgroup G), IsCuspPreservingAction c φ χ σ → ArithmeticCharacterCondition χ J →
  (∀ κ : G → P, Continuous κ → (∀ x y, κ (x * y) = κ x * σ x (κ y)) → (∀ w, ∃ q, ∀ x ∈ J w, κ x = q * σ x q⁻¹) →
    ((∀ x, κ x ∈ ⁅CuspNormalClosure₂ c, CuspNormalClosure₂ c⁆.topologicalClosure) ∨
      ((∀ x, FixesCuspClassWithExponent c (CuspNormalClosure₂ c) 1 (σ x) (χ x)) ∧ ∀ x, κ x ∈ ⁅CuspNormalClosure₂ c, (⊤ : Subgroup P)⁆.topologicalClosure) ∨
      ((∀ x q, FixesCuspClassWithExponent c (CuspNormalClosure₂ c) q (σ x) (χ x) → IsOfFinOrder (χ x)) ∧ ∀ x, κ x ∈ CuspNormalClosure₂ c)) → ∃ q, ∀ x, κ x = q * σ x q⁻¹) ∧
  ((∀ x, FixesCuspClassWithExponent c (CuspNormalClosure₂ c) 1 (σ x) (χ x)) → (∀ w, ∃ q, ∀ x ∈ J w, FixesCuspClassWithExponent c ⊥ q (σ x) (χ x)) → ∃ q, ∀ x, FixesCuspClassWithExponent c ⊥ q (σ x) (χ x))
def SectionsFilteredCusp : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (P F E : Type)
  [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (j : P →ₜ* E) (π : E →ₜ* Ω ≃ₐ[K] Ω) (c : Multiplicative ℤ_[p] →ₜ* P) (φ : P →ₜ* F) (_ : CuspKernelMeasureFiltration c φ), Function.Injective j → (∀ e, π e = 1 ↔ ∃ q, j q = e) →
  (∀ e, FixesCuspConjugateClass j π c ⊤ 1 e) → (∀ e q q', j q' = e * j q * e⁻¹ → φ q' = φ q → φ q ≠ 1 → IsOfFinOrder (cy p K Ω (π e))) → CuspSectionProperty j π c
def FreePairFiltrationExists₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P), Nonempty (CuspKernelMeasureFiltration A.y A.ex)
def NormalisedCuspFixingSection : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (χ : G →* ℤ_[p]ˣ) (j : P →ₜ* E) (π : E →ₜ* G) (c d : Multiplicative ℤ_[p] →ₜ* P) (l : P →ₜ* Multiplicative ℤ_[p]), Continuous χ → Function.Injective j →
  Function.Surjective π → (∀ e, π e = 1 ↔ ∃ q, j q = e) → (∀ f, Commute f (c (ofAdd 1)) → ∃ t, f = c t) → (∀ f, Commute f (d (ofAdd 1)) → ∃ t, f = d t) →
  (∀ t, l (c t) = t) → (∀ t, l (d t) = 1) → (∀ e q q', j q' = e * j q * e⁻¹ → toAdd (l q') = χ (π e) * toAdd (l q)) →
  (∀ e, ∃ q, e * j (c (ofAdd 1)) * e⁻¹ = j (q * c (ofAdd (χ (π e) : ℤ_[p])) * q⁻¹)) →
  (∀ e, ∃ q, e * j (d (ofAdd 1)) * e⁻¹ = j (q * d (ofAdd (χ (π e) : ℤ_[p])) * q⁻¹)) →
  ∃ s : G →* E, Continuous s ∧ (∀ x, π (s x) = x) ∧ ∀ x, s x * j (c (ofAdd 1)) * (s x)⁻¹ = j (c (ofAdd (χ x : ℤ_[p])))
end ProPGrothendieck.CuspidalExtension
