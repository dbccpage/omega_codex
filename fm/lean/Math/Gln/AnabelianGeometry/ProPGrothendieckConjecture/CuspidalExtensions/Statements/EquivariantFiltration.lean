import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Statement

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable (p : ℕ) [Fact p.Prime] {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E]
def HoldsNearEachPlaceOverP (T : Subgroup (Ω ≃ₐ[K] Ω) → Prop) : Prop := ∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)),
  w.IsMaximal ∧ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v ∧ J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ T J
variable {p} (j : P →ₜ* E) (π : E →ₜ* Ω ≃ₐ[K] Ω) (c : Multiplicative ℤ_[p] →ₜ* P)
def CuspNormalClosure₂ [IsTopologicalGroup P] : Subgroup P := (Subgroup.normalClosure {c (ofAdd 1)}).topologicalClosure
def FixesCuspConjugateClass (N : Subgroup P) (q : P) (e : E) : Prop := ∃ f ∈ N, e * j (q * c (ofAdd 1) * q⁻¹) * e⁻¹ = j (f * (q * c (ofAdd (cy p K Ω (π e) : ℤ_[p])) * q⁻¹) * f⁻¹)
def CuspSectionProperty [IsTopologicalGroup P] : Prop := ∀ s : (Ω ≃ₐ[K] Ω) →* E, Continuous s → (∀ x, π (s x) = x) →
  (∀ s' : (Ω ≃ₐ[K] Ω) →* E, Continuous s' → HoldsNearEachPlaceOverP p (fun J => ∃ q, ∀ x ∈ J, s' x = j q * s x * (j q)⁻¹) →
    ((∀ x, ∃ f ∈ ⁅CuspNormalClosure₂ c, CuspNormalClosure₂ c⁆.topologicalClosure, s' x = j f * s x) ∨
      ((∀ x, FixesCuspConjugateClass j π c (CuspNormalClosure₂ c) 1 (s x)) ∧ ∀ x, ∃ f ∈ ⁅CuspNormalClosure₂ c, (⊤ : Subgroup P)⁆.topologicalClosure, s' x = j f * s x) ∨
      ((∀ x q, FixesCuspConjugateClass j π c (CuspNormalClosure₂ c) q (s x) → IsOfFinOrder (cy p K Ω x)) ∧ ∀ x, ∃ f ∈ CuspNormalClosure₂ c, s' x = j f * s x)) →
    ∃ q, ∀ x, s' x = j q * s x * (j q)⁻¹) ∧
  ((∀ x, FixesCuspConjugateClass j π c (CuspNormalClosure₂ c) 1 (s x)) → HoldsNearEachPlaceOverP p (fun J => ∃ q, ∀ x ∈ J, FixesCuspConjugateClass j π c ⊥ q (s x)) → ∃ q, ∀ x, FixesCuspConjugateClass j π c ⊥ q (s x))
end
def SectionsHyperbolicBase : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (P E : Type)
  [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] (N : Mx (cy p K Ω) g (n + 1) P E), 2 < 2 * g + n →
  (∀ e, FixesCuspConjugateClass N.j N.π (N.S.c (Fin.last n)) ⊤ 1 e) → CuspSectionProperty N.j N.π (N.S.c (Fin.last n))
def ST : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (P E : Type)
  [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] (M : MarkedFreeProPExtension (n := n) (cy p K Ω) 1 P E), CuspSectionProperty M.j M.π (M.c 1)
def CurveNearPlaceOfHodgeTate : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ) (k F E : Type) [Field k] [NumberField k] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  (M : Mx (cy l k (AlgebraicClosure k)) g 0 F E), l ≠ 2 → 1 < g → (∀ ι : AlgebraicClosure k →+* AbsoluteGrothendieck.L0.Qb l,
    AbsoluteGrothendieck.SurfaceGroupCrossedProduct.HasHodgeTateSectionG1 l (AbsoluteGrothendieck.LocalLinesDensityOne.prG M.π.toMonoidHom l ι).rangeRestrict ∧ AbsoluteGrothendieck.ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension l (AbsoluteGrothendieck.LocalLinesDensityOne.prG M.π.toMonoidHom l ι).rangeRestrict Fin.elim0) → Lc M (MonoidHom.id _)
structure EquivariantMeasureFiltration {p : ℕ} [Fact p.Prime] {P G : Type} (Y : Type) [Group P] [TopologicalSpace P] [TopologicalSpace Y] [Group G] [TopologicalSpace G] [MulAction G Y]
    (χ : G →* ℤ_[p]ˣ) (σ : G →* MulAut P) where
  H : ℕ → Subgroup P
  pr : ∀ j, P → TestFunctionFunctional p (Fin j → Y)
  ct : Continuous fun z : G × P => σ z.1 z.2
  anti : ∀ j, H (j + 1) ≤ H j
  cl : ∀ j, IsClosed (H j : Set P)
  no : ∀ j, (H j).Normal
  comm : ∀ j, ∀ x ∈ H 1, ∀ f ∈ H j, x * f * x⁻¹ * f⁻¹ ∈ H (j + 1)
  sep : ∀ f, (∀ j, f ∈ H j) → f = 1
  lc : ∀ j k φ, IsLocallyConstant fun f => pr j f k φ
  mul : ∀ j k φ, ∀ f ∈ H j, ∀ f' ∈ H j, pr j (f * f') k φ = pr j f k φ + pr j f' k φ
  ms : ∀ j, ∀ f ∈ H j, IsPadicMeasure₂ (pr j f)
  ker : ∀ j, ∀ f ∈ H j, (f ∈ H (j + 1) ↔ ∀ k φ, pr j f k φ = 0)
  en : ∀ x j, ∀ f ∈ H j, σ x f ∈ H j ∧ ∀ k φ ψ, IsScaledPullback ((χ x : ℤ_[p]) ^ j) (x • ·) φ ψ → pr j (σ x f) k φ = pr j f k ψ
  dg : ∀ j, ∀ f ∈ H (j + 2), (∀ k (φ : LocallyConstant (Fin (j + 2) → Y) _), (∀ y : Y, φ (fun _ => y) = 0) → pr (j + 2) f k φ = 0) → f ∈ H (j + 3)
  two : ∀ (x : G) (y y' : Y), y ≠ y' → x • y = y → x • y' = y' → IsOfFinOrder (χ x)
def EquivariantFiltrationLemma₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (P Y G W : Type) [Group P] [TopologicalSpace P] [Pf P] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
  [Group G] [TopologicalSpace G] [Pf G] [MulAction G Y] [ContinuousSMul G Y] (χ : G →* ℤ_[p]ˣ) (σ : G →* MulAut P) (Λ : EquivariantMeasureFiltration Y χ σ) (J : W → Subgroup G) [Nonempty W]
  (κ : G → P), ArithmeticCharacterCondition χ J → Continuous κ → (∀ x y, κ (x * y) = κ x * σ x (κ y)) → (∀ w, ∃ a ∈ Λ.H 1, ∀ x ∈ J w, κ x = a * σ x a⁻¹) → (∀ x, κ x ∈ Λ.H 1) →
  ((∀ x, κ x ∈ Λ.H 2) ∨ ((∃ y : Y, ∀ x : G, x • y = y) ∧ ∀ x k r, Λ.pr 1 (κ x) k (LocallyConstant.const _ r) = 0) ∨
    ∀ (x : G) (y : Y), x • y = y → IsOfFinOrder (χ x)) → ∃ a, ∀ x, κ x = a * σ x a⁻¹
def EquivariantFiltrationLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (P Y G W : Type) [Group P] [TopologicalSpace P] [Pf P] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
  [Group G] [TopologicalSpace G] [Pf G] [MulAction G Y] [ContinuousSMul G Y] (χ : G →* ℤ_[p]ˣ) (σ : G →* MulAut P) (Λ : EquivariantMeasureFiltration Y χ σ) (J : W → Subgroup G) [Nonempty W]
  (c : Multiplicative ℤ_[p] →ₜ* P) (y₀ : Y), ArithmeticCharacterCondition χ J → (∀ t, c t ∈ Λ.H 1 ∧ ∀ k φ, Λ.pr 1 (c t) k φ = PadicInt.toZModPow k t.toAdd * φ fun _ => y₀) →
  (∀ f, Commute f (c (ofAdd 1)) → ∃ t, f = c t) → (∀ x, ∃ f ∈ Λ.H 1, σ x (c (ofAdd 1)) = f * c (ofAdd (χ x : ℤ_[p])) * f⁻¹) →
  (∀ w, ∃ a ∈ Λ.H 1, ∀ x ∈ J w, σ x (a * c (ofAdd 1) * a⁻¹) = a * c (ofAdd (χ x : ℤ_[p])) * a⁻¹) →
  ∃ a, ∀ x, σ x (a * c (ofAdd 1) * a⁻¹) = a * c (ofAdd (χ x : ℤ_[p])) * a⁻¹
end ProPGrothendieck.CuspidalExtension
